"""Dependency-closure audit of a Lean theorem: a kernel-level census, not a text scan.

:mod:`telperion.audit` reads Lean SOURCE (``sorry``, a smuggled ``axiom``, a reflexive
statement).  A green build still says nothing about what the proof TERM of a theorem
actually reaches: which modules it pulls in, whether a negative-control module leaked into
the real closure, whether a constant named after the argument the proof claims to avoid is
in there, which axioms the kernel accepted.  This module renders a small Lean metaprogram
that answers those questions from the ELABORATED ENVIRONMENT and parses its output into a
JSON-friendly :class:`AuditResult`.

Two ways to run it
------------------
* REPLAYED (the default, step 5 Task 7): :func:`run_closure_audit_replayed` renders the walk
  as a ``TelperionReplay.callback`` (:func:`render_audit_callback`) and runs it through
  :mod:`telperion.checks.lean_replay`, like the negation probe and the fingerprint: the Lean
  process imports trusted modules only, from the pinned env checked against its trusted
  manifest; the submission's oleans are read as data from private copies and kernel-replayed;
  an untrusted axiom is refused by the replay itself (Ruling 10, an audit FAIL naming it); the
  result carries ``olean_sha256``/``olean_closure``, the digest of exactly the bytes replayed,
  and ``isolated: true``; no ``lake`` runs.  The submission's initializers, elaborators and
  lakefile never run in the audit process, so they cannot forge its verdict.  Every name and
  string of the spec reaches the callback as string DATA (components fed to ``Name.mkStr``),
  never as syntax.
* LEGACY (``--legacy-import``): :func:`run_closure_audit` renders a script that IMPORTS the
  submission (:func:`render_audit_script`) and runs it with ``lake env lean`` inside the built
  Lake project.  NOT ISOLATED: see "What it does NOT guarantee".  ``isolated`` is false, and
  ``mission checks-record`` refuses this output for nodes created on or after the cutoff.

What the replayed run sees differently: replay transfers constants only, so a replayed
constant has no module index; its module comes from the replay's own closure (the module whose
.olean declared it), and it is never counted as library, whatever its module is named.  The
environment census is the trusted imports' modules plus the replayed ones.  The target
STATEMENT strings are pretty-printed without the untrusted modules' extensions, so a statement
that uses the submission's own notation or unexpanders prints in plain form; they are for a
reader, and nothing compares them.  Per-target ``collectAxioms`` re-walks a replayed constant
instead of reading a cached record, so the consistency cross-check compares two walks.  When an
untrusted module declares a theorem identical (name, type, universe parameters) to a trusted
one already present, replay keeps the trusted constant, so the audit walks the TRUSTED proof
and counts it as library: sound for the statement, but the absence checks then describe that
proof, not the submission's.  A bare-digit name component in the spec is a numeric one (the
``0`` of ``_private.Foo.0.Foo.bar``), as ``Name.toString`` prints it; see `lean_name_data`.

What the audit does
-------------------
* the transitive constant closure of the target theorems, walked through every constant's
  TYPE and, for theorems, definitions and opaques, its VALUE (proof term / body); for an
  inductive, its constructors and (by default) its ``.rec`` recursor;
* a census of that closure by root module (``Mathlib``, ``Init``, ``Lean``, ...);
* EVERY constant outside the declared library roots, listed by module;
* a case-insensitive substring scan of every closure constant's name and module for the
  caller's patterns (e.g. ``heegner``), and the same scan over every imported module name;
* an absence check: named constants (``sorryAx`` by default) and module prefixes (e.g. a
  negative-control library) that must NOT appear in the closure;
* every ``axiomInfo`` the walk reached, against an allowed list (``propext``,
  ``Classical.choice``, ``Quot.sound`` by default) -- the independent axiom check, since it
  follows the values the environment holds;
* ``collectAxioms`` per target against the same list -- the machine-checked form of
  ``#print axioms`` -- and a cross-check that the union of those records equals the
  closure's axioms.  For an imported declaration ``collectAxioms`` reads the axioms its module
  recorded at compile time (``exportedAxiomsExt`` through ``getModuleIdxFor?``), not a
  re-walk, so a module that RE-DECLARES a target's name with another proof makes the two
  disagree: the audit then fails with "inconsistent environment" (an independent reviewer
  demonstrated exactly this with a ``native_decide`` control re-declaring the CN-1 theorem);
* the non-library modules that are IMPORTED into the environment but contribute nothing to
  the closure (an imported-but-unused module is not a soundness problem; it is listed so a
  reviewer can ask why it is there).

What it does NOT guarantee
--------------------------
* It audits the elaborated environment of THIS build of the project, not the export an
  independent checker (Comparator, lean4export) saw.  The two describe the same proof only
  when the tree did not change between the two runs; :mod:`telperion.freeze_manifest` is
  how that condition is recorded.
* The name scan is a substring match.  It cannot see a renamed argument, and a hit is not a
  verdict: ``Mathlib.NumberTheory.NumberField.ClassNumber.classNumber_eq_one_iff`` hits
  ``classnumber_eq_one`` and is a PID criterion, not a classification theorem.  Hits are
  reported, never auto-failed, unless ``fail_on_scan_hit`` is set.
* It says nothing about the CONTENT of the library constants it counts.  A dependency that
  is itself unsound is invisible to a census.
* The walk is over the kernel environment's constants.  ``native_decide`` leaves a trace (an
  axiom outside the allowed set: a generated ``<thm>._native.native_decide.ax_*`` on v4.32.0
  and v4.34.1, ``Lean.ofReduceBool`` on older toolchains) but ``implemented_by`` /
  ``extern`` bodies and the compiled code they run are not inspected.
* The per-target axiom list is the compiler's cached record from the ``.olean``; the
  closure-based list is the independent one, and the two are required to agree.
* The LEGACY path is UNSANDBOXED and NOT ISOLATED.  ``lake env lean`` runs inside the
  audited project with the caller's privileges, the project's lakefile runs, imported
  modules' initializers run at import time, and their ``command_elab``/``tactic`` overrides
  elaborate the audit's own commands: a module that replaces ``#eval`` can read the nonce out
  of the script's definitions and print a forged PASS (tests/test_closure_audit_replay.py
  demonstrates it).  The per-run nonce on every protocol line and the one-protocol-line /
  one-verdict-line / PASS-means-no-failures check stop only a STRAY line from being read as
  ours.  The replayed path closes this; like the other checks it is still not a sandbox (the
  submission's BUILD runs its code, and the .olean reader trusts its bytes; see
  checks/lean_replay.py).
* A negative-control module must NEVER re-declare a target's name.  Lean imports two
  modules declaring the same constant without complaint; ``env.find?`` then returns one of
  the proofs and ``collectAxioms`` the other module's cached record.  The consistency check
  catches this, but only as a failure: it cannot tell you which proof you meant.

The recursor option
-------------------
An independent reviewer's walk used Lean's ``ConstantInfo.getUsedConstantsAsSet`` (type +
``value?`` + constructors for an inductive + ``all`` for a recursor) and its count differed
from ours only by the ``*.rec`` recursors our walk adds for every inductive it meets.
``include_recursors=False`` reproduces the reviewer's walk; the default keeps the
recursors, because a recursor is a genuine kernel constant the inductive brings along.
"""
from __future__ import annotations

from .confine import ConfineRefused, InputKind, kind_of  # B-2a: the kind of each call's text

import os
import re
import secrets
import shlex
import subprocess
import tempfile
from dataclasses import replace
from pathlib import Path
from typing import Iterable, Sequence

from .comparator import CLEAN_AXIOMS  # noqa: F401  (re-exported; checks/audit uses trust.policy's, the same object)

#: Root modules that count as "library": their constants are tallied, not listed.
from .trust.policy import LIBRARY_ROOTS as DEFAULT_LIBRARY_ROOTS, excepted_label  # noqa: E402  (O1: one TrustPolicy)
from .trust.policy import DEFAULT_HEARTBEATS  # noqa: E402  (K-0b C11, bb N-2)
from .checks.lean_text import _IDENT_COMPONENT, lean_name_literal, lean_string_literal  # noqa: E402,F401  (O3-a: re-exported)
# K-1 K1-2 (sheet v0.3 Q-2): the audit's Lean side lives at L1 in checks/audit.py, moved there verbatim; these names
# are re-exported (`closure_audit.X is checks.audit.X`). The legacy import path and the orchestrator stay here.
from .checks.audit import (DEFAULT_ABSENT_CONSTANTS, PLACEHOLDER_NONCE, PROTOCOL_PREFIX, PROTOCOL_VERSION,  # noqa: E402,F401
                           AuditResult, AuditSpec, ClosureAuditError, TargetInfo, _CALLBACK, lean_name_data,
                           parse_audit_output, render_audit_callback, replayed_audit_result)

# --------------------------------------------------------------------------------------
# Spec and rendering
# --------------------------------------------------------------------------------------

def _name_list(names: Iterable[str]) -> str:
    items = [lean_name_literal(n) for n in names]
    return "[" + ", ".join(items) + "]"


def _string_list(strings: Iterable[str]) -> str:
    return "[" + ", ".join(lean_string_literal(s) for s in strings) + "]"


# The metaprogram.  Placeholders are __UPPER__ tokens replaced by `render_audit_script`;
# nothing else in the text is substituted, so braces and backslashes are safe.  It uses only
# API present from Lean v4.32.0 through v4.35.0 (checked against the toolchain sources:
# Expr.getUsedConstants, ConstantInfo.getUsedConstantsAsSet, collectAxioms,
# Environment.header.moduleNames, getModuleIdxFor?, Std.HashMap, NameSet).
_TEMPLATE = """\
__IMPORTS__
import Lean

/-!
Telperion closure audit (generated by `telperion.closure_audit`; do not edit by hand).

Walks the transitive constant closure of the target constants through types and values,
reports a census by root module, lists every non-library constant, scans names, checks
absences and axioms.  Lines starting with `@@` are the machine-readable protocol; the rest is
for a reader.  See docs/CLOSURE_AUDIT_MANIFEST_DESIGN_2026-10-22.md for what this does and
does not guarantee.
-/

open Lean Meta

namespace TelperionClosureAudit

def targets : List Name := __TARGETS__
def libraryRoots : List Name := __LIBRARY_ROOTS__
def scanPatterns : List String := __SCAN_PATTERNS__
def absentConstants : List Name := __ABSENT_CONSTANTS__
def absentModulePrefixes : List Name := __ABSENT_MODULE_PREFIXES__
def allowedAxioms : List Name := __ALLOWED_AXIOMS__
def includeRecursors : Bool := __INCLUDE_RECURSORS__
def closureOut : Option String := __CLOSURE_OUT__
/-- Per-run token the runner generated; every protocol line carries it, so a line printed by
anything other than this script (an import-time initializer, say) is not mistaken for ours. -/
def nonce : String := __NONCE__

def rootOf (n : Name) : Name :=
  match n.components with
  | r :: _ => r
  | [] => Name.anonymous

def isPrefixName (p n : Name) : Bool := p.components.isPrefixOf n.components

def matchesScan (s : String) : Bool :=
  let l := s.toLower
  scanPatterns.any (fun w => (l.splitOn w).length > 1)

def kindOf : ConstantInfo -> String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- The closure walk.  `includeRecursors = true` is Telperion's walk: an inductive brings its
constructors AND its `.rec`.  `false` reproduces `ConstantInfo.getUsedConstantsAsSet`
(type + value + constructors; a recursor contributes `all`), the independent reviewer's walk. -/
def closureOf (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := roots.toArray
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let cs : Array Name :=
        if includeRecursors then
          let base := ci.type.getUsedConstants
          match ci with
          | .thmInfo v => base ++ v.value.getUsedConstants
          | .defnInfo v => base ++ v.value.getUsedConstants
          | .opaqueInfo v => base ++ v.value.getUsedConstants
          | .inductInfo ii => base ++ ii.ctors.toArray ++ #[Name.mkStr n "rec"]
          | _ => base
        else
          ci.getUsedConstantsAsSet.toArray
      for c in cs do
        if !visited.contains c then stack := stack.push c
  return visited

def emit (key : String) (fields : List String) : IO Unit :=
  IO.println ("@@" ++ nonce ++ "\\t" ++ key ++ String.join (fields.map (fun f => "\\t" ++ f)))

end TelperionClosureAudit

open TelperionClosureAudit in
#eval show MetaM Unit from do
  let env <- getEnv
  emit "protocol" ["__PROTOCOL_VERSION__"]
  emit "lean_version" [Lean.versionString]
  emit "include_recursors" [toString includeRecursors]
  let mut failures : Array String := #[]
  -- targets: existence, kind, statement
  let mut found : List Name := []
  for t in targets do
    match env.find? t with
    | none =>
      emit "target" [toString t, "missing", ""]
      failures := failures.push s!"target {t} not found"
    | some ci =>
      let ty <- ppExpr ci.type
      let s := (toString ty).replace "\\n" " "
      emit "target" [toString t, kindOf ci, s]
      found := found ++ [t]
  let visited := closureOf env found
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => `_current_file
  let mut perRoot : Std.HashMap Name Nat := {}
  let mut nonLib : Std.HashMap Name (Array Name) := {}
  let mut closureMods : NameSet := {}
  let mut hits : Array (Name × Name) := #[]
  let mut allLines : Array String := #[]
  let mut absentModCount : Std.HashMap Name Nat := {}
  for p in absentModulePrefixes do absentModCount := absentModCount.insert p 0
  for n in visited.toList do
    let md := modOf n
    let r := rootOf md
    allLines := allLines.push s!"{md}\\t{n}"
    perRoot := perRoot.insert r (perRoot.getD r 0 + 1)
    closureMods := closureMods.insert md
    if !(libraryRoots.contains r) then
      nonLib := nonLib.insert md ((nonLib.getD md #[]).push n)
    if matchesScan (toString n ++ " " ++ toString md) then hits := hits.push (md, n)
    for p in absentModulePrefixes do
      if isPrefixName p md then absentModCount := absentModCount.insert p (absentModCount.getD p 0 + 1)
  emit "closure_size" [toString visited.size]
  IO.println s!"closure of {targets}: {visited.size} constants"
  IO.println "-- constants per root module --"
  for (r, k) in perRoot.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    emit "per_root" [toString r, toString k]
    IO.println s!"  {r}: {k}"
  IO.println "-- EVERY constant outside the library roots, by module --"
  for (md, cs) in nonLib.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    emit "nonlib_module" [toString md, toString cs.size]
    IO.println s!"[{md}] ({cs.size})"
    for c in cs.qsort (fun a b => a.toString < b.toString) do
      emit "nonlib_const" [toString md, toString c]
      IO.println s!"    {c}"
  IO.println s!"-- name scan for {scanPatterns} --"
  for (md, n) in hits.qsort (fun a b => a.2.toString < b.2.toString) do
    emit "scan_hit" [toString md, toString n]
    IO.println s!"  HIT {md} :: {n}"
  emit "scan_hits" [toString hits.size]
  -- imported MODULES (whole environment) whose names match, and the environment census
  let mut envRoots : Std.HashMap Name Nat := {}
  let mut unusedNonLib : Array Name := #[]
  for md in env.header.moduleNames do
    let r := rootOf md
    envRoots := envRoots.insert r (envRoots.getD r 0 + 1)
    if matchesScan (toString md) then
      emit "scan_module_hit" [toString md]
      IO.println s!"  MODULE HIT {md}"
    if !(libraryRoots.contains r) && !(closureMods.contains md) then unusedNonLib := unusedNonLib.push md
  for (r, k) in envRoots.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    emit "env_modules_per_root" [toString r, toString k]
  for md in unusedNonLib.qsort (fun a b => a.toString < b.toString) do
    emit "unused_nonlib_module" [toString md]
  -- absences
  for c in absentConstants do
    let present := visited.contains c
    emit "absent_const" [toString c, toString present]
    if present then failures := failures.push s!"forbidden constant {c} is in the closure"
  for p in absentModulePrefixes do
    let k := absentModCount.getD p 0
    emit "absent_module" [toString p, toString k]
    if k > 0 then failures := failures.push s!"{k} constant(s) from forbidden module prefix {p} in the closure"
  -- axioms IN THE CLOSURE: every axiomInfo the walk reached.  This is the independent check:
  -- it follows the values the environment actually holds, not a cached record.
  let mut axiomAcc : Array Name := #[]
  for n in visited.toList do
    match env.find? n with
    | some (.axiomInfo _) => axiomAcc := axiomAcc.push n
    | _ => pure ()
  let closureAxioms := axiomAcc.qsort (fun a b => a.toString < b.toString)
  emit "closure_axioms" (closureAxioms.map toString).toList
  IO.println s!"axioms in the closure: {closureAxioms}"
  let badClosure := closureAxioms.filter (fun a => !(allowedAxioms.contains a))
  if !badClosure.isEmpty then
    failures := failures.push s!"closure contains non-allowed axioms {badClosure}"
  -- axioms per target, as `#print axioms` reports them.  For an IMPORTED declaration
  -- `collectAxioms` reads the axioms its module recorded at compile time (exportedAxiomsExt via
  -- getModuleIdxFor?), so this is the compiler's cached record, not a re-walk; a module that
  -- re-declares a target's name under another proof makes it disagree with the closure above.
  let mut reported : NameSet := {}
  for t in found do
    let axs <- collectAxioms t
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    for a in axs do reported := reported.insert a
    let bad := axs.filter (fun a => !(allowedAxioms.contains a))
    emit "axioms" ([toString t] ++ (axs.map toString).toList)
    IO.println s!"'{t}' depends on axioms: {axs}"
    if !bad.isEmpty then failures := failures.push s!"{t} uses non-allowed axioms {bad}"
  -- cross-check: the union of the per-target records must be exactly the closure's axioms
  let reportedArr := reported.toArray.qsort (fun a b => a.toString < b.toString)
  let consistent := reportedArr == closureAxioms
  emit "axioms_consistent" [toString consistent]
  if !consistent then
    failures := failures.push s!"inconsistent environment (duplicate declaration or stale .olean): collectAxioms over the targets gives {reportedArr}, the closure contains {closureAxioms}"
  match closureOut with
  | some path =>
    IO.FS.writeFile path (String.intercalate "\\n" (allLines.qsort (· < ·)).toList ++ "\\n")
    emit "closure_written" [path]
  | none => pure ()
  for f in failures do emit "failure" [f]
  emit "verdict" [if failures.isEmpty then "PASS" else "FAIL"]
"""


def render_audit_script(spec: AuditSpec, *, nonce: str = PLACEHOLDER_NONCE) -> str:
    """The Lean source of the audit, with the spec and the run nonce baked in."""
    if not re.fullmatch(r"[A-Za-z0-9]+", nonce):
        raise ValueError("nonce must be alphanumeric")
    imports = "\n".join(f"import {m}" for m in spec.imports)
    out = _TEMPLATE
    repl = {
        "__IMPORTS__": imports,
        "__NONCE__": lean_string_literal(nonce),
        "__TARGETS__": _name_list(spec.targets),
        "__LIBRARY_ROOTS__": _name_list(spec.library_roots),
        "__SCAN_PATTERNS__": _string_list(spec.scan_patterns),
        "__ABSENT_CONSTANTS__": _name_list(spec.absent_constants),
        "__ABSENT_MODULE_PREFIXES__": _name_list(spec.absent_module_prefixes),
        "__ALLOWED_AXIOMS__": _name_list(spec.allowed_axioms),
        "__INCLUDE_RECURSORS__": "true" if spec.include_recursors else "false",
        "__CLOSURE_OUT__": ("some " + lean_string_literal(spec.closure_out)
                            if spec.closure_out else "none"),
        "__PROTOCOL_VERSION__": PROTOCOL_VERSION,
    }
    for k, v in repl.items():
        out = out.replace(k, v)
    return out


# --------------------------------------------------------------------------------------
# Output parsing
# --------------------------------------------------------------------------------------

# --------------------------------------------------------------------------------------
# Running
# --------------------------------------------------------------------------------------

def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = elan + os.pathsep + env.get("PATH", "")
    return env


def run_closure_audit(
    spec: AuditSpec,
    project_dir: str | Path,
    *,
    input_kind,
    wrapper: str | Sequence[str] | None = None,
    timeout: int = 3600,
    script_path: str | Path | None = None,
    keep_script: bool = False,
) -> AuditResult:
    """Render the audit, run ``lake env lean <script>`` in ``project_dir`` (which must be a
    built Lake project whose environment provides ``spec.imports``), and parse the result.

    ``wrapper`` is a command prefix (a string, split like a shell would, or a sequence)
    placed before ``lake``: a machine-wide build lock, ``nice``, a sandbox.  The script is
    written to ``script_path`` (default: a temp file inside the project, removed afterwards
    unless ``keep_script``).  A non-zero Lean exit is recorded, not raised; a missing
    ``lake`` raises :class:`ClosureAuditError`.

    B-2a (P13, CLOSED): ``input_kind`` is required. This mode imports the submission with `lake env lean`, so its
    lakefile, initializers and elaborators run here: InputKind.FOREIGN is refused with F-CLOSED before any file is
    written or anything starts. The replayed mode (run_closure_audit_replayed) is the form for a foreign project.
    """
    if kind_of(input_kind) is InputKind.FOREIGN:
        raise ConfineRefused("F-CLOSED", place="the closure audit's direct mode")
    project_dir = Path(project_dir)
    if not project_dir.is_dir():
        raise ClosureAuditError(f"project directory {project_dir} does not exist")
    nonce = secrets.token_hex(16)
    text = render_audit_script(spec, nonce=nonce)
    if script_path is None:
        fd, tmp = tempfile.mkstemp(prefix="telperion_closure_audit_", suffix=".lean",
                                   dir=str(project_dir))
        os.close(fd)
        script = Path(tmp)
        remove = not keep_script
    else:
        # absolute: `lake env lean` runs with cwd = project_dir, so a path relative to the
        # caller's cwd would be looked up in the wrong place (seen on the example: "no such
        # file or directory" for examples/closure_audit/lean/Audit.lean)
        script = Path(script_path).resolve()
        script.parent.mkdir(parents=True, exist_ok=True)
        remove = False
    script.write_text(text, encoding="utf-8")
    if isinstance(wrapper, str):
        prefix = shlex.split(wrapper)
    else:
        prefix = list(wrapper or [])
    cmd = [*prefix, "lake", "env", "lean", str(script)]
    try:
        proc = subprocess.run(cmd, cwd=str(project_dir), capture_output=True, text=True,
                              env=_lean_env(), timeout=timeout)
    except FileNotFoundError as exc:
        raise ClosureAuditError(f"could not run {cmd[0]!r}: {exc}") from exc
    except subprocess.TimeoutExpired as exc:
        raise ClosureAuditError(f"closure audit timed out after {timeout}s") from exc
    finally:
        if remove:
            try:
                script.unlink()
            except OSError:
                pass
    out = (proc.stdout or "") + (proc.stderr or "")
    res = parse_audit_output(out, nonce=nonce)
    res.lean_exit_code = proc.returncode
    if proc.returncode != 0 and not res.verdict:
        res.failures.append(f"lean exited {proc.returncode} before a verdict")
    return res


# --------------------------------------------------------------------------------------
# Running as a kernel-replay callback (step 5 Task 7)
# --------------------------------------------------------------------------------------

#: `run_closure_audit_replayed`'s memory_mb default: lean_replay's own (DEFAULT_MEMORY_MB), which this module cannot
#: import at load time (lean_replay imports this module).
_REPLAY_DEFAULT = object()


def run_closure_audit_replayed(
    spec: AuditSpec,
    project: str | Path | None = None,
    *,
    trusted_env=None,
    manifest=None,
    wrapper: Sequence[str] | None = None,
    timeout: int = 3600,
    memory_mb=_REPLAY_DEFAULT,
    untrusted_paths=(),
    elan_home=None,
    heartbeats: int = DEFAULT_HEARTBEATS,
    allow_excepted: bool = False,
    excepted_for=None,
) -> AuditResult:
    """Run the audit as a kernel-replay callback (checks/lean_replay.py): the submission is never imported.

    `spec.imports` that resolve to a trusted .olean of the pinned `trusted_env` (default ``$TELPERION_LEAN_ENV``) are
    imported; every other one is replayed, with its untrusted closure, from `project`'s ``.lake/build/lib/lean`` and
    `untrusted_paths`. The trusted files are checked against `manifest` first; the replay reads private copies only,
    refuses untrusted axioms (always: Ruling 10) and binds the result to the copies (``olean_sha256``). `sorryAx` is
    let through the replay so that the audit's own absence and axiom checks report it. `wrapper` is the command
    prefix before the pinned ``lean`` (None: leanlock when present); `memory_mb` its ``--memory`` bound (default
    lean_replay's; None for none). No ``lake`` runs. A relative ``closure_out`` is resolved against the caller's cwd
    (the replay runs in a private temp dir that is removed afterwards). Never raises for a run that fails: the
    result has no verdict and says why (see `replayed_audit_result`)."""
    from .checks import lean_replay

    nonce = secrets.token_hex(16)
    try:
        pinned = lean_replay.pinned_env(trusted_env, elan_home, allow_excepted=allow_excepted,
                                        excepted_for=excepted_for)
        # a project that IS the pinned env adds no submission dir: its own build dir is a trusted prefix
        proj = None if project is None or os.path.realpath(project) == pinned.root else project
        untrusted = lean_replay.submission_paths(proj, untrusted_paths)
        search = [*pinned.entries, pinned.libdir, *untrusted]
        trusted, replayed = [], []
        for m in spec.imports:
            f = lean_replay.resolve_olean(search, m)
            (trusted if f and lean_replay.under_prefix(f, pinned.prefixes) else replayed).append(m)
        if spec.closure_out:
            spec = replace(spec, closure_out=os.path.abspath(spec.closure_out))
        callback = render_audit_callback(spec, nonce)
    except (OSError, ValueError) as exc:
        res = AuditResult(nonce=nonce, isolated=True)
        res.failures.append(f"the replayed audit could not be set up: {exc}")
        return res
    kw = {} if memory_mb is _REPLAY_DEFAULT else {"memory_mb": memory_mb}
    r = lean_replay.run_replay(replayed, callback, project=None, untrusted_paths=untrusted, trusted_imports=trusted,
                               trusted_env=pinned.root, manifest=manifest, elan_home=elan_home, wrapper=wrapper,
                               timeout=timeout, heartbeats=heartbeats, allow_sorry=True, callback_takes_closure=True,
                               allow_excepted=allow_excepted, excepted_for=excepted_for, **kw)
    res = replayed_audit_result(r, nonce)
    res.excepted = pinned.excepted
    return res
