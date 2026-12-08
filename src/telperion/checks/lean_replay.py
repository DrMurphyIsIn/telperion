"""Kernel-replay loader: put an UNTRUSTED module's constants in front of a check without running any of its code.

WHY. A check that writes ``import <the theorem's module>`` hands that module the check process: Lean runs its
``initialize`` blocks while importing, and its ``@[command_elab ...]``, ``@[tactic ...]``, macro and attribute
registrations then elaborate the check's own commands. A security re-review showed such a module reading the per-run
nonce from the check's source and printing forged result lines. No nonce or output filter helps against code that runs
in the same process.

TRUST ANCHORS. Everything trusted comes from a PINNED env (``trusted_env``, default ``$TELPERION_LEAN_ENV``), never
from the project under test: the absolute ``lean`` binary of the toolchain its ``lean-toolchain`` names, that
toolchain's ``lib/lean``, and the realpaths of ``<env>/.lake/packages/*/.lake/build/lib/lean`` and
``<env>/.lake/build/lib/lean``. A sha256 manifest of every file Lean loads from there (``.olean*``, ``.ir*``, shared
libraries, and the binary; ``build_trusted_manifest``, stored by default OUTSIDE the env, see ``default_manifest_path``)
is verified before each run, and any change, addition or removal refuses the run. A list run first names every
untrusted file the replay will read (the whole untrusted closure, all parts); those files are COPIED into the private
run dir and hashed there, and the replay reads ONLY the copies and reports each file it read, which must be exactly
the copies. The result's ``olean_sha256`` (the digest of the sorted ``olean_closure`` list of [module, part,
sha256]) binds the check to every untrusted byte it replayed. A same-user writer can still reach the copies while the
run lasts; only a sandbox closes that. The submission's own dirs (``<project>/.lake/build/lib/lean`` and any
``untrusted_paths``) must lie under no trusted prefix. Lean runs with ``--memory`` (default 8192 MB), its own
best-effort allocation bound until there is a sandbox. Exceeding it was not caught inside a callback's own budget
where it has been seen: on the hosted CI runner (lean-checks run 46967517648) Lean's ``memory_exception`` escaped the
negation probe's ``tryCatchRuntimeEx`` budget and terminated the process (lean exited -6). Measured on macOS (the CI
fix's local Lean block): no abort on macOS at 8192 MB at the product budget, a peak of 7612 MiB, a small margin under
the bound. A process ended that way reaches Python as rc < 0 when Lean runs
with no wrapper (the hosted runner), or as rc >= 128 (128 + N) through the default wrapper leanlock.sh, which ends
`"$@"; exit $?` (134 for SIGABRT, 137 for SIGKILL). Either is a nonzero exit, so the run is ERROR, fail
closed, never a verdict, and every callback's lines are lost with it: in a composite replay (K-1) EVERY section is
ERROR, and under ``prove --kernel`` (K-2's row 3b) a build ended by a signal is INFRA (9), even when the cause is the
emitted text. Exceeding it in the list run or the replay itself gives a broken or refused replay, which every
check reads as ERROR. No ``lake`` runs, and the script and the process's cwd are in a private 0700 temp dir.

HOW (the Comparator / lean4checker approach). The generated script imports TRUSTED modules only and runs as the pinned
``lean`` with a LEAN_PATH of trusted entries only, so no ``import`` can reach an untrusted ``.olean``. Inside one
``#eval`` it then does the following:

1. checks that every module the process imported resolves to an ``.olean`` under a trusted prefix;
2. walks the target module's import closure over the full search path (trusted entries, then the submission's), given
   to the script as DATA and resolved as a real ``import`` would resolve it (``SearchPath.findWithExt``: the first entry
   holding the module's package ROOT). An ``.olean`` that only a later entry holds is refused, not read.
   - A module whose ``.olean`` realpath is under a trusted prefix is trusted and must already be imported, from that
     same file. If it is not imported, the script asks for it (``REPLAY NEEDS``) and Python reruns once with it added.
   - Every other module is UNTRUSTED, whatever its name, and its data is read without running anything.
     ``CompactedRegion.read`` reads one part for a plain file, or the exported, server and private parts of a
     ``module`` file, each mapped once, with the earlier parts as dependency regions
     (``Lean/Environment.lean:2079-2093``). The parts must agree on their imports. Every exported or server constant
     must exist in the private part with the same type and universe parameters, and the same kind, except that a
     theorem, definition or opaque may be exported as an axiom. The PRIVATE part's constants are used: in the exported
     part a public theorem is an axiom.
   - An ``axiom`` anywhere in the untrusted closure is refused;
3. adds the untrusted constants by the replay loop of ``Lean.Kernel.Environment.replay`` (toolchain
   ``src/lean/Lean/Replay.lean:74-190``), ported into the script so that it adds to the ELABORATOR's environment through
   ``Lean.Environment.addDeclCore`` (``Lean/Environment.lean:699``, ``doCheck := true``). Every declaration goes to the
   kernel, and constructors and recursors are compared with the ones the kernel generates. (The upstream function
   returns a ``Kernel.Environment``, and the only way back, ``Environment.ofKernelEnv`` at
   ``Lean/Environment.lean:643``, drops the import's realization context: ``omega`` then fails with
   ``Environment.realizeConst: realizedImportedConsts is empty``.)
   - Afterwards every replayed constant must be found exactly as its ``.olean`` gives it (``sameConst``: every field
     of every constructor, each ``Expr`` compared with ``Expr.equal``; a hand-written comparison at least as strict as
     v4.35.0's derived ``BEq ConstantInfo``, which v4.34.0-rc2 lacks). The one exception is upstream's skip: a theorem
     identical in name, type, universe parameters and ``all`` to one already present keeps the present one.
   - The axioms of the target module's constants (``collectAxioms``) go on the OK line, and ``sorryAx`` among them is
     refused.
   - A kernel rejection or any refusal is ``REPLAY FAILED``;
4. runs the caller's callback, a ``TermElabM Unit`` named ``TelperionReplay.callback``, in the replayed environment.
   With ``callback_takes_closure`` it is a ``TelperionReplay.Closure → TermElabM Unit`` instead and is given the
   replayed closure: its untrusted modules and the module each untrusted constant came from (``moduleOf``), which
   the environment cannot say, since replayed constants have no module index. The closure audit needs both.

WHAT IS NOT LOADED, ON PURPOSE. Replay transfers constants only. The untrusted modules' environment extensions are
never read: no initializers, elaborators, macros, syntax, attributes, instances, simp lemmas, notation or docstrings.
So a callback sees the untrusted constants but none of their registrations, and a probe can only get WEAKER (a tactic
that needed a local instance or simp lemma fails). Callers must read that as fail-closed (PROBE_ONLY, or a fingerprint,
which hashes Exprs and is unaffected). Unsafe and ``partial`` constants are skipped by replay (``Replay.lean:180-183``),
and anything that uses one then fails to replay. The callback itself is elaborated BEFORE the replay, against the
trusted environment only, so it cannot name an untrusted constant except as a ``Name`` literal.

PROTOCOL. Every line the script prints starts with ``<nonce>-``, a 128-bit per-run tag, and messages are flattened to
one line. Only ``READ <file>`` (or, in a list run, ``CLOSURE``) lines come before exactly one ``REPLAY
OK|FAILED|NEEDS|LISTED`` line, then the callback's lines, then exactly one final ``DONE``. Anything else is ERROR.
No untrusted code WITH EFFECTS runs in the process: replay loads no initializer, elaborator or attribute, and a
callback may evaluate statement terms (plausible's decidability checks) only through compiled TRUSTED code, since a
replayed definition has no IR (it is refused, ``UNAVAILABLE``), and a pure kernel-checked term has no IO bridge
(``IO`` actions exist only as opaque/extern constants of the trusted Init/System/IO.lean, which a safe term cannot
run). So the tag is meaningful. Callers must still derive results
from values their callback computed, never from logged text.

REQUIRED FOR UNTRUSTED SUBMISSIONS: A SANDBOX (the owner's decision, not provided here). The ``.olean`` reader trusts
its input, which it maps as a memory image, so a crafted ``.olean`` is a memory-safety attack on this process. The
submission's BUILD runs the submission's code, and unsandboxed it could rewrite the trusted files between the manifest
check and the run. The manifest catches only tampering that is done before the check.
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import re
import secrets
import shlex
import shutil
import sys
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from .. import paths
from ..trust.policy import DEFAULT_HEARTBEATS, TOOLCHAIN_FLOOR, below_floor, parse_exceptions_text
from ..trust.policy import DEFAULT_MEMORY_MB as _POLICY_MEMORY_MB
from .lean_text import lean_name_literal
from .lean_run import run_lean

STATUSES = ("OK", "FAILED", "ERROR")
MANIFEST_VERSION = 1
# The files Lean loads from a trusted prefix: module data, IR (run by the interpreter for initializers), shared
# libraries.
TRUSTED_SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".dylib", ".so")

_MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_TOOLCHAIN_RE = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+:[A-Za-z0-9_.+-]+")
#: A `__UPPER__` placeholder of the script template; `render_replay_script` substitutes them in one pass.
_PLACEHOLDER_RE = re.compile(r"__[A-Z_]+__")


@dataclass
class ReplayResult:
    status: str                        # OK (replayed, callback ran), FAILED (replay refused), ERROR (no verdict)
    detail: str
    lines: list[str] = field(default_factory=list)   # the callback's lines, tag stripped, in order
    output: str = ""
    axioms: list[str] | None = None    # OK only: the axioms of the target modules' constants
    declared: list[str] = field(default_factory=list)          # OK only: axioms the untrusted closure declares
    olean_sha256: str | None = None    # OK only: closure_digest of the replayed untrusted closure
    olean_closure: list[list[str]] = field(default_factory=list)  # OK only: its [module, part, sha256] list
    trusted_env_sha256: str | None = None  # OK only: `trusted_env_digest` of the verified trusted manifest
    excepted: str | None = None        # the exceptions-file project whose entry let a below-floor env in (K-0b C7)
    tag: str = ""                      # the replay run's line tag (K-1: a composite's demux needs it); per run


@dataclass(frozen=True)
class PinnedEnv:
    """The trust anchors of a pinned Lean env, all realpaths."""
    root: str
    toolchain: str
    lean: str                          # the absolute lean binary
    libdir: str                        # its lib/lean (Init, Std, Lean, Lake; lean adds it to every search path)
    entries: tuple[str, ...]           # the trusted LEAN_PATH: package build dirs, then the env's own build dir
    excepted: str | None = None        # below the floor, let in by this project's exceptions-file entry (K-0b C7)

    @property
    def prefixes(self) -> tuple[str, ...]:
        return (self.libdir, *self.entries)


def _module(name: str) -> str:
    if not _MODULE_RE.fullmatch(name):
        raise ValueError(f"not a plain Lean module name: {name!r}")
    if any(_PLACEHOLDER_RE.fullmatch(c) for c in name.split(".")):
        raise ValueError(f"module name {name!r} has a component spelled like a script placeholder; refusing")
    return name


def _lean_strings(items) -> str:
    return "[" + ", ".join(json.dumps(str(s), ensure_ascii=False) for s in items) + "]"


def _realpath(p) -> str:
    return os.path.realpath(os.fspath(p))


def under_prefix(path, prefixes) -> bool:
    """Whether realpath(`path`) is one of `prefixes` or lies below one (path-component boundary, not a string
    prefix: `/a/lib-evil` is not under `/a/lib`). The prefixes are realpath'd too."""
    r = _realpath(path)
    for pre in prefixes:
        pre = _realpath(pre)
        if r == pre or r.startswith(pre.rstrip("/") + "/"):
            return True
    return False


def split_search_path(entries, prefixes) -> tuple[list[str], list[str]]:
    """(trusted, untrusted) search-path entries, order kept. Empty entries are dropped."""
    trusted, untrusted = [], []
    for e in entries:
        if e:
            (trusted if under_prefix(e, prefixes) else untrusted).append(e)
    return trusted, untrusted


def _elan_home(elan_home) -> Path:
    return Path(elan_home or os.environ.get("ELAN_HOME") or os.path.expanduser("~/.elan"))


#: The reviewed exceptions file (spec 5.1), at its fixed path: the only source of a below-floor exception.
EXCEPTIONS_FILE = paths.project_root() / "kernel_policy_exceptions.toml"


@dataclass(frozen=True)
class ExceptedFor:
    """Selects an existing entry of the exceptions file (K-0b C7; bb's --island ruling): `project` is the entry's
    project key (``islands/<name>`` from the CLI). It never creates or widens an exception. `exceptions_path` is for
    tests only (a fixture file); every caller in the package leaves it None, the reviewed `EXCEPTIONS_FILE`."""
    project: str
    exceptions_path: Path | None = None


def _excepted(sel: ExceptedFor, toolchain: str, below: bool) -> str | None:
    """The project that lets this env in (None on an env at or above the floor), or ValueError."""
    path = Path(sel.exceptions_path) if sel.exceptions_path is not None else EXCEPTIONS_FILE
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ValueError(f"cannot read the exceptions file {path}: {exc}") from None
    entry = parse_exceptions_text(text, str(path)).get(sel.project)
    if entry is None:
        raise ValueError(f"the exceptions file {path.name} has no entry for {sel.project!r}; refusing")
    if not below:
        return None                    # a compliant env needs no exception: accepted, and not marked
    if entry["toolchain"] != toolchain:
        raise ValueError(f"the exception for {sel.project!r} names toolchain {entry['toolchain']}, the env has "
                         f"{toolchain}; refusing")
    return sel.project


def pinned_env(trusted_env=None, elan_home=None, *, allow_excepted: bool = False,
               excepted_for: ExceptedFor | None = None) -> PinnedEnv:
    """The trust anchors of `trusted_env` (default ``$TELPERION_LEAN_ENV``). The toolchain is the one its
    ``lean-toolchain`` names, found under `elan_home` (``$ELAN_HOME``, else ``~/.elan``) as elan lays it out.

    K-0b C7: a toolchain below TOOLCHAIN_FLOOR (or one the floor cannot be compared with) is refused, unless
    `allow_excepted` is set and `excepted_for` selects an exceptions-file entry whose toolchain is exactly the
    env's; the result is then marked (``excepted``). A selector is always checked: an unknown project is refused
    even on a compliant env. Only the CLI's --island sets `allow_excepted`; nothing under telperion/kernel/ does."""
    if excepted_for is not None and not allow_excepted:
        raise ValueError("an exception was selected but allow_excepted is False; refusing")
    env = trusted_env if trusted_env is not None else os.environ.get("TELPERION_LEAN_ENV")
    if not env:
        raise ValueError("no trusted env: pass trusted_env or set TELPERION_LEAN_ENV to the pinned Lean env")
    root = Path(_realpath(env))
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError as exc:
        raise ValueError(f"trusted env {root} has no readable lean-toolchain: {exc}") from None
    if not _TOOLCHAIN_RE.fullmatch(toolchain):
        raise ValueError(f"trusted env {root}: unexpected lean-toolchain {toolchain!r} (want origin/repo:version)")
    below = below_floor(toolchain)
    excepted = _excepted(excepted_for, toolchain, below) if excepted_for is not None else None
    if below and excepted is None:
        raise ValueError(f"trusted env toolchain {toolchain} below floor {TOOLCHAIN_FLOOR}")
    tdir = _elan_home(elan_home) / "toolchains" / toolchain.replace("/", "--").replace(":", "---")
    lean, libdir = tdir / "bin" / "lean", tdir / "lib" / "lean"
    if not os.access(lean, os.X_OK) or not libdir.is_dir():
        raise ValueError(f"toolchain {toolchain} of the trusted env is not installed at {tdir}")
    entries = sorted(_realpath(d) for d in root.glob(".lake/packages/*/.lake/build/lib/lean") if d.is_dir())
    own = root / ".lake" / "build" / "lib" / "lean"
    if own.is_dir():
        entries.append(_realpath(own))
    return PinnedEnv(str(root), toolchain, _realpath(lean), _realpath(libdir), tuple(entries), excepted)


def _trusted_files(pinned: PinnedEnv) -> list[str]:
    """The binary, then every file with a TRUSTED_SUFFIXES suffix under a trusted prefix (realpaths, sorted)."""
    files = {pinned.lean}
    for pre in pinned.prefixes:
        for dirpath, dirnames, filenames in os.walk(pre):
            dirnames.sort()
            for f in filenames:
                if f.endswith(TRUSTED_SUFFIXES):
                    files.add(_realpath(os.path.join(dirpath, f)))
    return sorted(files)


def _sha256(path: str) -> str:
    with open(path, "rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()


def _hash_all(files: list[str]) -> dict[str, str]:
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        return dict(zip(files, pool.map(_sha256, files)))


def build_trusted_manifest(trusted_env=None, path=None, elan_home=None, force: bool = False, *,
                           allow_excepted: bool = False, excepted_for: ExceptedFor | None = None) -> Path:
    """Write the sha256 manifest of the pinned env's trusted files to `path` (default `default_manifest_path`) and
    return its path. Run it once, by the owner, on the env as pinned. The manifest must be stored where no submission
    build can write, like the trusted files themselves. A below-floor env needs its exception (`pinned_env`)."""
    pinned = pinned_env(trusted_env, elan_home, allow_excepted=allow_excepted, excepted_for=excepted_for)
    out = Path(path) if path is not None else default_manifest_path(pinned.root)
    if out.exists() and not force:
        raise ValueError(f"trusted manifest {out} already exists; refusing to overwrite it without force (--force)")
    out.parent.mkdir(parents=True, exist_ok=True)
    data = {"version": MANIFEST_VERSION, "toolchain": pinned.toolchain, "lean": pinned.lean,
            "prefixes": list(pinned.prefixes), "files": _hash_all(_trusted_files(pinned))}
    tmp = out.with_name(out.name + f".tmp{secrets.token_hex(4)}")
    tmp.write_text(json.dumps(data, indent=1, sort_keys=True), encoding="utf-8")
    os.replace(tmp, out)
    return out


def verify_trusted_manifest(pinned: PinnedEnv, path) -> None:
    """Raise ValueError unless the trusted files are exactly the manifest's: the same toolchain, binary and prefixes,
    the same set of files and the same sha256 of each."""
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise ValueError(f"no readable trusted manifest at {path} (build it with build_trusted_manifest): {exc}") from None
    want = {"version": MANIFEST_VERSION, "toolchain": pinned.toolchain, "lean": pinned.lean,
            "prefixes": list(pinned.prefixes)}
    for k, v in want.items():
        if data.get(k) != v:
            raise ValueError(f"trusted manifest {path}: {k} is {data.get(k)!r}, the env has {v!r}")
    recorded = data.get("files")
    if not isinstance(recorded, dict):
        raise ValueError(f"trusted manifest {path} has no file list")
    files = _trusted_files(pinned)
    added = sorted(set(files) - set(recorded))
    removed = sorted(set(recorded) - set(files))
    if added or removed:
        raise ValueError(f"trusted files changed since the manifest: {len(added)} added (e.g. {added[:3]}), "
                         f"{len(removed)} removed (e.g. {removed[:3]})")
    changed = sorted(f for f, h in _hash_all(files).items() if recorded[f] != h)
    if changed:
        raise ValueError(f"trusted files changed since the manifest: {len(changed)} differ (e.g. {changed[:3]})")


def trusted_env_digest(pinned: PinnedEnv, path) -> str:
    """A machine-independent sha256 of a trusted manifest's CONTENT: the toolchain, then every trusted file's sha256
    keyed by its path relative to its trusted prefix (the toolchain's lib/lean, or a package dir relative to the env
    root) instead of the absolute paths the manifest itself records. Two machines of the same platform with the same pinned
    env get the same digest (the binary and shared libraries are platform files); a different Mathlib or toolchain gets another. Call it after `verify_trusted_manifest` (step 5 Task 6: the
    freeze's statement fingerprints and the checked theorem's fingerprint must come from the same trusted env)."""
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        files = dict(data["files"])
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise ValueError(f"no readable trusted manifest at {path}: {exc}") from None
    labels = [(pinned.libdir, "toolchain:lib/lean")]
    labels += [(e, "env:" + os.path.relpath(e, pinned.root)) for e in pinned.entries]
    labels.sort(key=lambda pl: len(pl[0]), reverse=True)              # the longest prefix first
    h = hashlib.sha256(f"toolchain\0{pinned.toolchain}\n".encode("utf-8"))
    keyed = []
    for f, sha in files.items():
        if f == pinned.lean:
            key = "toolchain:bin/lean"
        else:
            pre = next(((p, label) for p, label in labels if under_prefix(f, [p])), None)
            if pre is None:
                raise ValueError(f"trusted manifest {path} lists {f}, which is under no trusted prefix")
            key = f"{pre[1]}/{os.path.relpath(f, pre[0])}"
        keyed.append(f"{key}\0{sha}\n")
    for line in sorted(keyed):
        h.update(line.encode("utf-8"))
    return h.hexdigest()


_SCRIPT = r"""__IMPORTS__
import Lean

open Lean Meta Elab Term

namespace TelperionReplay

def tag : String := __TAG__
def targetModules : List Name := __TARGETS__
/-- The realpath each target module must resolve to: in the list run, the submission's .olean Python resolved; in the
replay run, its private COPY, which Python hashed ("" when there is none). -/
def expectOleans : List (Name × String) := __EXPECT__
def allowAxioms : Bool := __ALLOW_AXIOMS__
def allowSorry : Bool := __ALLOW_SORRY__
/-- List mode: only walk the untrusted closure and print the files it would read (`CLOSURE`); no replay. -/
def listOnly : Bool := __LIST_ONLY__
def trustedPrefixes : List String := __PREFIXES__
def searchPath : List System.FilePath := (__SEARCH__ : List String).map System.FilePath.mk

/-- One protocol line: the tag, then `s` flattened to a single line. -/
def line (s : String) : IO Unit :=
  IO.println s!"{tag}-{(s.replace "\n" " ").replace "\r" " "}"

def isTrustedFile (f : System.FilePath) : IO Bool := do
  let r := (← IO.FS.realPath f).toString
  return trustedPrefixes.any fun pre =>
    r == pre || r.startsWith (if pre.endsWith "/" then pre else pre ++ "/")

/-- `m`'s `.olean` as an `import` resolves it (`SearchPath.findWithExt`: the first entry holding the package root),
or none. An `.olean` that only a later entry holds would not be imported; it is refused, not read. -/
def locate (m : Name) : ExceptT String IO (Option System.FilePath) := do
  if let some f ← SearchPath.findWithExt searchPath "olean" m then
    if ← f.pathExists then return some f
  for d in searchPath do
    let f := modToFilePath d m "olean"
    if ← f.pathExists then
      throw s!"module {m}: an import would not find {f} (an earlier search-path entry holds the package root {m.getRoot}); refusing"
  return none

/-- Why this process's own imports are not all trusted, if they are not. -/
def checkLoaded (env : Environment) : IO (Option String) := do
  for m in env.header.moduleNames do
    let f ← findOLean m
    unless ← isTrustedFile f do
      return some s!"untrusted-library-module {m} {f}: the check imported it from outside the trusted prefixes"
  return none

/-- The parts of a module's `.olean`, each mapped once: one for a plain file; exported, server and private for a
`module`, read with the earlier parts as dependency regions as `Lean/Environment.lean:2079-2093` does. -/
def readParts (f : System.FilePath) : IO (Array ModuleData) := do
  let main ← unsafe CompactedRegion.read (α := ModuleData) f #[]
  if !main.1.isModule then return #[main.1]
  let server ← unsafe CompactedRegion.read (α := ModuleData) (OLeanLevel.server.adjustFileName f) #[main.2]
  let priv ← unsafe CompactedRegion.read (α := ModuleData) (OLeanLevel.private.adjustFileName f) #[main.2, server.2]
  return #[main.1, server.1, priv.1]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- The private (last) part, after checking that the parts agree: the same imports and module flag, and every
constant of an earlier part in the private one with the same type and universe parameters and the same kind, except
that a theorem, definition or opaque may be exported as an axiom. -/
def checkParts (f : System.FilePath) (parts : Array ModuleData) : Except String ModuleData := do
  let some priv := parts.back? | throw s!"{f}: no module data"
  let mut byName : Std.HashMap Name ConstantInfo := {}
  for c in priv.constants do
    byName := byName.insert c.name c
  for d in parts.pop do
    unless d.isModule == priv.isModule && d.imports == priv.imports do
      throw s!"{f}: its parts disagree on the module flag or the imports"
    for c in d.constants do
      let some p := byName[c.name]?
        | throw s!"{f}: {c.name} is in an exported part but not in the private part"
      unless c.levelParams == p.levelParams && c.type.equal p.type do
        throw s!"{f}: {c.name} has a different type or universe parameters in an exported part"
      unless kind c == kind p || (kind c == "axiom" && ["theorem", "def", "opaque"].contains (kind p)) do
        throw s!"{f}: {c.name} is a {kind c} in an exported part but a {kind p} in the private part"
  return priv

structure Closure where
  modules : Array Name := #[]                       -- untrusted, in discovery order
  consts : Std.HashMap Name ConstantInfo := {}
  target : Array Name := #[]                        -- the target modules' own constants
  declared : Array Name := #[]                      -- axioms declared in the untrusted closure (allowAxioms only)
  needs : Array Name := #[]                         -- trusted modules this process did not import
  files : Array (Name × System.FilePath) := #[]     -- every untrusted file read, with its module
  moduleOf : Std.HashMap Name Name := {}            -- each untrusted constant's module (replay adds none)

/-- The target's import closure: trusted modules stop the walk, untrusted ones are read as data. -/
def collect (env : Environment) : ExceptT String IO Closure := do
  let mut todo : Array Name := targetModules.toArray.reverse
  let mut seen : NameSet := {}
  let mut out : Closure := {}
  repeat
    let some m := todo.back? | break
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let some f ← locate m
      | throw s!"module {m} has no .olean in the search path (build it first)"
    if targetModules.contains m then
      let real := (← IO.FS.realPath f).toString
      let expected := ((expectOleans.find? (·.1 == m)).map (·.2)).getD ""
      unless real == expected do
        throw s!"olean-mismatch {m} resolves to {real}, expected {expected}; refusing"
    if ← isTrustedFile f then
      if targetModules.contains m then
        throw s!"target module {m} resolves to the trusted .olean {f}; refusing"
      if listOnly then
        continue
      if (env.getModuleIdx? m).isNone then
        out := { out with needs := out.needs.push m }
      else
        let g ← findOLean m
        if (← IO.FS.realPath g) != (← IO.FS.realPath f) then
          throw s!"module {m}: the closure resolves it to {f} but the check imported {g}"
      continue
    if (env.getModuleIdx? m).isSome then
      throw s!"untrusted .olean {f} has the name of the trusted module {m}"
    let parts ← readParts f
    let data ← match checkParts f parts with
      | .ok d => pure d
      | .error e => throw e
    let names := if parts.size == 1 then #[f]
      else #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
    for g in names do
      out := { out with files := out.files.push (m, ← IO.FS.realPath g) }
    for i in data.imports do
      todo := todo.push i.module
    for c in data.constants do
      if out.consts.contains c.name then
        throw s!"constant {c.name} is declared twice in the untrusted closure"
      if let .axiomInfo _ := c then
        unless allowAxioms do
          throw s!"the untrusted module {m} declares the axiom {c.name}; refusing"
        out := { out with declared := out.declared.push c.name }
      out := { out with consts := out.consts.insert c.name c, moduleOf := out.moduleOf.insert c.name m }
      if targetModules.contains m then
        out := { out with target := out.target.push c.name }
    out := { out with modules := out.modules.push m }
  return out

/-!
The replay loop below is ported from Lean v4.35.0 `src/lean/Lean/Replay.lean` (`Lean.Kernel.Environment.replay`,
Copyright (c) 2023 Kim Morrison, released under Apache 2.0). Two changes:
- it adds to the elaborator's `Environment` through `Lean.Environment.addDeclCore` (`Lean/Environment.lean:699`,
  `doCheck := true`, which runs the kernel check), instead of to a bare `Kernel.Environment`. The reason is that
  `Environment.ofKernelEnv` drops the import's realization context, and tactics then fail
  (`Environment.realizeConst: realizedImportedConsts is empty`). Every declaration still goes to the kernel, and
  constructors and recursors are compared with the kernel-generated ones;
- a lookup that upstream does with `[n]!` or `unreachable!` throws instead of panicking with a default value.
-/
namespace Replay

structure State where
  env : Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT (Std.HashMap Name ConstantInfo) <| StateRefT State IO

def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

def lookup (n : Name) (why : String) : M ConstantInfo := do
  match (← read)[n]? with
  | some ci => pure ci
  | none => throw <| .userError s!"{n} ({why}) is not in the untrusted closure"

def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 0 d none with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throw <| .userError <| (← ex.toMessageData {} |>.toString)

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let ci ← lookup name "a constant to replay"
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo   info => addDecl (Declaration.defnDecl   info)
        | .thmInfo    info =>
          -- A theorem identical to one already present is skipped, as upstream (the present one stays).
          if let some (.thmInfo info') := (← get).env.find? ci.name then
            if info.name == info'.name && info.type == info'.type &&
              info.levelParams == info'.levelParams && info.all == info'.all then
              return
          addDecl (Declaration.thmDecl    info)
        | .axiomInfo  info => addDecl (Declaration.axiomDecl  info)
        | .opaqueInfo info => addDecl (Declaration.opaqueDecl info)
        | .inductInfo info =>
          let lparams := info.levelParams
          let nparams := info.numParams
          let all ← info.all.mapM fun n => lookup n s!"in the block of {name}"
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun ci => do
            let .inductInfo v := ci
              | throw <| .userError s!"{ci.name} in the block of {name} is not an inductive"
            pure (ci, ← v.ctors.mapM fun n => lookup n s!"a constructor of {ci.name}")
          for (_, ctors) in ctorInfo do
            for ctor in ctors do
              replayConstants ctor.getUsedConstantsAsSet
          let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
            { name := ci.name
              type := ci.type
              ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
          addDecl (Declaration.inductDecl lparams nparams types false)
        | .ctorInfo info =>
          modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          replayConstant `Eq
          addDecl (Declaration.quotDecl)
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw <| .userError s!"while replaying declaration '{name}':\n{ex}"

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read)[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read)[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

/-- Replay `newConstants` into `env`, kernel-checking each; unsafe and `partial` constants are skipped. -/
def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Environment) : IO Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := newConstants) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end Replay

/-!
`sameConst` is the derived `BEq ConstantInfo` of Lean v4.35.0, written out by hand, because v4.34.0-rc2 (through
v4.34.1) derives no `BEq` for `ConstantInfo`, `InductiveVal`, `QuotKind` or `QuotVal` (`deriving Inhabited` at
`src/lean/Lean/Declaration.lean:302, 416, 420, 439`). The fields are those of v4.35.0
`src/lean/Lean/Declaration.lean` (`ConstantVal` :95, `AxiomVal` :101, `DefinitionVal` :120, `TheoremVal` :142,
`OpaqueVal` :156, `InductiveVal` :261, `ConstructorVal` :328, `RecursorRule` :348, `RecursorVal` :357, `QuotVal` :418,
`ConstantInfo` :430). v4.34.0-rc2's file has the same fields; it differs only in those four `deriving` lines.
- It is at least as strict as the derived instance. Names, name lists, numbers and flags are compared with `==`, as
  the derived instance compares them. The enums `ReducibilityHints`, `DefinitionSafety` and `QuotKind` are matched
  constructor by constructor, with no wildcard for an equal pair. Every `Expr` (each type, value
  and recursor rule's right-hand side) is compared with `Expr.equal`, which takes binder names and annotations into
  account (`Lean/Expr.lean:814-819`). The derived instance uses `==`, that is `Expr.eqv`, which ignores binder
  annotations (`:804-812`).
- Every pattern is an anonymous constructor that names each field, so a toolchain that adds or drops a field does not
  compile this script (fail closed) rather than skip the field. A constructor pair not matched below is unequal.
-/
def sameCV : ConstantVal → ConstantVal → Bool
  | ⟨n, lps, t⟩, ⟨n', lps', t'⟩ => n == n' && lps == lps' && t.equal t'

def sameRule : RecursorRule → RecursorRule → Bool
  | ⟨c, nf, rhs⟩, ⟨c', nf', rhs'⟩ => c == c' && nf == nf' && rhs.equal rhs'

def sameRules : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | r :: rs, r' :: rs' => sameRule r r' && sameRules rs rs'
  | _, _ => false

def sameHints : ReducibilityHints → ReducibilityHints → Bool
  | .opaque, .opaque | .abbrev, .abbrev => true
  | .regular h, .regular h' => h == h'
  | _, _ => false

def sameSafety : DefinitionSafety → DefinitionSafety → Bool
  | .unsafe, .unsafe | .safe, .safe | .partial, .partial => true
  | _, _ => false

def sameQuotKind : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

/-- `a` and `b` are the same constant: the same constructor, and every field equal (see above). -/
def sameConst : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo ⟨c, u⟩, .axiomInfo ⟨c', u'⟩ => sameCV c c' && u == u'
  | .defnInfo ⟨c, v, h, s, all⟩, .defnInfo ⟨c', v', h', s', all'⟩ =>
    sameCV c c' && v.equal v' && sameHints h h' && sameSafety s s' && all == all'
  | .thmInfo ⟨c, v, all⟩, .thmInfo ⟨c', v', all'⟩ => sameCV c c' && v.equal v' && all == all'
  | .opaqueInfo ⟨c, v, u, all⟩, .opaqueInfo ⟨c', v', u', all'⟩ =>
    sameCV c c' && v.equal v' && u == u' && all == all'
  | .quotInfo ⟨c, k⟩, .quotInfo ⟨c', k'⟩ => sameCV c c' && sameQuotKind k k'
  | .inductInfo ⟨c, np, ni, all, ctors, nn, isRec, u, refl⟩,
    .inductInfo ⟨c', np', ni', all', ctors', nn', isRec', u', refl'⟩ =>
    sameCV c c' && np == np' && ni == ni' && all == all' && ctors == ctors' && nn == nn' && isRec == isRec' &&
      u == u' && refl == refl'
  | .ctorInfo ⟨c, ind, cidx, np, nf, u⟩, .ctorInfo ⟨c', ind', cidx', np', nf', u'⟩ =>
    sameCV c c' && ind == ind' && cidx == cidx' && np == np' && nf == nf' && u == u'
  | .recInfo ⟨c, all, np, ni, nmot, nmin, rules, k, u⟩, .recInfo ⟨c', all', np', ni', nmot', nmin', rules', k', u'⟩ =>
    sameCV c c' && all == all' && np == np' && ni == ni' && nmot == nmot' && nmin == nmin' &&
      sameRules rules rules' && k == k' && u == u'
  | _, _ => false

/-- Every replayed (not skipped) constant is in `after` exactly as `consts` gives it. The one exception is upstream's
skip: a theorem identical in name, type, universe parameters and `all` to one in `before` keeps that one. -/
def fidelity (before after : Environment) (consts : Std.HashMap Name ConstantInfo) : Except String Unit := do
  for (n, ci) in consts.toList do
    if ci.isUnsafe || ci.isPartial then continue
    let some ci' := after.find? n | throw s!"{n} is missing after replay"
    if sameConst ci ci' then continue
    if let (.thmInfo t, some (.thmInfo t0)) := (ci, before.find? n) then
      if t.name == t0.name && t.type == t0.type && t.levelParams == t0.levelParams && t.all == t0.all &&
          sameConst (.thmInfo t0) ci' then
        continue
    throw s!"{n}: the replayed {kind ci'} differs from the {kind ci} in its .olean"

end TelperionReplay

__CALLBACK__

set_option maxHeartbeats 0 in
#eval show TermElabM Unit from do
  let env ← getEnv
  if let some e ← TelperionReplay.checkLoaded env then
    TelperionReplay.line s!"REPLAY FAILED {e}"
  else
    match ← (TelperionReplay.collect env).run.toBaseIO with
    | .error e => TelperionReplay.line s!"REPLAY FAILED reading the closure: {e}"
    | .ok (.error e) => TelperionReplay.line s!"REPLAY FAILED {e}"
    | .ok (.ok c) =>
      if TelperionReplay.listOnly then
        for (m, f) in c.files do
          TelperionReplay.line s!"CLOSURE {m}\t{f}"
        TelperionReplay.line s!"REPLAY LISTED {c.files.size}"
      else
        for (_, f) in c.files do
          TelperionReplay.line s!"READ {f}"
        if !c.needs.isEmpty then
          TelperionReplay.line s!"REPLAY NEEDS {" ".intercalate (c.needs.toList.map toString)}"
        else
          match ← (TelperionReplay.Replay.replay c.consts env).toBaseIO with
          | .error e => TelperionReplay.line s!"REPLAY FAILED {e}"
          | .ok env' =>
            if let .error e := TelperionReplay.fidelity env env' c.consts then
              TelperionReplay.line s!"REPLAY FAILED fidelity: {e}"
            else
              setEnv env'
              let mut axs : Array Name := #[]
              for n in c.target do
                if env'.contains n then
                  for a in ← collectAxioms n do
                    unless axs.contains a do axs := axs.push a
              let axList := (axs.map toString).qsort (· < ·)
              let declared := (c.declared.map toString).qsort (· < ·)
              if axs.contains ``sorryAx && !TelperionReplay.allowSorry then
                TelperionReplay.line s!"REPLAY FAILED the target module uses sorryAx (axioms={axList.toList})"
              else
                TelperionReplay.line (s!"REPLAY OK modules={c.modules.toList} constants={c.consts.size} " ++
                  s!"declared={declared.toList} axioms={axList.toList}")
                -- A fresh heartbeat budget (replay's allocations must not use it up); a runtime exception (heartbeats,
                -- deep recursion) is caught too, so that DONE is still printed.
                withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := __HEARTBEATS__ * 1000 }) do
                  withCurrHeartbeats do
                    tryCatchRuntimeEx (__CALLBACK_CALL__) fun ex => do
                      TelperionReplay.line s!"CALLBACK FAILED {← ex.toMessageData.toString}"
  TelperionReplay.line "DONE"
"""


def _targets(target_module) -> list[str]:
    return [target_module] if isinstance(target_module, str) else list(target_module)


_SECTION_NS_RE = re.compile(r"[A-Z][A-Za-z0-9_]*")
_CALLBACK_DEF = "def TelperionReplay.callback"


def as_section(callback_src: str, ns: str) -> str:
    """A composite replay's SECTION (K-1 K1-3): `callback_src`, a single check's callback text exactly as it renders
    today, inside `namespace TelperionK.<ns>`, with its one `def TelperionReplay.callback` renamed `def run` (its
    parameters kept). Every helper the callback defines is then namespaced per section, so sections never clash.
    ValueError unless `ns` is a plain capitalized identifier and the text defines the callback exactly once."""
    if not _SECTION_NS_RE.fullmatch(ns):
        raise ValueError(f"section namespace must be a capitalized identifier [A-Z][A-Za-z0-9_]*, not {ns!r}")
    n = callback_src.count(_CALLBACK_DEF)
    if n != 1:
        raise ValueError(f"a section's callback text must define {_CALLBACK_DEF} exactly once, not {n} times")
    return f"namespace TelperionK.{ns}\n\n" + callback_src.replace(_CALLBACK_DEF, "def run", 1) + f"\nend TelperionK.{ns}\n"


def render_replay_script(trusted_imports, target_module, trusted_prefixes, callback_src: str, nonce: str,
                         search_path=(), heartbeats: int = DEFAULT_HEARTBEATS, *, expect_oleans=None,
                         allow_axioms: bool = False,
                         allow_sorry: bool = False, list_only: bool = False,
                         callback_takes_closure: bool = False) -> str:
    """The Lean script that replays `target_module`'s untrusted closure and then runs `callback_src`.

    `callback_src` is trusted Lean source (ours, never the module's) that must define
    ``TelperionReplay.callback : Lean.Elab.Term.TermElabM Unit``; it prints through ``TelperionReplay.line``.
    `target_module` is a module name or a list of them. `expect_oleans` maps each target to the realpath its .olean
    must resolve to (anything else, or no entry, is ``olean-mismatch``). `allow_axioms` lets the untrusted closure
    declare axioms (listed as ``declared=[...]``) and `allow_sorry` lets the targets use ``sorryAx``; both are refused
    otherwise. `list_only` renders the LIST run: walk the closure, print a ``CLOSURE <module>\\t<file>`` line per
    file it would read and ``REPLAY LISTED n``, replay nothing. `search_path` is the full olean search path, in
    order, that the closure is resolved over. It is DATA here and is never this process's LEAN_PATH. The callback
    runs with a fresh budget of `heartbeats` (thousands, as the ``maxHeartbeats`` option), and an exception it raises,
    a runtime one included, is reported as ``CALLBACK FAILED``. With `callback_takes_closure` the callback is
    ``TelperionReplay.callback : TelperionReplay.Closure → TermElabM Unit``, called with the replayed closure."""
    if not re.fullmatch(r"[A-Za-z0-9]+", nonce):
        raise ValueError(f"nonce must be alphanumeric: {nonce!r}")
    imports = "\n".join(f"import {_module(m)}" for m in trusted_imports)
    targets = [_module(m) for m in _targets(target_module)]
    expect = expect_oleans or {}
    pairs = ", ".join(f"({lean_name_literal(m)}, {json.dumps(str(expect.get(m, '')))})" for m in targets)
    repl = {
        "__IMPORTS__": imports,
        "__TAG__": json.dumps(nonce),
        "__TARGETS__": "[" + ", ".join(lean_name_literal(m) for m in targets) + "]",
        "__EXPECT__": f"[{pairs}]",
        "__ALLOW_AXIOMS__": "true" if allow_axioms else "false",
        "__ALLOW_SORRY__": "true" if allow_sorry else "false",
        "__LIST_ONLY__": "true" if list_only else "false",
        "__PREFIXES__": _lean_strings(_realpath(p).rstrip("/") or "/" for p in trusted_prefixes),
        "__SEARCH__": _lean_strings(search_path),
        "__HEARTBEATS__": str(int(heartbeats)),
        "__CALLBACK_CALL__": "TelperionReplay.callback c" if callback_takes_closure else "TelperionReplay.callback",
        "__CALLBACK__": callback_src,
    }
    # ONE pass: a substituted value (a path, the callback source) is never scanned for placeholders again.
    return _PLACEHOLDER_RE.sub(lambda m: repl[m.group(0)], _SCRIPT)


def parse_replay_output(output: str, nonce: str, rc: int = 0) -> tuple[str, str, list[str], list[str]]:
    """(status, detail, lines, needed modules) from a run's output. Only lines carrying `nonce` count.

    Before the one REPLAY line come only ``READ <file>`` (the untrusted files the replay read) or, in list mode,
    ``CLOSURE <module>\\t<file>`` lines; see `pre_lines`. The status is OK, LISTED, FAILED, NEEDS or ERROR, and `lines`
    are the callback's lines (OK) or the CLOSURE lines (LISTED). It is ERROR when the protocol is broken (not exactly
    one REPLAY line, another line before it, not exactly one DONE as the last tagged line, a line after a FAILED,
    NEEDS or LISTED, an OK line without an axiom list), on a nonzero exit, and on a ``CALLBACK FAILED`` line (the
    callback lines are then still returned)."""
    if rc != 0:
        return "ERROR", f"lean exited {rc}: {output.strip()[-1500:]!r}", [], []
    tagged = [m.group(1) for m in re.finditer(rf"(?m)^{re.escape(nonce)}-(.*)$", output)]
    replay = [k for k, t in enumerate(tagged) if re.match(r"REPLAY (OK|FAILED|NEEDS|LISTED)\b", t)]
    if len(replay) != 1:
        return "ERROR", f"printed {len(replay)} REPLAY lines (want exactly one): {output.strip()[-1500:]!r}", [], []
    r = replay[0]
    pre = tagged[:r]
    if tagged.count("DONE") != 1 or tagged[-1] != "DONE" or \
            not all(t.startswith("READ ") or t.startswith("CLOSURE ") for t in pre):
        return "ERROR", f"protocol broken (no single final DONE after a REPLAY line): {output.strip()[-1500:]!r}", [], []
    kind, _, rest = tagged[r][len("REPLAY "):].partition(" ")
    body = tagged[r + 1:-1]
    if kind in ("NEEDS", "FAILED", "LISTED") and body:
        return "ERROR", f"lines after REPLAY {kind}", [], []
    if kind == "NEEDS":
        return "NEEDS", rest, [], rest.split()
    if kind == "FAILED":
        return "FAILED", rest, [], []
    if kind == "LISTED":
        closure = [t for t in pre if t.startswith("CLOSURE ")]
        return ("LISTED", rest, closure, []) if len(closure) == len(pre) else ("ERROR", "READ lines in list mode", [], [])
    if any(t.startswith("CLOSURE ") for t in pre):
        return "ERROR", "CLOSURE lines in a replay run", [], []
    if parse_axioms(rest) is None:
        return "ERROR", f"REPLAY OK line without an axiom list: {rest!r}", [], []
    failed = [t for t in body if t.startswith("CALLBACK FAILED")]
    if failed:
        return "ERROR", f"the callback failed: {failed[0][len('CALLBACK FAILED '):]}", body, []
    return "OK", rest, body, []


def pre_lines(output: str, nonce: str, kind: str) -> list[str]:
    """The payloads of the `kind` (``READ`` or ``CLOSURE``) lines before the REPLAY line."""
    out = []
    for m in re.finditer(rf"(?m)^{re.escape(nonce)}-(.*)$", output):
        t = m.group(1)
        if t.startswith("REPLAY "):
            break
        if t.startswith(kind + " "):
            out.append(t[len(kind) + 1:])
    return out


def parse_axioms(detail: str) -> list[str] | None:
    """The ``axioms=[a, b]`` list at the end of a REPLAY OK detail, or None."""
    m = re.search(r"\baxioms=\[([^\]]*)\]$", detail)
    if not m:
        return None
    return [a.strip() for a in m.group(1).split(",") if a.strip()]


def parse_declared(detail: str) -> list[str]:
    """The ``declared=[...]`` list of a REPLAY OK detail (axioms the untrusted closure declares), or []."""
    m = re.search(r"\bdeclared=\[([^\]]*)\]", detail)
    return [a.strip() for a in m.group(1).split(",") if a.strip()] if m else []


#: The setting that names the command prefix every Lean run goes through (a lock wrapper), as a shell command line,
#: e.g. `env <slot variable>=1 /path/to/leanlock.sh`. There is no default: unset or empty means no wrapper.
WRAPPER_VAR = "TELPERION_LEAN_WRAPPER"
#: K-5 (bb s-1): the phrase run_replay's set-up writes when a trusted env is not on `pinned_toolchain`; kernel.pipeline
#: full_reading reads it to tell "not run" from an error. One constant, written and read.
NOT_PINNED_PHRASE = "is not the pinned toolchain"
_WARNED = [False]
_ASSIGN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*=.*")


def default_wrapper() -> list[str]:
    """The command prefix before the pinned `lean` when a caller gives none: $TELPERION_LEAN_WRAPPER split as a shell
    would split it, or [] when it is unset or empty. There is no default path and nothing is looked up under the home
    directory. Unset, one line on stderr (once per process, never stdout) says that Lean runs unwrapped, since nothing
    then serializes Lean runs outside `prove --kernel`'s own lock. Set, the program it runs (its first word, or after
    `env` and NAME=value words, the first other word) must be an executable file or found on PATH; otherwise it is
    refused (ValueError), so a typo cannot silently drop the lock."""
    words = shlex.split(os.environ.get(WRAPPER_VAR, ""))
    if not words:
        if not _WARNED[0]:
            _WARNED[0] = True
            print(f"telperion: no Lean lock wrapper is set ({WRAPPER_VAR}); Lean runs unwrapped", file=sys.stderr)
        return []
    progs = [words[0]]
    if os.path.basename(words[0]) == "env":
        rest = [w for w in words[1:] if not (w.startswith("-") or _ASSIGN.fullmatch(w))]
        if rest:
            progs.append(rest[0])
    for w in progs:
        if shutil.which(w) is None:
            raise ValueError(f"{WRAPPER_VAR} names {w!r}, which is not an executable file or on PATH; refusing to run "
                             f"Lean without the wrapper it names")
    return words


def submission_paths(project=None, untrusted_paths=()) -> list[str]:
    """The submission's olean dirs (realpaths): `<project>/.lake/build/lib/lean`, if it exists, then
    `untrusted_paths`."""
    out = []
    if project is not None:
        own = Path(project) / ".lake" / "build" / "lib" / "lean"
        if own.is_dir():
            out.append(_realpath(own))
    out += [_realpath(p) for p in untrusted_paths]
    return list(dict.fromkeys(out))


def _check_disjoint(pinned: PinnedEnv, untrusted: list[str]) -> None:
    for u in untrusted:
        if under_prefix(u, pinned.prefixes):
            raise ValueError(f"submission dir {u} lies under a trusted prefix; refusing")
        if any(under_prefix(t, [u]) for t in pinned.prefixes):
            raise ValueError(f"submission dir {u} contains a trusted prefix; refusing")


def resolve_olean(search, module: str) -> str | None:
    """The realpath of `module`'s .olean as an import resolves it (``SearchPath.findWithExt``: the first entry holding
    the package root, as a directory or as ``<root>.olean``), or None when that file does not exist."""
    parts = _module(module).split(".")
    for d in search:
        if os.path.isdir(os.path.join(d, parts[0])) or os.path.exists(os.path.join(d, parts[0] + ".olean")):
            f = os.path.join(d, *parts) + ".olean"
            return _realpath(f) if os.path.isfile(f) else None
    return None


def _part(path: str) -> str:
    """Which part of a module's olean a file is: ``olean``, ``olean.server`` or ``olean.private``."""
    for suffix in (".olean.server", ".olean.private", ".olean"):
        if path.endswith(suffix):
            return suffix[1:]
    raise ValueError(f"not an olean part: {path}")


def closure_digest(entries) -> str:
    """sha256 of the closure list (sorted ``[module, part, sha256]`` triples), as compact JSON: the ``olean_sha256``
    that binds a check to every untrusted byte it replayed."""
    return hashlib.sha256(json.dumps(sorted(map(list, entries)), separators=(",", ":")).encode()).hexdigest()


def default_manifest_path(trusted_env=None) -> Path:
    """Where the trusted manifest of `trusted_env` lives by default: ``$TELPERION_TRUSTED_MANIFEST`` if set, else
    ``~/telperion-tools/trusted-manifests/<sha256 of lean-toolchain + lake-manifest.json>.json``, OUTSIDE the env, so
    that no build in the env (or in a submission) writes it."""
    if os.environ.get("TELPERION_TRUSTED_MANIFEST"):
        return Path(os.environ["TELPERION_TRUSTED_MANIFEST"])
    env = trusted_env if trusted_env is not None else os.environ.get("TELPERION_LEAN_ENV")
    if not env:
        raise ValueError("no trusted env: pass trusted_env or set TELPERION_LEAN_ENV to the pinned Lean env")
    h = hashlib.sha256()
    for name in ("lean-toolchain", "lake-manifest.json"):
        f = Path(env) / name
        h.update(name.encode() + b"\0" + (f.read_bytes() if f.is_file() else b"") + b"\0")
    return Path(os.path.expanduser("~/telperion-tools/trusted-manifests")) / f"{h.hexdigest()}.json"


MANIFEST_HINT = "build it with `telperion trusted-manifest build --env {env}`"


DEFAULT_MEMORY_MB = _POLICY_MEMORY_MB          # an alias of trust.policy's (K-0b C11, bb N-2)
_NO_CALLBACK = "def TelperionReplay.callback : Lean.Elab.Term.TermElabM Unit := pure ()\n"


def _lean_cmd(prefix, pinned: PinnedEnv, script: Path, memory_mb) -> list[str]:
    """The pinned lean on `script`, LEAN_PATH = the trusted entries only, with ``--memory`` when `memory_mb` is set."""
    mem = [f"--memory={int(memory_mb)}"] if memory_mb else []
    return [*prefix, "env", f"LEAN_PATH={os.pathsep.join(pinned.entries)}", pinned.lean, *mem, str(script)]


#: Free space the temp dir must keep beyond the private copy of the untrusted closure.
COPY_FREE_MARGIN = 1 << 30


def _fs_type(path) -> str | None:
    """The filesystem type of *path* from /proc/self/mounts (Linux), or None."""
    try:
        mounts = Path("/proc/self/mounts").read_text().splitlines()
    except OSError:
        return None
    real, best = os.path.realpath(path), (None, "")
    for line in mounts:
        parts = line.split()
        if len(parts) >= 3 and (real == parts[1] or real.startswith(parts[1].rstrip("/") + "/")) \
                and len(parts[1]) >= len(best[1]):
            best = (parts[2], parts[1])
    return best[0]


def copy_space_problem(files, dest) -> str | None:
    """R-2 (bb, REVIEW_OVERLAY_WEIL_236dea6): the private copy of the untrusted closure goes to the run dir *dest*,
    which is under the TEMP dir (TMPDIR), not under the project. Why it cannot fit there (the files' total plus
    `COPY_FREE_MARGIN` against the free space of *dest*'s filesystem), or None. A large closure (weil's is about 13 GB)
    on a tmpfs /tmp lands in RAM, so the message names the filesystem type when it can."""
    need = 0
    for f in files:
        try:
            need += os.path.getsize(f)
        except OSError:
            pass                    # a listed file that vanished: the copy itself reports it
    try:
        free = shutil.disk_usage(dest).free
    except OSError as exc:
        return f"cannot read the free space of the temp dir {dest}: {exc}"
    if free >= need + COPY_FREE_MARGIN:
        return None
    fs = _fs_type(dest)
    return (f"the private copy of the untrusted closure needs {need} bytes (+{COPY_FREE_MARGIN} margin) in the temp dir "
            f"{dest} ({fs or 'filesystem type unknown'}), which has {free} free; set TMPDIR to a disk-backed directory "
            "with room for it")


def copy_space_warning(dest) -> str | None:
    """N-2 (bb, REVIEW_OVERLAY_R1R2_FIX): a warning when the run dir *dest* is on a tmpfs, even though the copy fits:
    the copy then lives in RAM, next to a replay that may be given most of it (`--memory-mb`). None otherwise."""
    if _fs_type(dest) != "tmpfs":
        return None
    return (f"warning: the private copy of the untrusted closure is on a tmpfs ({dest}), so it takes RAM from the "
            "replay; set TMPDIR to a disk-backed directory")


def run_replay(target_module, callback_src: str, *, project=None, untrusted_paths=(),
               trusted_imports=("Mathlib",), trusted_env=None, manifest=None, elan_home=None,
               wrapper: list[str] | None = None, timeout: int = 1800, heartbeats: int = DEFAULT_HEARTBEATS,
               allow_axioms: bool = False, allow_sorry: bool = False, expect_oleans=None,
               prefixes_override=None, memory_mb: int | None = DEFAULT_MEMORY_MB,
               callback_takes_closure: bool = False, allow_excepted: bool = False,
               excepted_for: ExceptedFor | None = None, pinned_toolchain: str | None = None) -> ReplayResult:
    """Replay `target_module` (a name, or a list of names) from the submission's olean dirs (see `submission_paths`)
    into a process that imports only `trusted_imports` from the pinned `trusted_env`, then run `callback_src` (see
    render_replay_script).

    Before running, the trusted files are checked against `manifest` (default `default_manifest_path`). Then:

    1. a LIST run (``import Lean`` only, nothing replayed) walks the untrusted closure over the submission's dirs and
       prints every file the replay would read;
    2. those files are COPIED into the private 0700 run dir and hashed there (the run dir is under the TEMP dir,
       TMPDIR; `copy_space_problem` refuses first when the copy cannot fit there);
    3. the replay run resolves the untrusted modules ONLY from the copies (expect_oleans = the copies' realpaths) and
       prints every untrusted file it read, which must be exactly the copies; the copies must hash the same after
       the run (a sanity check: no other process should reach them, though a same-user writer still can, as long as
       there is no sandbox).

    `ReplayResult.olean_sha256` is `closure_digest` of the copies (`olean_closure`). Both runs use the pinned
    ``lean`` (through `wrapper`, leanlock by default) with ``--memory=<memory_mb>`` (Lean's own allocation bound, a
    best-effort limit until the sandbox; None for none) and LEAN_PATH = the trusted entries only. If the closure needs
    a trusted module that is not imported, it is added and the replay run is repeated once. `expect_oleans` and
    `prefixes_override` replace the expected target oleans and the trusted prefixes given to the replay script
    (tests only). `callback_takes_closure` is passed to render_replay_script for the replay run. `allow_axioms` is
    for tests of the replay itself only: no check passes it (Ruling 10, untrusted axioms are refused).
    `allow_excepted`/`excepted_for` go to `pinned_env`; every result after a set-up under an exception carries
    ``excepted`` (K-0b C7)."""
    prefix = default_wrapper() if wrapper is None else list(wrapper)
    targets = _targets(target_module)
    try:
        pinned = pinned_env(trusted_env, elan_home, allow_excepted=allow_excepted, excepted_for=excepted_for)
        if pinned_toolchain is not None and pinned.toolchain != pinned_toolchain:
            # K-5 (bb Z-2 tie 1; Door B only): check-built's sections have run on one toolchain, before any Lean
            raise ValueError(f"the trusted env's toolchain {pinned.toolchain} {NOT_PINNED_PHRASE} "
                             f"{pinned_toolchain} that check-built's sections run on")
        # a project that IS the pinned env adds no submission dir: its own build dir is a trusted prefix
        proj = None if project is not None and _realpath(project) == pinned.root else project
        untrusted = submission_paths(proj, untrusted_paths)
        _check_disjoint(pinned, untrusted)
        mpath = Path(manifest) if manifest is not None else default_manifest_path(pinned.root)
        if not mpath.is_file():
            raise ValueError(f"no readable trusted manifest at {mpath}; " + MANIFEST_HINT.format(env=pinned.root))
        verify_trusted_manifest(pinned, mpath)
        env_sha = trusted_env_digest(pinned, mpath)
        for m in targets:
            _module(m)
    except (OSError, ValueError) as exc:
        return ReplayResult("ERROR", f"cannot set up the replay: {exc}")

    def _R(*a, **k) -> ReplayResult:                    # every result from here on names the exception it ran under
        return ReplayResult(*a, **k, excepted=pinned.excepted)
    prefixes = pinned.prefixes if prefixes_override is None else tuple(prefixes_override)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    rdir = Path(_realpath(tempfile.mkdtemp(prefix="telperion_replay_")))     # 0700, outside any project
    copies_dir = rdir / "olean"
    copies_dir.mkdir()
    script = rdir / "Replay.lean"

    def run(src: str) -> tuple[int, str]:
        script.write_text(src, encoding="utf-8")
        return run_lean(_lean_cmd(prefix, pinned, script, memory_mb), rdir, timeout, env=env)

    try:
        # 1. list the untrusted closure over the submission's dirs
        closure: list[tuple[str, str]] = []
        if targets:
            search = [*pinned.entries, pinned.libdir, *untrusted]
            expect = {m: resolve_olean(search, m) or "" for m in targets}
            nonce = f"TR{secrets.token_hex(16)}"
            try:
                src = render_replay_script(["Lean"], targets, pinned.prefixes, _NO_CALLBACK, nonce, search,
                                           heartbeats, expect_oleans=expect, list_only=True,
                                           allow_axioms=allow_axioms)
                rc, out = run(src)
            except ValueError as exc:
                return _R("ERROR", str(exc))
            except (OSError, subprocess.TimeoutExpired) as exc:
                return _R("ERROR", f"replay did not finish (list run): {exc}")
            status, detail, lines, _ = parse_replay_output(out, nonce, rc)
            if status != "LISTED":
                return _R(status if status == "FAILED" else "ERROR",
                                    detail if status == "FAILED" else f"list run: {detail}", [], out)
            for ln in lines:
                mod, sep, f = ln[len("CLOSURE "):].partition("\t")
                if not sep:
                    return _R("ERROR", f"malformed CLOSURE line {ln!r}", [], out)
                closure.append((mod, f))
        # 2. copy every listed file into the private run dir, keeping its path below its submission dir
        problem = copy_space_problem([f for _, f in closure], rdir)
        if problem:
            return _R("ERROR", problem, [], "")
        warning = copy_space_warning(rdir)
        if warning:
            print(warning, file=sys.stderr)
        copies: dict[str, tuple[str, str]] = {}            # copy realpath -> (module, part)
        main_copy: dict[str, str] = {}
        try:
            for mod, f in closure:
                base = next((u for u in untrusted if under_prefix(f, [u])), None)
                if base is None:
                    return _R("ERROR", f"listed file {f} is in no submission dir", [], "")
                dst = copies_dir / os.path.relpath(f, base)
                if dst.exists():
                    return _R("ERROR", f"two listed files map to the copy {dst}", [], "")
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(f, dst)
                copies[str(dst)] = (mod, _part(str(dst)))
                if _part(str(dst)) == "olean":
                    main_copy[mod] = str(dst)
            entries = sorted((mod, part, _sha256(c)) for c, (mod, part) in copies.items())
        except OSError as exc:      # e.g. a listed file vanished or changed type between the list run and the copy
            return _R("ERROR", f"cannot copy or hash a listed untrusted file into the run dir: {exc}", [], "")
        missing = [m for m in targets if m not in main_copy]
        if missing:
            return _R("ERROR", f"the list run did not list the target olean of {missing}", [], "")
        # 3. replay from the copies only
        search = [*pinned.entries, pinned.libdir, str(copies_dir)]
        expect = dict(expect_oleans) if expect_oleans is not None else {m: main_copy.get(m, "") for m in targets}
        imports = list(dict.fromkeys(trusted_imports))
        for _attempt in range(2):
            nonce = f"TR{secrets.token_hex(16)}"
            try:
                src = render_replay_script(imports, targets, prefixes, callback_src, nonce, search, heartbeats,
                                           expect_oleans=expect, allow_axioms=allow_axioms, allow_sorry=allow_sorry,
                                           callback_takes_closure=callback_takes_closure)
                rc, out = run(src)
            except ValueError as exc:
                return _R("ERROR", str(exc))
            except (OSError, subprocess.TimeoutExpired) as exc:
                return _R("ERROR", f"replay did not finish: {exc}")
            status, detail, lines, needs = parse_replay_output(out, nonce, rc)
            if status == "NEEDS":
                if any(n in imports for n in needs):
                    return _R("ERROR", f"replay still needs {needs} after importing them", [], out)
                imports += needs
                continue
            if status == "LISTED":
                return _R("ERROR", "a list result from the replay run", [], out)
            res = _R(status, detail, lines, out, parse_axioms(detail) if status == "OK" else None)
            res.tag = nonce
            if status == "OK":
                read = set(pre_lines(out, nonce, "READ"))
                if read != set(copies):
                    return _R("ERROR", f"the replay read {sorted(read - set(copies))[:3]} beyond the copies "
                                        f"or missed {sorted(set(copies) - read)[:3]}", lines, out)
                if sorted((mod, part, _sha256(c)) for c, (mod, part) in copies.items()) != entries:
                    return _R("ERROR", "a copied olean changed during the run", lines, out)
                res.declared = parse_declared(detail)
                res.olean_closure = [list(e) for e in entries]
                res.olean_sha256 = closure_digest(entries)
                res.trusted_env_sha256 = env_sha
            return res
        return _R("ERROR", f"replay needs more trusted modules after one retry: {detail}", [], out)
    finally:
        shutil.rmtree(rdir, ignore_errors=True)
