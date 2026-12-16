"""The single statement-identity service (KERNEL_BRIDGE_ARCH v0.3, the kernel/identity.py paragraph and O4; R1C
C-1, arch/r2/r1c/C1_O4_NOTE_v0.1_scratch.md). L2: the standard library and telperion's checks, trust and kernel only.

THE THREE TIES (what makes a checked theorem the statement it claims to be):
- the kernel tie (Door A): `main`'s type is literally `stmt`, read from the composite replay's TIE section. It is here,
  moved verbatim from kernel/sections.py (which keeps TieSection and re-exports these names); kernel/verdict.py reads
  TieResult from here (row 10).
- the fingerprint tie: Lean's statement fingerprint (checks/fingerprint, its parser reused unchanged), compared where
  a record meets a replay (islands.py's registered readings). Not moved: the comparison is a string equality whose
  caller phrases its own refusal.
- the frozen tie: a checked theorem's fingerprint against the node's frozen statement fingerprint in FREEZE.toml
  (missions/process.statement_fingerprint_problem). Not moved: it reads a missions file, and kernel/ imports no
  missions module (tests/test_layers.py).

THE SYNTACTIC CROSS-CHECKS (the ARCH's "syntactic cross-check"): they compare a declaration with a TEXT type, by
elaborating `theorem <guard> : <intended text> := <name>` (or an `Iff.rfl` example for a definition). They are a
cross-check beside the ties, not the identity of record. Moved from statement_match.py and signature_gate.py, verbatim
but for one change: the three checks that run Lean take the runner as a keyword (`run`, and `splice` for
check_signatures' prelude), so this module imports neither telperion.verify (a dev-loop runner) nor
telperion.negative_control. statement_match.py and signature_gate.py stay as aliases: their pure names are these
objects, and their Lean-running functions pass the dev-loop runner, read from their own module at call time.

conjecture1_proved = False."""
from __future__ import annotations

import json
import re
from dataclasses import dataclass, field

from ..checks.lean_replay import ReplayResult
from ..trust.names import check_name


# ---------------------------------------------------------------- the kernel tie (moved from kernel/sections.py)
_TIE_CALLBACK = """open Lean Meta Elab Term

def tpName (xs : List String) : Name := xs.foldl Name.mkStr Name.anonymous

/-- K-2 TIE: one tagged line. MATCH iff main is a theorem from the Tie module, stmt a definition of type Prop from
the Stmt module, and main's type is syntactically the constant stmt (not defeq). -/
def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit := do
  let env ← getEnv
  let mainN := tpName __MAIN__
  let stmtN := tpName __STMT__
  let tieMod := tpName __TIE_MOD__
  let stmtMod := tpName __STMT_MOD__
  match env.find? mainN, env.find? stmtN with
  | none, _ => TelperionReplay.line "TIE MISSING main"
  | some _, none => TelperionReplay.line "TIE MISSING stmt"
  | some mi, some si =>
    let mut bad : Array String := #[]
    match mi with
    | .thmInfo _ => pure ()
    | _ => bad := bad.push "main is not a theorem"
    if c.moduleOf.get? mainN != some tieMod then
      bad := bad.push s!"main's module is {c.moduleOf.get? mainN}"
    match si with
    | .defnInfo _ => pure ()
    | _ => bad := bad.push "stmt is not a definition"
    if si.type != Expr.sort Level.zero then
      bad := bad.push s!"stmt's type is not Prop: {si.type}"
    if c.moduleOf.get? stmtN != some stmtMod then
      bad := bad.push s!"stmt's module is {c.moduleOf.get? stmtN}"
    if mi.type != Expr.const stmtN [] then
      bad := bad.push s!"main's type is not the constant stmt: {mi.type}"
    if bad.isEmpty then
      TelperionReplay.line "TIE MATCH"
    else
      TelperionReplay.line s!"TIE MISMATCH {(String.intercalate "; " bad.toList).take 500}"
"""

_TIE_RE = re.compile(r"TIE (?:(MATCH)|MISMATCH (\S.*)|MISSING (main|stmt))")


@dataclass(frozen=True)
class TieResult:
    status: str                    # MATCH | MISMATCH | MISSING | ERROR
    detail: str = ""


def _name_data(name: str) -> str:
    """A dotted name's components as a Lean `List String` literal: data, never syntax."""
    return "[" + ", ".join(json.dumps(c) for c in check_name(name)) + "]"


def render_tie_callback(rand: str) -> str:
    """The TIE callback for the modules TpK_<rand>_Stmt/_Tie and the constants TpK_<rand>.main/.stmt."""
    if not re.fullmatch(r"[0-9a-f]{16}", rand or ""):
        raise ValueError(f"rand must be 16 lowercase hex characters, not {rand!r}")
    ns = f"TpK_{rand}"
    repl = {"__MAIN__": _name_data(f"{ns}.main"), "__STMT__": _name_data(f"{ns}.stmt"),
            "__TIE_MOD__": _name_data(f"{ns}_Tie"), "__STMT_MOD__": _name_data(f"{ns}_Stmt")}
    return re.sub(r"__[A-Z_]+__", lambda m: repl[m.group(0)], _TIE_CALLBACK)


def parse_tie(view: ReplayResult) -> TieResult:
    """The TIE verdict, read ONLY from the TIE slice: exactly one tagged line, and it is a well-formed TIE line."""
    if view.status != "OK":
        return TieResult("ERROR", f"replay {view.status}: {view.detail}")
    if len(view.lines) != 1:
        return TieResult("ERROR", f"the TIE slice holds {len(view.lines)} tagged lines, not exactly one")
    m = _TIE_RE.fullmatch(view.lines[0])
    if not m:
        return TieResult("ERROR", f"malformed TIE line {view.lines[0][:120]!r}")
    if m.group(1):
        return TieResult("MATCH", "")
    if m.group(2):
        return TieResult("MISMATCH", m.group(2))
    return TieResult("MISSING", m.group(3))


# ---------------------------------------------------------- the syntactic cross-checks (from statement_match.py)
@dataclass
class StatementMatchResult:
    """Outcome of checking each named decl against its intended type."""

    all_match: bool
    matched: list = field(default_factory=list)          # decl names whose type = intended
    mismatched: dict = field(default_factory=dict)       # name -> the Lean type-mismatch error
    elapsed_s: float = 0.0

    def summary(self) -> str:
        tag = "OK" if self.all_match else "MISMATCH"
        m = f"; {len(self.mismatched)} mismatch(es): {sorted(self.mismatched)}" if self.mismatched else ""
        return f"[{tag}] {len(self.matched)}/{len(self.matched)+len(self.mismatched)} statements match{m}"


def statement_match_check(intended, *, env_dir, run, imports=("import Mathlib",),
                          prelude="", allow_axioms=(), batch=True):
    """Check each declaration states its INTENDED proposition.

    ``intended``: ``{fully_qualified_decl_name -> intended_type_str}``.  For each, emit
    ``theorem __sigmatch_… : <intended> := @<name>`` on top of ``imports``/``prelude``
    (which must bring ``<name>`` into scope) and elaborate.  A decl whose type is defeq
    to its intended type passes; otherwise the type mismatch is recorded.  Returns a
    :class:`StatementMatchResult`.

    ``batch`` (default) runs ALL checks in ONE ``lake env lean`` invocation — a single
    ``import Mathlib`` load instead of one per decl.  Measured ~N× faster (3 checks:
    4.3s batched vs 14.4s separate), the practical warm-tier win for an audit of many
    statements (`lean --stdin` is single-shot, so a persistent server is the only way
    to amortise the load across *separate* calls — that is the LSP path, deferred).  On
    an all-match batch this returns immediately; on ANY failure it re-runs per-decl to
    ATTRIBUTE the mismatch to the exact declaration.  ``batch=False`` forces per-decl.
    """
    import time

    head = "\n".join(imports) + ("\n" + prelude if prelude else "") + "\n"
    items = list(intended.items())
    t0 = time.time()

    if batch and len(items) > 1:
        body = head + "".join(
            f"theorem __sigmatch_{i}_{_safe(name)} : {typ} := @{name}\n"
            for i, (name, typ) in enumerate(items))
        r = run(body, env_dir=env_dir, allow_axioms=allow_axioms)
        if r.okay:
            return StatementMatchResult(
                all_match=True, matched=[n for n, _ in items], mismatched={},
                elapsed_s=time.time() - t0)
        # a mismatch is present but not attributable from the batch — fall through
        # to the per-decl pass (correctness over speed once something is wrong).

    matched, mismatched = [], {}
    for i, (name, typ) in enumerate(items):
        check = head + f"theorem __sigmatch_{i}_{_safe(name)} : {typ} := @{name}\n"
        r = run(check, env_dir=env_dir, allow_axioms=allow_axioms)
        if r.okay:
            matched.append(name)
        else:
            mismatched[name] = (r.errors[0] if r.errors else "elaboration failed")
    return StatementMatchResult(
        all_match=(len(mismatched) == 0), matched=matched, mismatched=mismatched,
        elapsed_s=time.time() - t0,
    )


def statement_match_example(theorem_name: str, explicit_type: str) -> str:
    """Return a Lean `example` line that kernel-enforces the theorem's statement.

    Emits exactly::

        example : <explicit_type> := <theorem_name>\\n

    When this line is compiled alongside the theorem, Lean's kernel checks that
    ``theorem_name``'s type is definitionally equal to ``explicit_type``.  Any
    statement drift -- a weakening, a different type, a wrong arity -- is a
    compile error rather than a silent divergence.

    The caller is responsible for passing the SAME type string used in the
    theorem's own signature (single-sourced); that identity is what makes this
    a drift net, not just a comment.

    conjecture1_proved = False.
    """
    return f"example : {explicit_type} := {theorem_name}\n"


def _safe(name: str) -> str:
    return "".join(ch if (ch.isalnum() or ch == "_") else "_" for ch in name)


def def_identity_check(name, binder, intended_body, *, env_dir, run,
                       imports=("import Mathlib",), prelude=""):
    """Check a Prop-valued DEFINITION unfolds to its intended body (via ``Iff.rfl``).

    For ``def foo (x) : Prop := <body>``, emit ``example (x) : foo x ↔ <intended_body>
    := Iff.rfl`` — passes iff the def IS the intended body definitionally.  ``binder``
    is the argument list (e.g. ``"(ρ : Branch → ℝ)"``) and the application ``foo <args>``
    is formed from it.  Returns ``(ok: bool, error: str|None)``.
    """

    args = " ".join(b.strip("() ").split(" ")[0] for b in binder.split(")(")) if binder else ""
    head = "\n".join(imports) + ("\n" + prelude if prelude else "") + "\n"
    check = head + f"example {binder} : {name} {args} ↔ ({intended_body}) := Iff.rfl\n"
    r = run(check, env_dir=env_dir)
    return r.okay, (r.errors[0] if r.errors else None)


# ----------------------------------------------------------- the syntactic cross-checks (from signature_gate.py)
def forall_type(binders: str, statement: str) -> str:
    """Build the full ∀-type ``∀ <binders>, <statement>`` (statement alone if no
    binders).  Pass the binder text VERBATIM as it appears in the theorem signature
    (``{s : ℂ} (hs : 1 ≤ s.re) {N : ℕ}``) so the guard's ``:= <name>`` body matches
    the decl's binder info exactly.  A hypothesis binder may equivalently appear as
    ``H →`` inside ``statement`` (``∀ {σ : ℝ}, 1 ≤ σ → …``) — both are defeq."""
    binders = binders.strip()
    return f"∀ {binders}, {statement}" if binders else statement


def sig_guard_name(name: str) -> str:
    return f"{name}__sig_guard"


def build_sig_guards(expected: dict) -> str:
    """The guard block: one ``theorem <name>__sig_guard : <intended> := <name>`` per
    entry.  Pure text — unit-testable offline, no Lean needed."""
    return "\n".join(
        f"theorem {sig_guard_name(n)} : {t} := {n}" for n, t in expected.items()
    )


@dataclass
class SignatureMatch:
    """Per-declaration signature verdict."""

    name: str
    intended: str
    matches: object          # bool | None (None = not reached: base proof failed)
    detail: str = ""


@dataclass
class SignatureResult:
    """Outcome of the signature/statement-match gate.

    * ``base``       — the underlying proof verification of ``content`` (compile +
      axiom check of the named decls).
    * ``matches``    — per-decl :class:`SignatureMatch`.
    * ``all_match``  — every named decl's type is defeq to its intended proposition.
    * ``okay``       — ``base.okay and base.axioms_clean and all_match``: the proofs
      compile axiom-clean AND every decl states exactly the intended claim.
    """

    okay: bool
    base: VerifyResult
    matches: dict = field(default_factory=dict)
    all_match: bool = False
    detail: str = ""


def check_signatures(
    content: str,
    *,
    env_dir,
    run,
    splice,
    expected: dict,
    prelude: str = "",
    allow_axioms=(),
    timeout: int = 600,
    server=None,
) -> SignatureResult:
    """Assert each named decl in ``content`` states its intended proposition.

    ``expected``: ``{decl_name -> intended full type}`` (use :func:`forall_type`).
    First verifies ``content`` (proof + axioms of the named decls); if the proof
    itself does not compile, returns early (signatures moot).  Then appends the
    guard block and verifies: a clean pass means every guard elaborated, i.e. every
    decl's type matches.  On failure, re-checks each guard alone to attribute the
    mismatch to specific decls.
    """
    names = list(expected)
    spliced = splice(content, prelude)

    # ---- proof-level verification of the real decls (compile + axioms). --------
    base = run(
        spliced, env_dir=env_dir, decls=names,
        allow_axioms=allow_axioms, timeout=timeout, server=server,
    )
    if not base.okay:
        return SignatureResult(
            okay=False, base=base,
            matches={n: SignatureMatch(n, expected[n], None,
                                       "base content did not compile") for n in names},
            all_match=False,
            detail="base content did not compile; signatures not checked",
        )

    # ---- fast path: all guards in one file. ------------------------------------
    guards = build_sig_guards(expected)
    full = spliced.rstrip() + "\n\n" + guards + "\n"
    guard_names = [sig_guard_name(n) for n in names]
    g = run(
        full, env_dir=env_dir, decls=guard_names,
        allow_axioms=allow_axioms, timeout=timeout, server=server,
    )
    if g.okay:
        matches = {
            n: SignatureMatch(n, expected[n], True, "type matches intended proposition")
            for n in names
        }
        return SignatureResult(
            okay=bool(base.axioms_clean), base=base, matches=matches,
            all_match=True,
            detail=("all signatures match"
                    + ("" if base.axioms_clean else "; but base axioms DIRTY")),
        )

    # ---- attribution: re-check each guard alone. -------------------------------
    matches = {}
    for n in names:
        one = spliced.rstrip() + "\n\n" + f"theorem {sig_guard_name(n)} : {expected[n]} := {n}\n"
        gg = run(
            one, env_dir=env_dir, decls=[sig_guard_name(n)],
            allow_axioms=allow_axioms, timeout=timeout, server=server,
        )
        if gg.okay:
            matches[n] = SignatureMatch(n, expected[n], True,
                                        "type matches intended proposition")
        else:
            err = gg.errors[0][:160] if gg.errors else "guard failed to elaborate"
            matches[n] = SignatureMatch(n, expected[n], False, f"MISMATCH: {err}")
    all_match = all(m.matches for m in matches.values())
    return SignatureResult(
        okay=bool(all_match and base.axioms_clean), base=base, matches=matches,
        all_match=all_match,
        detail=("all signatures match" if all_match
                else "signature MISMATCH on: "
                     + ", ".join(n for n, m in matches.items() if not m.matches)),
    )
