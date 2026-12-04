"""The TELE composite section: `examined` and the full-premise columns (K-3 K3-0 and K3-2; K3_SHEET v0.3 addendum and
v0.4; bb RULING_K3_0 a-1..a-3, the addendum review d-1..d-4, RULING_K3_2_B1 e-1..e-4, Q-B, Q-C; B1 (i) and (ii)
confirmed by the user).

The S3 callback text stays pinned (K-1), so the counts and the full-premise probes come from a section of their own.
TELE prints, per theorem, on the probe's own head-unfolded type (`unfoldHeads env 1000 info.type`), exactly three
tagged lines in this order:

    TELE COUNTS <name> <p> <k> <n> <m>
    TELE FALSE <name> PROVED CLEAN|PROVED UNCLEAN|INCOMPLETE|FAILED|TIMEOUT|RUNTIME
    TELE TRIV <name> FLAG <j>|NONE|NA nohyp|NA depends|FAILED|TIMEOUT|RUNTIME

or exactly one line alone (e-2): `TELE MISSING|NOTTHEOREM|UNFOLD_EXHAUSTED <name>`, or `TELE COUNTS <name>
FAILED|TIMEOUT|RUNTIME` (m is then unknown, so FALSE and TRIV do not run).

- p = `TelperionProbe.premises`, the old split, called through the probe's helper block (the same Python object);
- k = the Prop-typed binders among those first p (any binder info);
- n = the Prop-typed binders, and m = ALL binders, of the full non-reducing telescope (`forallTelescope`).
- FALSE: the probe's FALSE_TACTIC on `False` with every one of the m binders in context (B1 (i)), kernel-checked and
  its axioms judged CLEAN or UNCLEAN in Lean by S3's `clean`; TRIV: S3's battery on `trivGoal ty m`. S3's helper block
  is included as the same Python object and called (Q-C). Each kind has its own fresh heartbeat budget.
`<name>` is the theorem, checked by trust.names. No module text is printed: no exception message, no axiom name.

examined_of ties p to the S3 section's PREMISES for the same theorem (a-2) and is ERROR, with no examined value,
unless p == PREMISES, 0 <= k <= n, k <= p, p <= m, n <= m and n - k <= m - p. full_columns gives V3FULL (a literal
False conclusion, S3 HEAD False, takes the refutation route: N/A(refutation), with the probe as V3FULL[probe], B1
(ii)), examined[full] and V6FULL (a FLAG is printed on any shape, e-1). same_telescope is sheet v0.4 section 4: when
p = m, TELE and S3 read one telescope, so their FALSE and TRIV values must agree. A disagreement is never repaired
here (d-4). The text has never met Lean: first contact is in the K-3 block."""
from __future__ import annotations

import re
from dataclasses import dataclass

from ..checks import negation_probe, vacuity_sections
from ..checks.lean_replay import ReplayResult, as_section
from ..checks.negation_probe import ProbeSpec
from ..checks.vacuity_sections import TRIV_BATTERY, V6_NA
from ..trust.names import check_name
from .sections import Section, _audit_line, _fp_line

EXAMINED_NONCOMPOSITE = "examined: not available (non-composite run)"
FULL_NONCOMPOSITE = "not available (non-composite run)"
NO_HYPOTHESES = "N/A(no hypotheses)"
REFUTATION = "N/A(refutation)"
REFUSALS = ("MISSING", "NOTTHEOREM", "UNFOLD_EXHAUSTED")
FAILS = ("FAILED", "TIMEOUT", "RUNTIME")
FALSE_STATUSES = ("PROVED CLEAN", "PROVED UNCLEAN", "INCOMPLETE", *FAILS)

_KIND = """namespace TelperionTele
open Lean Meta Elab Term

/-- One TELE kind in a fresh budget of __HEARTBEATS__ heartbeats. An exception prints `TELE <kind> <name> TIMEOUT`
(maxHeartbeats), `RUNTIME` (any other runtime exception) or `FAILED`, never its message. -/
def kind {α : Type} (k tgt : String) (x : TermElabM α) : TermElabM (Option α) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := __HEARTBEATS__ * 1000 }) do
    withCurrHeartbeats do
      tryCatchRuntimeEx (some <$> x) fun ex => do
        let st := if ex.isMaxHeartbeat then "TIMEOUT" else if ex.isRuntime then "RUNTIME" else "FAILED"
        TelperionReplay.line s!"TELE {k} {tgt} {st}"
        return none

end TelperionTele

"""

_CALLBACK = f"""open Lean Meta Elab Term in
def TelperionReplay.callback : TermElabM Unit := do
  let tgt := TelperionProbe.targetStr
  let some info := (← getEnv).find? TelperionProbe.target
    | TelperionReplay.line s!"TELE MISSING {{tgt}}"
  unless info matches .thmInfo _ do
    TelperionReplay.line s!"TELE NOTTHEOREM {{tgt}}"
    return
  let some ty := TelperionProbe.unfoldHeads (← getEnv) 1000 info.type
    | TelperionReplay.line s!"TELE UNFOLD_EXHAUSTED {{tgt}}"
  let p := TelperionProbe.premises ty
  let countProp (xs : Array Expr) : MetaM Nat :=
    xs.foldlM (fun a x => do return if (← isProp (← inferType x)) then a + 1 else a) 0
  let counts? ← TelperionTele.kind "COUNTS" tgt do
    let k ← forallBoundedTelescope ty (some p) fun xs _ => countProp xs
    let (n, m) ← forallTelescope ty fun xs _ => do return ((← countProp xs), xs.size)
    TelperionReplay.line s!"TELE COUNTS {{tgt}} {{p}} {{k}} {{n}} {{m}}"
    return m
  let some m := counts? | return
  let _ ← TelperionTele.kind "FALSE" tgt do
    forallTelescope ty fun xs _ => do
      let g ← mkFreshExprMVar (Lean.mkConst ``False) .syntheticOpaque
      let msgs := (← getThe Core.State).messages
      let mut st := "FAILED"
      try
        let tac ← `(tactic| {negation_probe.FALSE_TACTIC})
        let rest ← Tactic.run g.mvarId! (Tactic.evalTactic tac)
        synthesizeSyntheticMVarsNoPostponing
        let pf ← instantiateMVars g
        if !rest.isEmpty || pf.hasMVar || pf.hasSorry then
          st := "INCOMPLETE"
        else
          let axs ← TelperionS3.check `_telperion_tele_false info.levelParams
            (← mkForallFVars xs (Lean.mkConst ``False)) (← mkLambdaFVars xs pf)
          st := if TelperionS3.clean axs then "PROVED CLEAN" else "PROVED UNCLEAN"
      catch ex =>
        if ex.isRuntime then throw ex
      modifyThe Core.State fun s => {{ s with messages := msgs }}
      TelperionReplay.line s!"TELE FALSE {{tgt}} {{st}}"
  let _ ← TelperionTele.kind "TRIV" tgt do
    match ← TelperionS3.trivGoal ty m with
    | .error why => TelperionReplay.line s!"TELE TRIV {{tgt}} NA {{why}}"
    | .ok (goal, k) =>
      let mut hit : Option Nat := none
      let mut i := 0
      for tac in (← TelperionS3.trivBattery) do
        if hit.isNone then
          if (← TelperionS3.trivOne info.levelParams goal k i tac).isSome then
            hit := some i
        i := i + 1
      match hit with
      | some j => TelperionReplay.line s!"TELE TRIV {{tgt}} FLAG {{j}}"
      | none => TelperionReplay.line s!"TELE TRIV {{tgt}} NONE"
"""
_NAT = r"(0|[1-9][0-9]*)"
_COUNTS_RE = re.compile(rf"TELE COUNTS (\S+) {_NAT} {_NAT} {_NAT} {_NAT}")
_ALONE_RE = re.compile(rf"TELE (?:({'|'.join(REFUSALS)}) (\S+)|COUNTS (\S+) ({'|'.join(FAILS)}))")
_FALSE_RE = re.compile(rf"TELE FALSE (\S+) ({'|'.join(FALSE_STATUSES)})")
_TRIV_RE = re.compile(rf"TELE TRIV (\S+) (FLAG {_NAT}|NONE|NA nohyp|NA depends|{'|'.join(FAILS)})")


def render_tele_callback(theorem: str) -> str:
    """The TELE callback for `theorem`: the probe's helper block (same budget), S3's helper block, TELE's budget
    helper, the target as data, the callback."""
    check_name(theorem)
    beats = str(negation_probe.HEARTBEATS)
    helpers = negation_probe._HELPERS_TEMPLATE.replace("__HEARTBEATS__", beats)
    return (f"{helpers}\n"
            + vacuity_sections._HELPERS
            + _KIND.replace("__HEARTBEATS__", beats)
            + f"def TelperionProbe.target : Lean.Name := {negation_probe._lean_name_expr(theorem)}\n"
            + f"def TelperionProbe.targetStr : String := {negation_probe._lean_string(theorem)}\n\n"
            + _CALLBACK)


def render_tele_section(theorem: str, ns: str) -> str:
    """The TELE callback as a composite section (`lean_replay.as_section`)."""
    return as_section(render_tele_callback(theorem), ns)


@dataclass(frozen=True)
class TeleResult:
    status: str                    # COUNTS | MISSING | NOTTHEOREM | UNFOLD_EXHAUSTED | COUNTS FAILED|TIMEOUT|RUNTIME
    p: int | None = None           # | ERROR
    k: int | None = None
    n: int | None = None
    m: int | None = None
    false: str | None = None       # FALSE's status (COUNTS only)
    triv: str | None = None        # TRIV's status (COUNTS only)
    detail: str = ""


def _err(detail: str) -> TeleResult:
    return TeleResult("ERROR", detail=detail)


def parse_tele(view: ReplayResult, subject: str) -> TeleResult:
    """The TELE result, read ONLY from the TELE slice (e-2): exactly one line that stands alone, or exactly COUNTS,
    FALSE, TRIV in that order, every line well formed and naming `subject`. Anything else is ERROR."""
    if view.status != "OK":
        return _err(f"replay {view.status}: {view.detail}")
    lines = view.lines
    if len(lines) == 1:
        m = _ALONE_RE.fullmatch(lines[0])
        if not m:
            if _COUNTS_RE.fullmatch(lines[0]):
                return _err("COUNTS without FALSE and TRIV")
            if _FALSE_RE.fullmatch(lines[0]) or _TRIV_RE.fullmatch(lines[0]):
                return _err(f"a {lines[0].split()[1]} line cannot stand alone")
            return _err(f"malformed TELE line {lines[0][:120]!r}")
        name = m.group(2) if m.group(1) else m.group(3)
        if name != subject:
            return _err(f"the TELE line names {name[:120]!r}, not {subject!r}")
        return TeleResult(m.group(1) or f"COUNTS {m.group(4)}")
    if len(lines) != 3:
        return _err(f"the TELE slice holds {len(lines)} tagged lines, not one or three")
    kinds = (_COUNTS_RE, _FALSE_RE, _TRIV_RE, _ALONE_RE)
    for ln in lines:
        if not any(r.fullmatch(ln) for r in kinds):
            return _err(f"malformed TELE line {ln[:120]!r}")
    c, f, t = _COUNTS_RE.fullmatch(lines[0]), _FALSE_RE.fullmatch(lines[1]), _TRIV_RE.fullmatch(lines[2])
    if not (c and f and t):
        return _err("the three TELE lines are out of order (want COUNTS, FALSE, TRIV)")
    names = {c.group(1), f.group(1), t.group(1)}
    if names != {subject}:
        return _err(f"the TELE lines name {sorted(names)!r}, not {subject!r}")
    if t.group(3) is not None and int(t.group(3)) >= len(TRIV_BATTERY):
        return _err(f"TRIV FLAG battery index {t.group(3)} out of range")
    return TeleResult("COUNTS", *(int(c.group(i)) for i in range(2, 6)), f.group(2), t.group(2))


def _nat(x) -> bool:
    return type(x) is int and x >= 0


def examined_of(tele: TeleResult | None, s3) -> str:
    """`examined` for one theorem from its TELE result and its S3 columns (a-2). None for `tele` is a non-composite
    run. Any failed condition is ERROR(<the first one>), never a value."""
    if tele is None:
        return EXAMINED_NONCOMPOSITE
    if tele.status != "COUNTS":
        return _error(f"TELE {tele.status}" + (f": {tele.detail}" if tele.detail else ""))
    if s3 is None:
        return _error("no S3 section for the same theorem")
    prem = getattr(s3, "PREMISES", None)
    if not _nat(prem):
        return _error("S3 printed no PREMISES count")
    p, k, n, m = tele.p, tele.k, tele.n, tele.m
    if not (_nat(p) and _nat(k) and _nat(n) and _nat(m)):
        return _error(f"counts are not naturals: p={p!r} k={k!r} n={n!r} m={m!r}")
    if p != prem:
        return _error(f"p={p} differs from S3 PREMISES {prem}")
    if k > n:
        return _error(f"k={k} exceeds n={n}")
    if k > p:
        return _error(f"k={k} exceeds p={p}")
    if p > m:
        return _error(f"p={p} exceeds m={m}")
    if n > m:
        return _error(f"n={n} exceeds m={m}")
    if n - k > m - p:
        return _error(f"n-k={n - k} exceeds m-p={m - p}")
    if n == 0:
        return NO_HYPOTHESES
    if k == n:
        return f"{n}/{n}"
    if k == 0:
        return f"UNEXAMINED(0 of {n})"
    return f"PARTIAL({k} of {n})"


def _error(why: str) -> str:
    """ERROR(<why>), with no parentheses inside, so it never reads like an examined form."""
    return "ERROR(" + why.replace("(", "[").replace(")", "]")[:300] + ")"


@dataclass(frozen=True)
class FullColumns:
    V3FULL: str
    V3FULL_probe: str              # V3FULL[probe]: the refutation route only (B1 (ii)), else "-"
    examined_full: str             # examined[full]: n/n or N/A(no hypotheses), by construction
    V6FULL: str


def _false_value(st: str) -> str:
    """S3's `_v3` mapping, by status (no message, no axiom name)."""
    if st == "PROVED CLEAN":
        return "VACUOUS"
    if st == "PROVED UNCLEAN":
        return "inconclusive(False proved with unclean axioms)"
    if st in ("TIMEOUT", "RUNTIME"):
        return "inconclusive"
    return "PROBE_ONLY"                                     # FAILED, INCOMPLETE


def _triv_value(st: str) -> str:
    """S3's `_v6` mapping, by status. A FLAG is a printed flag on every shape (e-1)."""
    if st.startswith("FLAG "):
        return f"FLAG(conclusion provable without hypotheses: {TRIV_BATTERY[int(st[5:])]})"
    if st == "NONE":
        return "-"
    if st.startswith("NA "):
        return V6_NA[st[3:]]
    if st in ("TIMEOUT", "RUNTIME"):
        return f"N/A(battery inconclusive: {st})"
    return f"N/A(battery did not run: {st})"


def _head_read(s3) -> bool:
    """h-4: S3 printed a HEAD (an all-ERROR S3 row has HEAD ERROR; a failed HEAD line reads UNREAD(...))."""
    head = getattr(s3, "HEAD", None)
    return bool(head) and head != "ERROR" and not head.startswith("UNREAD(")


def _refutation(s3) -> bool:
    """B1 (ii): a literal False conclusion, read from S3's HEAD on the same full non-reducing telescope. g-2: this is
    vacuity_battery._elab_shape's False-form rule (HEAD `False`), which the kernel layer may not import
    (tests/test_layers.py); a test shows the two route alike on every registered row."""
    return s3.HEAD == "False"


def full_columns(tele: TeleResult | None, s3) -> FullColumns:
    """V3FULL, V3FULL[probe], examined[full] and V6FULL for one theorem. Every column is examined_of's ERROR when the
    tie fails (a-2) or S3's HEAD was not read (h-4), and FULL_NONCOMPOSITE on a non-composite run."""
    if tele is None:
        return FullColumns(*(FULL_NONCOMPOSITE,) * 4)
    ex = examined_of(tele, s3)
    if ex.startswith("ERROR("):
        return FullColumns(*(ex,) * 4)
    if not _head_read(s3):
        return FullColumns(*(_error("S3 HEAD not read"),) * 4)
    probe = _false_value(tele.false)
    v3full, v3probe = (REFUTATION, probe) if _refutation(s3) else (probe, "-")
    full = NO_HYPOTHESES if tele.n == 0 else f"{tele.n}/{tele.n}"
    return FullColumns(v3full, v3probe, full, _triv_value(tele.triv))


_BUDGET = "budget"


def _v3_class(v: str) -> str:
    """A V3 value's status class (bb g-1): S3's carries axiom names that TELE's never does, so values compare by
    class."""
    if v in ("VACUOUS", "PROBE_ONLY"):
        return v
    if v == "inconclusive":
        return _BUDGET
    if v.startswith("inconclusive(False proved with unclean axioms"):
        return "unclean"
    return f"other {v}"


def _v6_class(v: str) -> str:
    """A V6 value's status class (bb g-1): a FLAG with its tactic, "-", each N/A reason, budget (TIMEOUT, RUNTIME), did
    not run. S3's budget and did-not-run values carry a message, and an S3 FLAG with unclean axioms reads N/A(battery
    inconclusive: <axiom problem>), its own class, which TELE never prints."""
    if v.startswith("FLAG(") or v == "-" or v in V6_NA.values():
        return v
    if v.startswith(("N/A(battery inconclusive: TIMEOUT", "N/A(battery inconclusive: RUNTIME")):
        return _BUDGET
    if v.startswith("N/A(battery did not run"):
        return "did not run"
    if v.startswith("N/A(battery inconclusive"):
        return "unclean flag"
    return f"other {v}"


def same_telescope(tele: TeleResult | None, s3) -> str | None:
    """Sheet v0.4 section 4: when p = m, S3's split and TELE's telescope are one, so V3FULL (V3FULL[probe] on a
    refutation) must equal S3's V3 and V6FULL S3's V6, compared by status class (bb g-1). None when they agree or
    p != m; else the DISCREPANCY text, which names a side in the budget class (TIMEOUT, RUNTIME) as a budget difference
    (e-3). Never a choice between the two sides."""
    if tele is None or tele.status != "COUNTS" or tele.p != tele.m:
        return None
    c = full_columns(tele, s3)
    if c.V3FULL.startswith("ERROR("):
        return None
    ref = _refutation(s3)
    pairs = [("V3FULL[probe]" if ref else "V3FULL", c.V3FULL_probe if ref else c.V3FULL, "S3 V3", s3.V3, _v3_class),
             ("V6FULL", c.V6FULL, "S3 V6", s3.V6, _v6_class)]
    for name, mine, theirs_name, theirs, cls in pairs:
        if cls(mine) != cls(theirs):
            budget = _BUDGET in (cls(mine), cls(theirs))
            why = "; a TIMEOUT or RUNTIME side: a budget difference, not a logic one" if budget else ""
            return f"DISCREPANCY(p = m: {name} {mine}, {theirs_name} {theirs}{why})"
    return None


class TeleSection(Section):
    key = "TELE"

    def __init__(self, spec: ProbeSpec):
        if spec.witness is not None:
            raise ValueError(f"a composite TELE section takes no witness; {spec.theorem} has one")
        check_name(spec.theorem)
        self.spec = spec
        self.subject = spec.theorem

    def render(self, ns: str) -> str:
        return render_tele_section(self.spec.theorem, ns)

    def parse(self, view: ReplayResult) -> TeleResult:
        return parse_tele(view, self.subject)

    def foreign(self, line: str, tagged: bool) -> bool:
        """U-5: any tagged `@@` line, any untagged `FP-` line, and any tagged line not beginning `TELE `."""
        return _audit_line(line, tagged) or _fp_line(line, tagged) or (tagged and not line.startswith("TELE "))


def _pairs(sections, results):
    s3 = {s.subject: r for s, r in zip(sections, results) if s.key == "S3"}
    for s, r in zip(sections, results):
        if s.key == "TELE":
            tele = r if isinstance(r, TeleResult) else _err(str(r))
            yield s.subject, tele, s3.get(s.subject)


def tele_examined(sections, results) -> dict[str, str]:
    """{theorem: examined} for each TELE section of one composite, tied to the S3 result of the same subject."""
    return {name: examined_of(tele, s3) for name, tele, s3 in _pairs(sections, results)}


def tele_full_columns(sections, results) -> dict[str, FullColumns]:
    """{theorem: FullColumns} for each TELE section of one composite, tied to the S3 result of the same subject."""
    return {name: full_columns(tele, s3) for name, tele, s3 in _pairs(sections, results)}
