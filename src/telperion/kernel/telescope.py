"""The TELE composite section and `examined` (K-3 K3-0; K3_SHEET v0.3 addendum; bb RULING_K3_0 a-1..a-3, REVIEW of
the addendum d-1..d-4).

The S3 callback text stays pinned (K-1), so the counts `examined` needs come from a section of their own. TELE prints
ONE tagged line per theorem, on the probe's own head-unfolded type (`unfoldHeads env 1000 info.type`):

    TELE COUNTS <name> <p> <k> <n>
    TELE MISSING|NOTTHEOREM|UNFOLD_EXHAUSTED|TIMEOUT|FAILED <name>

- p = `TelperionProbe.premises`, the old split, called through the probe's helper block (the same Python object);
- k = the Prop-typed binders among those first p (any binder info);
- n = the Prop-typed binders of the full non-reducing telescope (`forallTelescope`).
`<name>` is the theorem, checked by trust.names; no module text is printed, so FAILED and TIMEOUT carry no message
(Q-2: the row is ERROR and the block saves the raw output, d-3).

examined_of ties p to the S3 section's PREMISES for the same theorem (a-2) and is ERROR, with no examined value,
unless p == PREMISES, 0 <= k <= n and k <= p. A disagreement is never repaired here (d-4). K3-2 adds the
full-premise FALSE (V3FULL) and TRIV (V6) lines to this same section (a-3). The text has never met Lean: first
contact is in the K-3 block."""
from __future__ import annotations

import re
from dataclasses import dataclass

from ..checks import negation_probe
from ..checks.lean_replay import ReplayResult, as_section
from ..checks.negation_probe import ProbeSpec
from ..trust.names import check_name
from .sections import Section, _audit_line, _fp_line

EXAMINED_NONCOMPOSITE = "examined: not available (non-composite run)"
NO_HYPOTHESES = "N/A(no hypotheses)"
REFUSALS = ("MISSING", "NOTTHEOREM", "UNFOLD_EXHAUSTED", "TIMEOUT", "FAILED")

_CALLBACK = """open Lean Meta Elab Term in
def TelperionReplay.callback : TermElabM Unit := do
  let some info := (← getEnv).find? TelperionProbe.target
    | TelperionReplay.line s!"TELE MISSING {TelperionProbe.targetStr}"
  unless info matches .thmInfo _ do
    TelperionReplay.line s!"TELE NOTTHEOREM {TelperionProbe.targetStr}"
    return
  let some ty := TelperionProbe.unfoldHeads (← getEnv) 1000 info.type
    | TelperionReplay.line s!"TELE UNFOLD_EXHAUSTED {TelperionProbe.targetStr}"
  let p := TelperionProbe.premises ty
  let countProp (xs : Array Expr) : MetaM Nat :=
    xs.foldlM (fun a x => do return if (← isProp (← inferType x)) then a + 1 else a) 0
  tryCatchRuntimeEx
    (do
      let k ← forallBoundedTelescope ty (some p) fun xs _ => countProp xs
      let n ← forallTelescope ty fun xs _ => countProp xs
      TelperionReplay.line s!"TELE COUNTS {TelperionProbe.targetStr} {p} {k} {n}")
    fun ex => do
      if ex.isMaxHeartbeat then
        TelperionReplay.line s!"TELE TIMEOUT {TelperionProbe.targetStr}"
      else
        TelperionReplay.line s!"TELE FAILED {TelperionProbe.targetStr}"
"""
_NAT = r"(0|[1-9][0-9]*)"
_LINE_RE = re.compile(rf"TELE (?:COUNTS (\S+) {_NAT} {_NAT} {_NAT}|({'|'.join(REFUSALS)}) (\S+))")


def render_tele_callback(theorem: str) -> str:
    """The TELE callback for `theorem`: the probe's helper block (same budget), the target as data, the callback."""
    check_name(theorem)
    helpers = negation_probe._HELPERS_TEMPLATE.replace("__HEARTBEATS__", str(negation_probe.HEARTBEATS))
    return (f"{helpers}\n"
            f"def TelperionProbe.target : Lean.Name := {negation_probe._lean_name_expr(theorem)}\n"
            f"def TelperionProbe.targetStr : String := {negation_probe._lean_string(theorem)}\n\n"
            + _CALLBACK)


def render_tele_section(theorem: str, ns: str) -> str:
    """The TELE callback as a composite section (`lean_replay.as_section`)."""
    return as_section(render_tele_callback(theorem), ns)


@dataclass(frozen=True)
class TeleResult:
    status: str                    # COUNTS | MISSING | NOTTHEOREM | UNFOLD_EXHAUSTED | TIMEOUT | FAILED | ERROR
    p: int | None = None
    k: int | None = None
    n: int | None = None
    detail: str = ""


def parse_tele(view: ReplayResult, subject: str) -> TeleResult:
    """The TELE result, read ONLY from the TELE slice: exactly one tagged line, well formed, naming `subject`."""
    if view.status != "OK":
        return TeleResult("ERROR", detail=f"replay {view.status}: {view.detail}")
    if len(view.lines) != 1:
        return TeleResult("ERROR", detail=f"the TELE slice holds {len(view.lines)} tagged lines, not exactly one")
    m = _LINE_RE.fullmatch(view.lines[0])
    if not m:
        return TeleResult("ERROR", detail=f"malformed TELE line {view.lines[0][:120]!r}")
    name = m.group(1) if m.group(1) is not None else m.group(6)
    if name != subject:
        return TeleResult("ERROR", detail=f"the TELE line names {name[:120]!r}, not {subject!r}")
    if m.group(1) is not None:
        return TeleResult("COUNTS", int(m.group(2)), int(m.group(3)), int(m.group(4)))
    return TeleResult(m.group(5))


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
    p, k, n = tele.p, tele.k, tele.n
    if not (_nat(p) and _nat(k) and _nat(n)):
        return _error(f"counts are not naturals: p={p!r} k={k!r} n={n!r}")
    if p != prem:
        return _error(f"p={p} differs from S3 PREMISES {prem}")
    if k > n:
        return _error(f"k={k} exceeds n={n}")
    if k > p:
        return _error(f"k={k} exceeds p={p}")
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


def tele_examined(sections, results) -> dict[str, str]:
    """{theorem: examined} for each TELE section of one composite, tied to the S3 result of the same subject."""
    s3 = {s.subject: r for s, r in zip(sections, results) if s.key == "S3"}
    out = {}
    for s, r in zip(sections, results):
        if s.key == "TELE":
            tele = r if isinstance(r, TeleResult) else TeleResult("ERROR", detail=str(r))
            out[s.subject] = examined_of(tele, s3.get(s.subject))
    return out
