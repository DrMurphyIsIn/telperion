"""The sections of a composite replay (K-1, sheet v0.3 §1, Q-1, Q-9; KERNEL_BRIDGE_ARCH v0.3 L2).

A Section renders its check's callback text as a section (`render_*_section`, K1-3) and parses its result with the
SAME function its separate run uses, from a view of the replay that carries only its own slice:

| key | section | parser (unchanged) |
|---|---|---|
| AUDIT | AuditSection(spec) | checks.audit.replayed_audit_result |
| FP | FingerprintSection(targets, mode) | checks.fingerprint.fingerprints_from_replay (raises ValueError) |
| PROBE | ProbeSection(spec) | checks.negation_probe.classify_replay |
| S3 | S3Section(spec) | checks.vacuity_sections.columns_from_replay |
| TIE | TieSection(rand) | parse_tie (K-2 K2-6, below) |
| TELE | telescope.TeleSection(spec) | telescope.parse_tele (K-3 K3-0; tied to the S3 of the same subject) |

A probe or S3 section takes NO witness (Q-1 d): a witnessed probe stays a separate replay. The one exception is
K-4 K4-1's WitnessedS3Section, R2's own witness only, which belongs to a round's witnessed replay (W-2) and which a
composite refuses (below). `view_of` builds the
per-section view: the whole replay result when the replay itself did not run OK (so each section maps a refusal
exactly as its separate run does), an ERROR view when the composite is PROTOCOL, the section RAISED, or its slice
holds another section's protocol (Q-9), and otherwise the replay's facts with only the slice's lines and raw output."""
from __future__ import annotations

import json
import re
import secrets
from dataclasses import dataclass, replace

from ..checks import fingerprint, negation_probe, vacuity_sections
from ..checks.audit import AuditSpec, render_audit_section, replayed_audit_result
from ..checks.lean_replay import ReplayResult, as_section
from ..checks.negation_probe import ProbeSpec
from ..trust.names import check_name
from .render_ref import r2_witness

KEYS = ("AUDIT", "TIE", "FP", "PROBE", "S3", "TELE")


@dataclass(frozen=True)
class Slice:
    """What the demux gives one section: its tagged lines (tag stripped) and its raw (untagged) output, both strictly
    between its BEGIN and END; the RAISED message if it raised; and why it holds another section's protocol, if so."""
    key: str
    index: int
    lines: tuple[str, ...]
    raw: str
    raised: str | None = None
    foreign: str | None = None


def _nonce(nonce: str | None) -> str:
    return nonce if nonce is not None else secrets.token_hex(16)


class Section:
    key: str = ""
    takes_closure: bool = False
    subject: str = ""

    def render(self, ns: str) -> str:
        raise NotImplementedError

    def parse(self, view: ReplayResult):
        raise NotImplementedError

    def foreign(self, line: str, tagged: bool) -> bool:
        """Whether a line inside this section's slice belongs to ANOTHER section's protocol (Q-9)."""
        raise NotImplementedError


def _audit_line(line: str, tagged: bool) -> bool:
    return tagged and line.startswith("@@")


def _fp_line(line: str, tagged: bool) -> bool:
    return not tagged and line.startswith("FP-")


def _tie_line(line: str, tagged: bool) -> bool:
    return tagged and line.startswith("TIE ")


def _tele_line(line: str, tagged: bool) -> bool:
    return tagged and line.startswith("TELE ")


class AuditSection(Section):
    key, takes_closure = "AUDIT", True

    def __init__(self, spec: AuditSpec, *, nonce: str | None = None):
        self.spec, self.nonce = spec, _nonce(nonce)
        self.subject = ",".join(spec.targets)

    def render(self, ns: str) -> str:
        return render_audit_section(self.spec, self.nonce, ns)

    def parse(self, view: ReplayResult):
        return replayed_audit_result(view, self.nonce)

    def foreign(self, line: str, tagged: bool) -> bool:
        return _fp_line(line, tagged) or (tagged and not line.startswith("@@"))


class FingerprintSection(Section):
    key = "FP"

    def __init__(self, targets: list[str], mode: str = "type", *, nonce: str | None = None):
        self.targets, self.mode, self.nonce = list(targets), mode, _nonce(nonce)
        self.subject = ",".join(self.targets)

    def render(self, ns: str) -> str:
        return fingerprint.render_fingerprint_section(self.targets, self.nonce, ns, mode=self.mode)

    def parse(self, view: ReplayResult):
        return fingerprint.fingerprints_from_replay(view, self.nonce, self.targets, self.mode)

    def foreign(self, line: str, tagged: bool) -> bool:
        return tagged                                   # the fingerprint prints untagged FP- lines only


class _ProbeLike(Section):
    def __init__(self, spec: ProbeSpec):
        if spec.witness is not None:
            raise ValueError(f"a composite {self.key} section takes no witness (sheet v0.3 Q-1 d); run "
                             f"{spec.theorem} with its witness as a separate replay")
        self.spec = spec
        self.subject = spec.theorem

    def foreign(self, line: str, tagged: bool) -> bool:
        return (_audit_line(line, tagged) or _fp_line(line, tagged) or _tie_line(line, tagged)   # K-2 U-5: TIE too
                or _tele_line(line, tagged))                                                    # K-3 K3-0: TELE too


class ProbeSection(_ProbeLike):
    key = "PROBE"

    def render(self, ns: str) -> str:
        return negation_probe.render_probe_section(self.spec.theorem, ns)

    def parse(self, view: ReplayResult):
        return negation_probe.classify_replay(view, self.spec)


class S3Section(_ProbeLike):
    key = "S3"

    def render(self, ns: str) -> str:
        return vacuity_sections.render_s3_section(self.spec.theorem, ns)

    def parse(self, view: ReplayResult):
        return vacuity_sections.columns_from_replay(view, self.spec)


# ---------------------------------------------------------------- K-4 K4-1: the witnessed S3 section (W-2)
_TIED_RUN = """
namespace TelperionK.__NS__
/-- K4-1 (sheet v0.4 2.3a, the pass guard): the section's first line names its own nonce, so a slice is tied to its
goal by content, not only by its position in the plan. -/
def runTied : Lean.Elab.Term.TermElabM Unit := do
  TelperionReplay.line "S3W __NONCE__"
  run
end TelperionK.__NS__
"""


class WitnessedS3Section(Section):
    """K-4 K4-1 (K4_1_NOTE v0.1 2.1; bb dbb43ae4): one goal's WITNESSED S3 callback as a section of a round's witnessed
    replay (W-2). The text is the alone witnessed run's (`vacuity_sections.render_callback(theorem, witness)`), wrapped
    by as_section, plus `runTied`, which prints `S3W <nonce>` first (the content tie). It takes R2's own witness only:
    ValueError unless `n` is an int of at least 1 and `spec.witness` is exactly `r2_witness(n)`. The parser checks the
    tie line (exactly one, first, this section's nonce; ValueError otherwise) and then reads the rest with the alone
    run's own parser, columns_from_replay."""
    key = "S3"
    run_name = "runTied"

    def __init__(self, spec: ProbeSpec, n: int, *, nonce: str | None = None):
        self.spec, self.n = spec, n
        self._require()
        self.nonce = _nonce(nonce)
        if not re.fullmatch(r"[0-9a-f]+", self.nonce):
            raise ValueError(f"a witnessed section's nonce must be lowercase hex, not {self.nonce!r}")
        self.subject = spec.theorem

    def _require(self) -> None:
        n, w = self.n, self.spec.witness
        if isinstance(n, bool) or not isinstance(n, int) or n < 1:
            raise ValueError(f"a witnessed section needs a symbol count of at least 1, not {n!r}")
        if r2_witness(n) is None or w != r2_witness(n):
            raise ValueError(f"a witnessed section takes R2's own witness for {n} symbol(s) only, not {w!r}")

    def render(self, ns: str) -> str:
        self._require()
        return (as_section(vacuity_sections.render_callback(self.spec.theorem, self.spec.witness), ns)
                + _TIED_RUN.replace("__NS__", ns).replace("__NONCE__", self.nonce))

    def parse(self, view: ReplayResult):
        if view.status == "OK":
            tie = f"S3W {self.nonce}"
            marks = [ln for ln in view.lines if ln.startswith("S3W ")]
            if not view.lines or view.lines[0] != tie or len(marks) != 1:
                raise ValueError(f"the witnessed slice is not this goal's: want first line {tie!r}, "
                                 f"got {(view.lines[0] if view.lines else None)!r} ({len(marks)} S3W line(s))")
            view = replace(view, lines=list(view.lines[1:]))
        return vacuity_sections.columns_from_replay(view, self.spec)

    def foreign(self, line: str, tagged: bool) -> bool:
        return (_audit_line(line, tagged) or _fp_line(line, tagged) or _tie_line(line, tagged)
                or _tele_line(line, tagged))


# ---------------------------------------------------------------- K-2 K2-6: the TIE section (sheet v0.3 §7, n-8, U-5)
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


class TieSection(Section):
    key, takes_closure = "TIE", True

    def __init__(self, rand: str):
        self.src = render_tie_callback(rand)
        self.rand = rand
        self.subject = f"TpK_{rand}"

    def render(self, ns: str) -> str:
        return as_section(self.src, ns)

    def parse(self, view: ReplayResult) -> TieResult:
        return parse_tie(view)

    def foreign(self, line: str, tagged: bool) -> bool:
        """U-5: any tagged `@@` line, any untagged `FP-` line, and any tagged line not beginning `TIE `."""
        return _audit_line(line, tagged) or _fp_line(line, tagged) or (tagged and not line.startswith("TIE "))


def view_of(r: ReplayResult, sl: Slice | None, protocol: str | None) -> ReplayResult:
    """The replay as one section sees it (module docstring)."""
    if r.status != "OK":
        return r
    if protocol is not None:
        return replace(r, status="ERROR", detail=f"composite PROTOCOL: {protocol}", lines=[], output="")
    if sl.raised is not None:
        return replace(r, status="ERROR", detail=f"section RAISED: {sl.raised}", lines=[], output="")
    if sl.foreign is not None:
        return replace(r, status="ERROR", detail=f"foreign protocol line in the section: {sl.foreign}", lines=[],
                       output="")
    return replace(r, lines=list(sl.lines), output=sl.raw)
