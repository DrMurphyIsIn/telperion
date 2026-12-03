"""The sections of a composite replay (K-1, sheet v0.3 §1, Q-1, Q-9; KERNEL_BRIDGE_ARCH v0.3 L2).

A Section renders its check's callback text as a section (`render_*_section`, K1-3) and parses its result with the
SAME function its separate run uses, from a view of the replay that carries only its own slice:

| key | section | parser (unchanged) |
|---|---|---|
| AUDIT | AuditSection(spec) | checks.audit.replayed_audit_result |
| FP | FingerprintSection(targets, mode) | checks.fingerprint.fingerprints_from_replay (raises ValueError) |
| PROBE | ProbeSection(spec) | checks.negation_probe.classify_replay |
| S3 | S3Section(spec) | checks.vacuity_sections.columns_from_replay |

A probe or S3 section takes NO witness (Q-1 d): a witnessed probe stays a separate replay. `view_of` builds the
per-section view: the whole replay result when the replay itself did not run OK (so each section maps a refusal
exactly as its separate run does), an ERROR view when the composite is PROTOCOL, the section RAISED, or its slice
holds another section's protocol (Q-9), and otherwise the replay's facts with only the slice's lines and raw output."""
from __future__ import annotations

import secrets
from dataclasses import dataclass, replace

from ..checks import fingerprint, negation_probe, vacuity_sections
from ..checks.audit import AuditSpec, render_audit_section, replayed_audit_result
from ..checks.lean_replay import ReplayResult
from ..checks.negation_probe import ProbeSpec

KEYS = ("AUDIT", "FP", "PROBE", "S3")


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
        return _audit_line(line, tagged) or _fp_line(line, tagged)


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
