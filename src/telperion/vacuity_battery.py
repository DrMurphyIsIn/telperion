"""Vacuity battery, S2: the Python side of VACUITY_SPEC v0.4 (bb's S2 review B-1..B-4 applied).

One row per theorem, one result per column. This module computes the columns that need no Lean:
  V1 reflexive conclusion (the EXISTING text audit: nonvacuity._iter_theorem_statements/_is_reflexive; the report
     names it "V1[text]"; V1 on the elaborated type is S3 work),
  V2 certificate-insensitivity, DERIVED from the emitter registry (emitter_sensitivity.REGISTRY) and the
     per-instance Gate B result (assert_certificate_sensitive), never a parallel table,
  V5 empty domain and V8 stubbed definition (text checks, deliberately conservative: anything they cannot settle
     is UNCHECKED, never PASS; V5[text] PASSes only a statement with no bounded or finite binder at all, and V8[text]
     is VACUOUS or UNCHECKED only),
and the LABEL (rule R1). Columns F (refuted), V3 (contradictory hypotheses), V4 (witness), V6 and V7 (flags) come
from the Lean-side probes (S3, checks/negation_probe); here they are inputs, and NOT_RUN blocks the label.

Vocabulary follows the probe: VACUOUS, REFUTED, WITNESSED, PROBE_ONLY, inconclusive; one-sided results keep
one-sided names (R3). A waiver is an ALLOW line, and it never counts as a witness (R4). Every value computed here
carries its method in brackets ([text], [gateB]); the Lean side supplies [elab]. F's clean value is NOT_REFUTED.
"""
from __future__ import annotations

import re
from dataclasses import dataclass

from . import emitter_sensitivity as es
from .nonvacuity import _is_reflexive, _iter_theorem_statements

LIMITS_TEXT = (
    "Telperion excludes named classes of vacuity mechanically and says where the classes end. It cannot show that "
    "a statement means what the prose says (that is the reader's job, with the statement card). Inconclusive "
    "probes exclude nothing. For a CONDITIONAL theorem, non-vacuity is exactly as open as its hypothesis. The "
    "accurate sentence is: no vacuity of classes V1-V8 found; V9 as stated; F (REFUTED) none."
)

COLUMNS = ("F", "V1", "V2", "V3", "V4", "V5", "V6", "V7", "V8", "V9")


@dataclass(frozen=True)
class Row:
    theorem: str
    F: str = "NOT_RUN"
    V1: str = "NOT_RUN"
    V2: str = "OPEN"
    V3: str = "NOT_RUN"
    V4: str = "NOT_RUN"
    V5: str = "UNCHECKED[text]"
    V6: str = "-"
    V7: str = "-"
    V8: str = "UNCHECKED[text]"
    V9: str = "UNDECLARED"
    shape: str = "ordinary"     # decide_shape(): ordinary / refutation / refutation[elab only] / DISCREPANCY(...)
    V4p: str = "-"              # V4' (refutation only): each hypothesis alone has a witness; printed, never gating


# ---------------------------------------------------------------- columns computed here

def v1_text(text: str) -> dict[str, str]:
    """V1[text]: the existing per-theorem reflexivity audit (audit.py's pass)."""
    return {name: ("VACUOUS[text]" if _is_reflexive(stmt) else "PASS[text]")
            for name, stmt in _iter_theorem_statements(text)}


def decide_shape(elab_conclusion_false: bool, emitter: str | None) -> str:
    """Spec v0.8 §2d. `elab_conclusion_false` is decided on the elaborated type (S3) after introducing all binders and
    Prop antecedents, with only Not unfolded. With an emitter, it is cross-checked against es.REFUTATION_SHAPED, and a
    mismatch is a DISCREPANCY (it blocks). With no emitter the shape is the elaborated type's alone ([elab only]).
    KeyError for an emitter absent from the registry."""
    elab = "refutation" if elab_conclusion_false else "ordinary"
    if emitter is None:
        return "refutation[elab only]" if elab_conclusion_false else "ordinary"
    es.REGISTRY[emitter]
    reg = "refutation" if emitter in es.REFUTATION_SHAPED else "ordinary"
    return elab if elab == reg else f"DISCREPANCY(elab={elab}, registry={reg})"


def derive_v4(shape: str, probe_v4: str) -> str:
    """V4 is decided by the battery from the shape, never taken from the emitter: a refutation's premises are
    jointly unsatisfiable by its own claim, so N/A(refutation). On an ordinary shape the probe's value stands, and
    N/A(refutation) there is an ERROR."""
    if shape.startswith("refutation"):
        return "N/A(refutation)"
    if probe_v4 == "N/A(refutation)":
        return "ERROR(N/A(refutation) on an ordinary shape)"
    return probe_v4


def derive_v2(emitter: str | None, gate_b: bool | None) -> str:
    """V2 from the registry (spec 1, 2b). emitter None = a vendored theorem with no certificate.
    KeyError for an emitter absent from the registry (never guessed). For a CERTIFICATE_SENSITIVE stance, Gate B
    decides regardless of the control kind (bb B-3)."""
    if emitter is None:
        return "NOT_APPLICABLE(no certificate)"
    s = es.REGISTRY[emitter]
    kind = s.neg_control.kind if s.neg_control else None
    if kind == es.NEG_CONTROL_DECLARED_UNWIRED:
        return "OPEN[declared_unwired]"
    if s.stance == es.STRUCTURALLY_NONVACUOUS:
        return f"NOT_APPLICABLE({s.reason})"
    if gate_b is None:
        return "OPEN[gateB not run]"
    return "PASS[gateB]" if gate_b else "VACUOUS[gateB]"


_HEADER = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(?:theorem|lemma)\s+(\S+)(.*?):=",
                     re.M | re.S)
_EMPTY = re.compile(r"\bFin\s+0\b|\bFinset\.range\s+0\b|∈\s*\(?∅|\bEmpty\b")
# Any bounded or finite binder at all: membership, Fin, Finset, Fintype/Finite, Set, subtypes. Text cannot settle
# their emptiness (Fin (k - k), Finset.Icc 5 3, {n // n < 0}), so their presence gives UNCHECKED, never PASS (B-2).
_BOUNDED = re.compile(r"∈|∉|\bFin\b|\bFinset\b|\bFintype\b|\bFinite\b|\bSet\b|//")
_STUB = re.compile(r"^(?:noncomputable )?(?:def|abbrev)\s+(\S+)[^:=\n]*(?::\s*Prop\s*)?:=\s*(True|False)\b", re.M)


def _headers(text: str) -> dict[str, str]:
    return {m.group(1): m.group(2) for m in _HEADER.finditer(text)}


def v5_text(text: str) -> dict[str, str]:
    """V5[text]: VACUOUS on a literal empty domain (Fin 0, Finset.range 0, ∅, Empty) in the statement;
    UNCHECKED when any bounded or finite binder is present; PASS only when there is none at all."""
    out = {}
    for name, hdr in _headers(text).items():
        out[name] = ("VACUOUS[text]" if _EMPTY.search(hdr)
                     else ("UNCHECKED[text]" if _BOUNDED.search(hdr) else "PASS[text]"))
    return out


def v8_text(text: str) -> dict[str, str]:
    """V8[text]: VACUOUS if the statement names a def/abbrev of THIS text stubbed to True/False; UNCHECKED otherwise.
    Text cannot unfold definitions, so it never PASSes (bb B-2); PASS comes only from the Lean side ([elab])."""
    stubs = {m.group(1) for m in _STUB.finditer(text)}
    return {name: ("VACUOUS[text]" if any(re.search(r"\b" + re.escape(s) + r"\b", hdr) for s in stubs)
                   else "UNCHECKED[text]")
            for name, hdr in _headers(text).items()}


# ---------------------------------------------------------------- the label (rule R1)

def label(r: Row) -> str:
    """R1. REFUTED outranks all. The full label needs: F NOT_REFUTED; V1, V5, V8 PASS (any method); V3 ran and
    found nothing (PROBE_ONLY); V4 WITNESSED, or N/A when there are no Prop antecedents; V2 PASS or
    NOT_APPLICABLE(reason); V9 declared (UNDECLARED blocks, bb B-1). A CONDITIONAL V9 gives "verified; non-vacuity
    CONDITIONAL on: names". V2's NOT_APPLICABLE reason and raised flags V6/V7 are printed, never blocking."""
    if r.F == "REFUTED":
        return f"FALSE (refuted) | {r.V9}"
    if r.shape.startswith("refutation") or r.shape.startswith("DISCREPANCY"):
        return _label_refutation(r)
    open_cols = []
    if r.F != "NOT_REFUTED":
        open_cols.append(f"F={r.F}")
    for c in ("V1", "V5", "V8"):
        if not getattr(r, c).startswith("PASS"):
            open_cols.append(f"{c}={getattr(r, c)}")
    if r.V3 != "PROBE_ONLY":
        open_cols.append(f"V3={r.V3}")
    if not (r.V4 == "WITNESSED" or (r.V4.startswith("N/A") and r.V4 != "N/A(refutation)")):
        open_cols.append(f"V4={r.V4}")
    if not (r.V2.startswith("PASS") or r.V2.startswith("NOT_APPLICABLE")):
        open_cols.append(f"V2={r.V2}")
    if r.V9 == "UNDECLARED":
        open_cols.append("V9=UNDECLARED")
    flags = [f"{c}={getattr(r, c)}" for c in ("V6", "V7") if getattr(r, c) != "-"]
    extra = (f" | V2={r.V2}" if r.V2.startswith("NOT_APPLICABLE") else "") + \
        (f" | flags: {', '.join(flags)}" if flags else "")
    if open_cols:
        return f"kernel-checked; open: {', '.join(open_cols)} | {r.V9}{extra}"
    if r.V9.startswith("CONDITIONAL(") and r.V9.endswith(")"):
        return f"verified; non-vacuity CONDITIONAL on: {r.V9[len('CONDITIONAL('):-1]}{extra}"
    return f"verified, non-vacuous | {r.V9}{extra}"


def _label_refutation(r: Row) -> str:
    """Spec v0.8 §2d, the refutation label rule in full: "verified refutation | <V9>" only if F NOT_REFUTED; V1, V5,
    V8 PASS; V2 PASS[gateB], or NOT_APPLICABLE(no certificate) only when the shape is [elab only]; V3
    REFUTATION(kernel-checked); V4 N/A(refutation); V9 declared. V4' and the V6/V7 flags are printed, never gating.
    A DISCREPANCY shape always blocks."""
    open_cols = []
    if r.shape.startswith("DISCREPANCY"):
        open_cols.append(f"shape={r.shape}")
    if r.F != "NOT_REFUTED":
        open_cols.append(f"F={r.F}")
    for c in ("V1", "V5", "V8"):
        if not getattr(r, c).startswith("PASS"):
            open_cols.append(f"{c}={getattr(r, c)}")
    v2_ok = r.V2.startswith("PASS") or (r.shape == "refutation[elab only]"
                                        and r.V2 == "NOT_APPLICABLE(no certificate)")
    if not v2_ok:
        open_cols.append(f"V2={r.V2}")
    if r.V3 != "REFUTATION(kernel-checked)":
        open_cols.append(f"V3={r.V3}")
    if r.V4 != "N/A(refutation)":
        open_cols.append(f"V4={r.V4}")
    if r.V9 == "UNDECLARED":
        open_cols.append("V9=UNDECLARED")
    extra = (f" | shape={r.shape}" if r.shape != "refutation" else "") + \
        (f" | V4'={r.V4p}" if r.V4p != "-" else "")
    flags = [f"{c}={getattr(r, c)}" for c in ("V6", "V7") if getattr(r, c) != "-"]
    extra += f" | flags: {', '.join(flags)}" if flags else ""
    if open_cols:
        return f"kernel-checked; open: {', '.join(open_cols)} | {r.V9}{extra}"
    return f"verified refutation | {r.V9}{extra}"
