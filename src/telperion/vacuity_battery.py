"""Vacuity battery, S2: the Python side of VACUITY_SPEC v0.3.

One row per theorem, one result per column. This module computes the columns that need no Lean:
  V1 reflexive conclusion (the EXISTING text audit: nonvacuity._iter_theorem_statements/_is_reflexive; the report
     names it "V1[text]"; V1 on the elaborated type is S3 work),
  V2 certificate-insensitivity, DERIVED from the emitter registry (emitter_sensitivity.REGISTRY) and the
     per-instance Gate B result (assert_certificate_sensitive), never a parallel table,
  V5 empty domain and V8 stubbed definition (text checks, deliberately conservative: anything they cannot settle
     is UNCHECKED, never PASS),
and the LABEL (rule R1). Columns F (refuted), V3 (contradictory hypotheses), V4 (witness), V6 and V7 (flags) come
from the Lean-side probes (S3, checks/negation_probe); here they are inputs, and NOT_RUN blocks the label.

Vocabulary follows the probe: VACUOUS, REFUTED, WITNESSED, PROBE_ONLY, inconclusive; one-sided results keep
one-sided names (R3). A waiver is an ALLOW line, and it never counts as a witness (R4).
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
    V5: str = "UNCHECKED"
    V6: str = "-"
    V7: str = "-"
    V8: str = "UNCHECKED"
    V9: str = "UNDECLARED"


# ---------------------------------------------------------------- columns computed here

def v1_text(text: str) -> dict[str, str]:
    """V1[text]: the existing per-theorem reflexivity audit (audit.py's pass)."""
    return {name: ("VACUOUS" if _is_reflexive(stmt) else "PASS") for name, stmt in _iter_theorem_statements(text)}


def derive_v2(emitter: str | None, gate_b: bool | None) -> str:
    """V2 from the registry (spec 1, 2b). emitter None = a vendored theorem with no certificate.
    KeyError for an emitter absent from the registry (never guessed)."""
    if emitter is None:
        return "NOT_APPLICABLE(no certificate)"
    s = es.REGISTRY[emitter]
    kind = s.neg_control.kind if s.neg_control else None
    if kind == es.NEG_CONTROL_DECLARED_UNWIRED:
        return "OPEN"
    if s.stance == es.STRUCTURALLY_NONVACUOUS or kind == es.NEG_CONTROL_NOT_APPLICABLE:
        return f"NOT_APPLICABLE({s.reason})"
    if gate_b is None:
        return "OPEN"
    return "PASS" if gate_b else "VACUOUS"


_HEADER = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(?:theorem|lemma)\s+(\S+)(.*?):=",
                     re.M | re.S)
_EMPTY = re.compile(r"\bFin\s+0\b|\bFinset\.range\s+0\b|∈\s*\(?∅|\bEmpty\b")
_BOUNDED = re.compile(r"[∀∃]\s*[^,]*?\s∈\s|\bFin\s+[a-zA-Z_]|\bFinset\.range\s+[a-zA-Z_(]")
_STUB = re.compile(r"^(?:noncomputable )?def\s+(\S+)[^:=]*:\s*Prop\s*:=\s*(True|False)\b", re.M)


def _headers(text: str) -> dict[str, str]:
    return {m.group(1): m.group(2) for m in _HEADER.finditer(text)}


def v5_text(text: str) -> dict[str, str]:
    """V5[text]: VACUOUS on a literal empty domain (Fin 0, Finset.range 0, ∅, Empty) in the statement;
    UNCHECKED when a bounded quantifier over a non-literal range is present; PASS otherwise."""
    out = {}
    for name, hdr in _headers(text).items():
        out[name] = "VACUOUS" if _EMPTY.search(hdr) else ("UNCHECKED" if _BOUNDED.search(hdr) else "PASS")
    return out


def v8_text(text: str) -> dict[str, str]:
    """V8[text]: VACUOUS if the statement names a definition of THIS text stubbed to `Prop := True/False`."""
    stubs = {m.group(1) for m in _STUB.finditer(text)}
    return {name: ("VACUOUS" if any(re.search(r"\b" + re.escape(s) + r"\b", hdr) for s in stubs) else "PASS")
            for name, hdr in _headers(text).items()}


# ---------------------------------------------------------------- the label (rule R1)

def label(r: Row) -> str:
    """R1. REFUTED outranks all. "verified, non-vacuous" needs: F ran and found nothing; V1, V5, V8 PASS; V3 ran
    and found nothing (PROBE_ONLY); V4 WITNESSED, or N/A when there are no Prop antecedents; V2 PASS or
    NOT_APPLICABLE(reason). V9 always printed; flags V6/V7 printed when raised, never blocking."""
    if r.F == "REFUTED":
        return f"FALSE (refuted) | {r.V9}"
    open_cols = []
    if r.F != "-":
        open_cols.append(f"F={r.F}")
    for c in ("V1", "V5", "V8"):
        if getattr(r, c) != "PASS":
            open_cols.append(f"{c}={getattr(r, c)}")
    if r.V3 != "PROBE_ONLY":
        open_cols.append(f"V3={r.V3}")
    if not (r.V4 == "WITNESSED" or r.V4.startswith("N/A")):
        open_cols.append(f"V4={r.V4}")
    if not (r.V2 == "PASS" or r.V2.startswith("NOT_APPLICABLE")):
        open_cols.append(f"V2={r.V2}")
    flags = [f"{c}={getattr(r, c)}" for c in ("V6", "V7") if getattr(r, c) != "-"]
    tail = f" | {r.V9}" + (f" | flags: {', '.join(flags)}" if flags else "")
    if open_cols:
        return f"kernel-checked; open: {', '.join(open_cols)}{tail}"
    return f"verified, non-vacuous{tail}"
