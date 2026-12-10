"""Vacuity battery, S2: the Python side of VACUITY_SPEC v0.11 (bb's S2 reviews B-1..B-4, B-1..B-3 of the refutation
review, N-1..N-3, N-5, N-6, and bb's amendments (a) and (b) to v0.11 applied).

One row per theorem, one result per column. This module computes the columns that need no Lean:
  V1 reflexive conclusion (the EXISTING text audit: nonvacuity._iter_theorem_statements/_is_reflexive; the report
     names it "V1[text]"; V1 on the elaborated type is S3 work),
  V2 certificate-insensitivity, DERIVED from the emitter registry (emitter_sensitivity.REGISTRY) and the
     per-instance Gate B result (assert_certificate_sensitive), never a parallel table,
  V5 empty domain and V8 stubbed definition (text checks, deliberately conservative: anything they cannot settle
     is UNCHECKED, never PASS; V5[text] PASSes only a statement with no bounded or finite binder at all, and V8[text]
     is VACUOUS or UNCHECKED only),
  the SHAPE (decide_shape: the head symbol of the elaborated conclusion, False / Not / other, cross-checked with the
     refutation registry emitter_sensitivity.REFUTATION_REGISTRY by emitted theorem kind),
  V3 on a refutation (derive_v3: from a K3 kernel record for THIS theorem at the current artifact hash; the false
     probe's own result is printed beside it and never gates; on the Not-form the premise probe gates too),
  V4 / V4' on a refutation (derive_v4, derive_v4p), V9 for a prelude theorem (derive_v9_prelude: a declared table,
     never inferred from hypothesis names),
and the LABEL (rule R1). Columns F (refuted), V3 (ordinary), V4 (witness), V6 and V7 (flags) come from the
Lean-side probes (S3, checks/negation_probe); here they are inputs, and NOT_RUN blocks the label.

Vocabulary follows the probe: VACUOUS, REFUTED, WITNESSED, PROBE_ONLY, inconclusive; one-sided results keep
one-sided names (R3). A waiver is an ALLOW line, and it never counts as a witness (R4). Every value computed here
carries its method in brackets ([text], [gateB]); the Lean side supplies [elab]. F's clean value is
NOT_REFUTED[<method>]; UNSEARCHED(no Testable instance) does not block and is printed inside the label (§2e).
"""
from __future__ import annotations

import re
from dataclasses import dataclass, replace
from typing import Iterable, NamedTuple

from . import emitter_sensitivity as es
from .nonvacuity import _is_reflexive, _iter_theorem_statements
from .statement_authors import STATEMENT_AUTHORS
from .trust.scan import declarations

LIMITS_TEXT = (
    "Telperion excludes named classes of vacuity mechanically and says where the classes end. It cannot show that "
    "a statement means what the prose says (that is the reader's job, with the statement card). Inconclusive "
    "probes exclude nothing. For a CONDITIONAL theorem, non-vacuity is exactly as open as its hypothesis. The "
    "accurate sentence is: no vacuity of classes V1-V8 found; V9 as stated; F (REFUTED) none. "
    "On a False-form refutation (`... -> False`) no premise is distinguished, so a contradictory proper subset of "
    "the premises (the refutation holding without the rest of the system) is not detected: V4' sees only single "
    "hypotheses. The same theorem written in Not-form (`... : not Q`) gets the stronger check (the premise probe "
    "without Q)."
)

COLUMNS = ("F", "V1", "V2", "V3", "V4", "V5", "V6", "V7", "V8", "V9")

# shape vocabulary (decide_shape)
ORDINARY = "ordinary"
FALSE_FORM = es.FALSE_FORM
NOT_FORM = es.NOT_FORM
_ELAB_ONLY = "[elab only]"
_DATA_DEPENDENT = "[elab; registry: data-dependent]"

# V9 for prelude / library theorems, keyed by prelude theorem name (spec §2f). Entries are DECLARED by a reader of
# the prelude, never inferred from hypothesis names. Shipped empty: a declaration is a human claim about the
# theorem's dependence, and none has been made yet; callers pass their own table to derive_v9_prelude.
PRELUDE_V9_DECLARED: dict[str, str] = {}


@dataclass(frozen=True)
class Row:
    """One theorem's columns. Defaults FAIL CLOSED (N-5): a caller that forgets decide_shape gets an ordinary row
    whose V3/V4 are NOT_RUN, so a refutation never reaches a label by omission."""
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
    shape: str = ORDINARY   # decide_shape(): ordinary / refutation(False-form) / refutation(Not-form), with the
                            # suffix [elab only] or [elab; registry: data-dependent], or DISCREPANCY(...)
    V3p: str = "-"          # V3[probe] (refutation only): the false probe's own result; printed, never gating
    V3prem: str = "-"       # V3[premises] (Not-form only): the false probe on the premises WITHOUT Q; gates
    K3: str = "-"           # the kernel record behind V3 = REFUTATION(kernel-checked): checker, exit status, hash
    V4p: str = "-"          # V4' (refutation only): each hypothesis alone has a witness; printed, never gating
    emitter: str | None = None  # the emitter that wrote the file (REGISTRY key); None = vendored / no emitter. The
                                # label derives the allowed V2 text for this emitter itself (§2g V-2): a row without
                                # it gets only the strict rule (PASS[gateB]; NOT_APPLICABLE(no certificate) on [elab only])


@dataclass(frozen=True)
class K3Record:
    """A kernel check of one artifact: the K3 evidence a refutation's V3 is read from (spec v0.9)."""
    theorem: str
    artifact_hash: str
    checker: str
    exit_status: int


class V3Result(NamedTuple):
    V3: str
    V3p: str
    K3: str


# ---------------------------------------------------------------- columns computed here

def v1_text(text: str) -> dict[str, str]:
    """V1[text]: the existing per-theorem reflexivity audit (audit.py's pass)."""
    return {name: ("VACUOUS[text]" if _is_reflexive(stmt) else "PASS[text]")
            for name, stmt in _iter_theorem_statements(text)}


def _elab_shape(head: str) -> str:
    if not head:
        raise ValueError("decide_shape: the elaborated conclusion's head symbol is required")
    if head == "False":
        return f"refutation({FALSE_FORM})"
    if head == "Not":
        return f"refutation({NOT_FORM})"
    return ORDINARY


def _form_of(shape: str) -> str | None:
    if shape.startswith(f"refutation({FALSE_FORM})"):
        return FALSE_FORM
    if shape.startswith(f"refutation({NOT_FORM})"):
        return NOT_FORM
    return None


def decide_shape(head: str, emitter: str | None, theorem: str | None = None, emit_shape: str | None = None) -> str:
    """Spec v0.11 §2f. `head` is the HEAD SYMBOL of the elaborated conclusion after introducing all binders and Prop
    antecedents with only Not unfolded (decided in Lean, S3): `False` gives the False-form, `Not` the Not-form (so
    `¬ P` and `a ∉ s` count), anything else (`Ne`, `Eq`, `IsEmpty`, ...) is ordinary. No list of notations is kept.

    With an emitter the shape is cross-checked against the refutation registry row for (emitter, theorem name):
    ALWAYS must agree in form, NEVER (or no row) must be ordinary, a mismatch is a DISCREPANCY (blocks, to bb). A
    DATA_DEPENDENT row is checked against the emitter's per-instance `emit_shape` metadata ("False-form", "Not-form"
    or "ordinary") when given, else the elaborated shape prints with "[elab; registry: data-dependent]". A prelude
    row (library theorem inside an emitted file) prints [elab only], its form still cross-checked. With no emitter
    the shape is the elaborated type's alone ([elab only]). KeyError for an emitter absent from the registry;
    ValueError for a missing theorem name when the emitter has rows, or for emit metadata on a non-data-dependent row.
    """
    elab = _elab_shape(head)
    if emitter is None:
        return elab + _ELAB_ONLY if elab != ORDINARY else ORDINARY
    es.REGISTRY[emitter]
    rows = es.refutation_rows(emitter)
    if rows and theorem is None:
        raise ValueError(f"decide_shape: {emitter} has registry rows by theorem name; the theorem name is required")
    # §2g W-1: the row for this name in THIS emitter's file: an included prelude row, else the emitter's own rows
    # (es.refutation_row); a name matching both is AMBIGUOUS_NAME and blocks
    row = es.refutation_row(emitter, theorem) if theorem is not None else None
    if row is es.AMBIGUOUS_NAME:
        return "DISCREPANCY(ambiguous name)"
    if emit_shape is not None and (row is None or row.value != es.REFUTATION_DATA_DEPENDENT):
        raise ValueError("decide_shape: emit metadata is read only for a DATA_DEPENDENT registry row")
    if row is None or row.value == es.REFUTATION_NEVER:
        return elab if elab == ORDINARY else f"DISCREPANCY(elab={elab}, registry=NEVER)"
    if row.value == es.REFUTATION_DATA_DEPENDENT:
        if emit_shape is None:
            return elab + _DATA_DEPENDENT
        if emit_shape not in (FALSE_FORM, NOT_FORM, ORDINARY):
            raise ValueError(f"decide_shape: emit metadata shape {emit_shape!r} is not False-form/Not-form/ordinary")
        meta = ORDINARY if emit_shape == ORDINARY else f"refutation({emit_shape})"
        return elab if elab == meta else f"DISCREPANCY(elab={elab}, emit metadata={meta})"
    reg = f"refutation({row.form})"
    tag = "prelude" if row.prelude else "ALWAYS"
    if elab != reg:
        return f"DISCREPANCY(elab={elab}, registry={tag}({row.form}))"
    return elab + _ELAB_ONLY if row.prelude else elab


def derive_v3(shape: str, probe_v3: str, theorem: str, artifact_hash: str,
              records: Iterable[K3Record] = ()) -> V3Result:
    """V3 for a refutation (spec v0.9): REFUTATION(kernel-checked) iff a K3 record for THIS theorem with the CURRENT
    artifact hash exists and its checker exited 0; otherwise OPEN(no kernel record) (or the failed record named).
    The false probe's own result is returned as V3p (printed beside, never gating for this shape: the probe splits
    premises at the colon and sees only data binders on the arrow form). On an ordinary shape the probe's value IS
    V3 and the record is not consulted. The Not-form's premise probe is a separate column (derive_v3_premises)."""
    if not shape.startswith("refutation"):
        return V3Result(probe_v3, "-", "-")
    hits = [r for r in records if r.theorem == theorem and r.artifact_hash == artifact_hash]
    if not hits:
        return V3Result("OPEN(no kernel record)", probe_v3, "-")
    if len({r.exit_status == 0 for r in hits}) > 1:
        return V3Result("OPEN(conflicting kernel records)", probe_v3,
                        "; ".join(f"{r.checker} exit {r.exit_status}" for r in hits))
    rec = hits[0]
    k3 = f"{rec.checker} exit {rec.exit_status} @ {rec.artifact_hash}"
    if rec.exit_status != 0:
        return V3Result(f"OPEN(kernel record failed: {rec.checker} exit {rec.exit_status})", probe_v3, k3)
    return V3Result("REFUTATION(kernel-checked)", probe_v3, k3)


def derive_v3_premises(shape: str, has_premises: bool, probe: str) -> str:
    """V3[premises] on the Not-form (spec §2f, bb (a)): the false probe on the premises WITHOUT Q. The battery
    decides N/A(no premises) from the telescope when nothing precedes ¬Q (`1 ∉ s`, `¬ ∃ x, …`); otherwise the
    probe's own value stands (PROBE_ONLY passes; VACUOUS, NOT_RUN, ERROR, inconclusive block). "-" off the Not-form."""
    if _form_of(shape) != NOT_FORM:
        return "-"
    return "N/A(no premises)" if not has_premises else probe


def derive_v4(shape: str, probe_v4: str) -> str:
    """V4 is decided by the battery from the shape, never taken from the emitter: a refutation's premises are
    jointly unsatisfiable by its own claim, so N/A(refutation). On an ordinary shape the probe's value stands, and
    N/A(refutation) there is an ERROR."""
    if shape.startswith("refutation"):
        return "N/A(refutation)"
    if probe_v4 == "N/A(refutation)":
        return "ERROR(N/A(refutation) on an ordinary shape)"
    return probe_v4


def derive_v4p(shape: str, v9: str, probe_v4p: str) -> str:
    """V4' (refutation only, printed, never gating): each hypothesis alone has a witness. On a CONDITIONAL Not-form
    (N-6: `hRH : P → …` ⊢ ¬P, where P itself is a premise after intros) a FLAG would ask for a witness of an opaque
    Prop, so it prints N/A(opaque Prop) instead; UNSEARCHED and the other values stand. "-" on an ordinary shape."""
    if not shape.startswith("refutation"):
        return "-"
    if _form_of(shape) == NOT_FORM and v9.startswith("CONDITIONAL(") and probe_v4p.startswith("FLAG("):
        return "N/A(opaque Prop)"
    return probe_v4p


def derive_v9_prelude(theorem: str, declared: dict[str, str] | None = None, statement: str | None = None) -> str:
    """V9 for a prelude / library theorem (spec §2f): from the DECLARED table keyed by prelude theorem name, else
    UNDECLARED (blocks). `statement` is accepted and deliberately ignored: V9 is never inferred from hypothesis names
    (a name like hRH is a premise of a generic lemma, not a stated dependence)."""
    table = PRELUDE_V9_DECLARED if declared is None else declared
    return table.get(theorem, "UNDECLARED")


def derive_v2(emitter: str | None, gate_b: bool | None, row: es.RefutationRow | None = None) -> str:
    """V2 from the registry (spec 1, 2b). emitter None = a vendored theorem with no certificate.
    KeyError for an emitter absent from the registry (never guessed). For a CERTIFICATE_SENSITIVE stance, Gate B
    decides regardless of the control kind (bb B-3). §2g V-3: a PRELUDE registry row decides first: the library
    theorem has no certificate whatever emitter wrote the file, so NOT_APPLICABLE(no certificate)."""
    if row is not None and row.prelude:
        return "NOT_APPLICABLE(no certificate)"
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


def derive_v2_for(emitter: str | None, theorem: str | None, gate_b: bool | None) -> str:
    """derive_v2 for one emitted theorem: looks up its registry row in THIS emitter's file (§2g W-1: an included
    prelude row applies only in a file of its own or a declared including emitter; otherwise the emitter's own row
    and stance decide) and hands it to derive_v2. OPEN[ambiguous name] when a prelude row and a non-prelude row both
    match (blocks). KeyError for an unknown emitter."""
    if emitter is not None:
        es.REGISTRY[emitter]
    row = es.refutation_row(emitter, theorem) if (emitter is not None and theorem is not None) else None
    if row is es.AMBIGUOUS_NAME:
        return "OPEN[ambiguous name]"
    return derive_v2(emitter, gate_b, row=row)


def _structural_v2(emitter: str | None) -> str | None:
    """§2g V-2: the ONE NOT_APPLICABLE text a STRUCTURALLY_NONVACUOUS emitter may carry on a Not-form refutation,
    computed by the battery from the registry stance; None for any other emitter or no emitter."""
    if emitter is None or es.REGISTRY[emitter].stance != es.STRUCTURALLY_NONVACUOUS:
        return None
    v2 = derive_v2(emitter, None)
    return v2 if v2.startswith("NOT_APPLICABLE(") else None       # never an OPEN[...] value


_HEADER_KINDS = ("theorem", "lemma")      # the statements read (K-0b C6: trust.scan finds them)
_EMPTY = re.compile(r"\bFin\s+0\b|\bFinset\.range\s+0\b|∈\s*\(?∅|\bEmpty\b")
# Any bounded or finite binder at all: membership, Fin, Finset, Fintype/Finite, Set, subtypes. Text cannot settle
# their emptiness (Fin (k - k), Finset.Icc 5 3, {n // n < 0}), so their presence gives UNCHECKED, never PASS (B-2).
_BOUNDED = re.compile(r"∈|∉|\bFin\b|\bFinset\b|\bFintype\b|\bFinite\b|\bSet\b|//")
_STUB = re.compile(r"^(?:noncomputable )?(?:def|abbrev)\s+(\S+)[^:=\n]*(?::\s*Prop\s*)?:=\s*(True|False)\b", re.M)


def _headers(text: str) -> dict[str, str]:
    """name -> the text between the name and the first `:=` after it, for each theorem/lemma."""
    out = {}
    for d in declarations(text):
        if d.kind in _HEADER_KINDS and (assign := text.find(":=", d.end)) != -1:
            out[d.name] = text[d.end:assign]
    return out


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

_NOT_REFUTED = re.compile(r"NOT_REFUTED\[[^\]]+\]")


def _f_class(f: str) -> str:
    """§2e: REFUTED outranks; NOT_REFUTED[method] is the clean value; exactly UNSEARCHED(no Testable instance) is non-gating and printed inside
    the label; everything else (inconclusive, ERROR, NOT_RUN, a bare NOT_REFUTED without its method) blocks."""
    if f.startswith("REFUTED"):
        return "refuted"
    if _NOT_REFUTED.fullmatch(f):
        return "ok"
    if f == "UNSEARCHED(no Testable instance)":   # bb V-1: the ONE non-gating value; any other UNSEARCHED(...) blocks
        return "unsearched"
    return "block"


def _conditional_names(v9: str) -> str | None:
    if v9.startswith("CONDITIONAL(") and v9.endswith(")"):
        return v9[len("CONDITIONAL("):-1]
    return None


def label(r: Row) -> str:
    """R1. REFUTED outranks all. The full label needs: F NOT_REFUTED[method] (UNSEARCHED passes and is printed inside
    the label); V1, V5, V8 PASS (any method); V3 ran and found nothing (PROBE_ONLY); V4 WITNESSED, or N/A when there
    are no Prop antecedents; V2 exactly PASS[gateB], or exactly the NOT_APPLICABLE text derive_v2 returns for the
    file's emitter, or NOT_APPLICABLE(no certificate) with no emitter (§2g W-2); V9 declared (UNDECLARED blocks, bb B-1). A
    CONDITIONAL V9 gives "verified; non-vacuity CONDITIONAL on: names". V2's NOT_APPLICABLE reason and raised flags
    V6/V7 are printed, never blocking. Refutation shapes go to _label_refutation."""
    f = _f_class(r.F)
    if f == "refuted":      # bb H-1 (S3 sheet v0.2): WHICH REFUTED, in full (evaluated / kernel-checked / failed check)
        return f"FALSE (refuted) | F: {r.F} | {r.V9}"
    if r.shape.startswith("refutation") or r.shape.startswith("DISCREPANCY"):
        return _label_refutation(r)
    open_cols = []
    if f == "block":
        open_cols.append(f"F={r.F}")
    for c in ("V1", "V5", "V8"):
        if not getattr(r, c).startswith("PASS"):
            open_cols.append(f"{c}={getattr(r, c)}")
    if r.V3 != "PROBE_ONLY":
        open_cols.append(f"V3={r.V3}")
    if not (r.V4 == "WITNESSED" or (r.V4.startswith("N/A") and r.V4 != "N/A(refutation)")):
        open_cols.append(f"V4={r.V4}")
    # §2g W-2: exact. With an emitter: PASS[gateB], or exactly derive_v2's NOT_APPLICABLE text for that emitter (a
    # structural stance). X-1: with NO emitter there is no Gate B, so NOT_APPLICABLE(no certificate) ONLY (vendored /
    # [elab only]); PASS[gateB] does not pass. Caller text never.
    if r.emitter is None:
        v2_allowed = {"NOT_APPLICABLE(no certificate)"}
    else:
        v2_allowed = {"PASS[gateB]"}
        structural = _structural_v2(r.emitter)
        if structural is not None:
            v2_allowed.add(structural)
    if r.V2 not in v2_allowed:
        open_cols.append(f"V2={r.V2}")
    if r.V9 == "UNDECLARED":
        open_cols.append("V9=UNDECLARED")
    flags = [f"{c}={getattr(r, c)}" for c in ("V6", "V7") if getattr(r, c) != "-"]
    extra = (f" | V2={r.V2}" if r.V2.startswith("NOT_APPLICABLE") else "") + \
        (f" | flags: {', '.join(flags)}" if flags else "") + \
        (f" | shape={r.shape}" if r.shape != ORDINARY else "")      # §2g P-3: "[elab; registry: data-dependent]"
    f_text = f" | F: {r.F}" if f == "unsearched" else ""
    if open_cols:
        return f"kernel-checked; open: {', '.join(open_cols)}{f_text} | {r.V9}{extra}"
    names = _conditional_names(r.V9)
    if names is not None:
        return f"verified; non-vacuity CONDITIONAL on: {names}{f_text}{extra}"
    return f"verified, non-vacuous{f_text} | {r.V9}{extra}"


def _label_refutation(r: Row) -> str:
    """Spec §2d-2f, the refutation label rule in full: "verified refutation | <V9>" (or, N-1, "verified refutation;
    CONDITIONAL on: <names>") only if F NOT_REFUTED[method] (UNSEARCHED passes, printed inside); V1, V5, V8 PASS;
    V2 = PASS[gateB] exactly for an emitter-produced refutation, and NOT_APPLICABLE(no certificate) exactly when the
    shape is [elab only] (no emitter: no Gate B, N-2/N-3); V3 = REFUTATION(kernel-checked) from the K3 record; on the
    Not-form also V3[premises] = PROBE_ONLY or N/A(no premises) (bb (a): every other value blocks); V4 =
    N/A(refutation); V9 declared. V3[probe], K3, V4' and the V6/V7 flags are printed, never gating. A DISCREPANCY
    shape always blocks.
    §2g V-2: on the NOT-FORM only, an emitter whose registry stance is STRUCTURALLY_NONVACUOUS may instead carry
    V2 = exactly the NOT_APPLICABLE text derive_v2 returns for r.emitter (computed here, never taken from the caller);
    that reason is printed in full beside the label. The False-form stays strict at PASS[gateB].
    §2g V-4: a DATA_DEPENDENT refutation without per-instance metadata stays open on
    shape=unconfirmed(data-dependent, no metadata); its shape text is still printed."""
    open_cols = []
    if r.shape.startswith("DISCREPANCY"):
        open_cols.append(f"shape={r.shape}")
    if r.shape.endswith(_DATA_DEPENDENT):
        open_cols.append("shape=unconfirmed(data-dependent, no metadata)")
    # §2g X-2: an [elab only] shape on a row that names an emitter is consistent only if that emitter's file includes
    # a prelude row for THIS theorem (its own, or a declared includer's); a mixed row (caller-supplied shape) is open
    if _ELAB_ONLY in r.shape and r.emitter is not None and es.prelude_row(r.theorem, r.emitter) is None:
        open_cols.append("shape=[elab only] inconsistent with emitter")
    f = _f_class(r.F)
    if f == "block":
        open_cols.append(f"F={r.F}")
    for c in ("V1", "V5", "V8"):
        if not getattr(r, c).startswith("PASS"):
            open_cols.append(f"{c}={getattr(r, c)}")
    not_form = _form_of(r.shape) == NOT_FORM
    elab_only = _ELAB_ONLY in r.shape
    if elab_only:
        v2_allowed = {"NOT_APPLICABLE(no certificate)"}
    else:
        v2_allowed = {"PASS[gateB]"}
        structural = _structural_v2(r.emitter) if not_form else None
        if structural is not None:
            v2_allowed.add(structural)
    if r.V2 not in v2_allowed:
        open_cols.append(f"V2={r.V2}")
    if r.V3 != "REFUTATION(kernel-checked)":
        open_cols.append(f"V3={r.V3}")
    if not_form and r.V3prem not in ("PROBE_ONLY", "N/A(no premises)"):
        open_cols.append(f"V3[premises]={r.V3prem}")
    if r.V4 != "N/A(refutation)":
        open_cols.append(f"V4={r.V4}")
    if r.V9 == "UNDECLARED":
        open_cols.append("V9=UNDECLARED")
    extra = f" | shape={r.shape}"
    if r.V3p != "-":
        extra += f" | V3[probe]={r.V3p}"
    if not_form and f"V3[premises]={r.V3prem}" not in open_cols:
        extra += f" | V3[premises]={r.V3prem}"
    if r.K3 != "-":
        extra += f" | K3={r.K3}"
    if r.V4p != "-":
        extra += f" | V4'={r.V4p}"
    if r.V2.startswith("NOT_APPLICABLE(") and f"V2={r.V2}" not in open_cols and not elab_only:
        extra += f" | V2={r.V2}"                                   # §2g V-2: the structural reason, in full
    flags = [f"{c}={getattr(r, c)}" for c in ("V6", "V7") if getattr(r, c) != "-"]
    extra += f" | flags: {', '.join(flags)}" if flags else ""
    f_text = f" | F: {r.F}" if f == "unsearched" else ""
    if open_cols:
        return f"kernel-checked; open: {', '.join(open_cols)}{f_text} | {r.V9}{extra}"
    names = _conditional_names(r.V9)
    if names is not None:
        return f"verified refutation; CONDITIONAL on: {names}{f_text}{extra}"
    return f"verified refutation{f_text} | {r.V9}{extra}"


# ---------------------------------------------------------------- label v3 (K-3 K3-3; K3_SHEET v0.5; bb h-1..h-5)

#: The label rules: "v2" is `label` above (S3b's labels, every file-based caller); "v3" is `label_v3`, for
#: `prove --kernel` only (c-5).
LABEL_VERSIONS = ("v2", "v3")
#: The exits label v3's non-passing outcomes take under `prove --kernel` (the user's Q-1 decisions of 2026-12-04/05,
#: recorded at K3-5): GATE_ERROR (11) at the stages vacuity, refuted and inconsistent (trust.claims.GATE_STAGES).
LABEL_V3_EXIT = {"ERROR": (11, "vacuity"), "REFUTED": (11, "refuted"), "INCONSISTENT": (11, "inconsistent")}

_VACUOUS_HYPOTHESES = "hypotheses contradictory (kernel-checked)"
_VACUOUS_V1 = "conclusion trivially true by its text"
_VACUOUS_V8 = "statement literally True or False after unfolding"
_VACUOUS_V5 = "a binder's type is empty by itself"           # K3-3c (Q-4, c-Q4-1)
_INCONSISTENT = "the statement is False after unfolding and proved without sorryAx"


@dataclass(frozen=True)
class LabelV3Input:
    """One theorem's inputs to label v3 (sheet v0.5 section 1). `full` is kernel.telescope.FullColumns (read by
    attribute); `examined` is V3's count (telescope.examined_of); `same` is telescope.same_telescope's result; `head`
    is S3's HEAD; `author` is "R2" on the --kernel path after TIE MATCH only, else None (c-1)."""
    row: Row
    examined: str
    full: object
    same: str | None = None
    head: str = ""
    author: str | None = None

    def __post_init__(self):
        if self.author is not None and self.author not in STATEMENT_AUTHORS:
            raise ValueError(f"label v3: author must be one of {sorted(STATEMENT_AUTHORS)} or None, not "
                             f"{self.author!r}")


def _flag(v: str) -> bool:
    return v.startswith("FLAG(")


def _v3_error(x: LabelV3Input) -> str | None:
    """Outcome 1's reason, or None: a failed tie (h-4 included), two readings of one telescope (e-3), or author R2
    on a row that is not R2's template (h-5)."""
    f = x.full
    for v in (x.examined, f.V3FULL, f.V3FULL_probe, f.examined_full, f.V6FULL, f.V5FULL):
        if v.startswith("ERROR("):
            return v
    if x.same is not None:
        return f"same telescope, two readings: {x.same}"
    r = x.row
    if x.author is not None and (r.V4 == "ERROR" or r.V4.startswith("ERROR(")):
        return f"V4={r.V4}"                                     # K3-5 p-1: under R2 the witness is the product's own
    if x.author is not None and (r.shape != ORDINARY or x.head != "LE.le" or r.emitter is not None):
        return (f"author {x.author} needs an ordinary LE.le row with no emitter: shape={r.shape}, HEAD={x.head}, "
                f"emitter={r.emitter}")
    return None


def _v3prem_v3(x: LabelV3Input) -> str:
    """Q-A: on the Not-form, V3[premises] is V3FULL (the full non-reducing telescope is the premises without Q);
    N/A(no premises) when there is no hypothesis."""
    return "N/A(no premises)" if x.full.examined_full == "N/A(no hypotheses)" else x.full.V3FULL


def _ordinary(shape: str) -> bool:
    """bb i-1: the shapes that reach outcome 6, `ordinary` with or without a suffix (decide_shape's data-dependent
    one); a DISCREPANCY shape is not ordinary."""
    return _form_of(shape) is None and not shape.startswith("DISCREPANCY")


def _vacuous_kind(x: LabelV3Input) -> str | None:
    """Outcome 4, by kind: the column that fired, or None (h-1, h-2, Q-2)."""
    r, form = x.row, _form_of(x.row.shape)
    if _ordinary(r.shape):
        if x.full.V3FULL == "VACUOUS":
            return f"{_VACUOUS_HYPOTHESES}: V3FULL=VACUOUS"
        if r.V3 == "VACUOUS":                                   # h-1: False from SOME of the hypotheses
            return f"{_VACUOUS_HYPOTHESES}: V3=VACUOUS"
    if form == NOT_FORM and "VACUOUS" in (_v3prem_v3(x), r.V3prem):
        return f"{_VACUOUS_HYPOTHESES}: V3[premises]=VACUOUS"
    if r.V1.startswith("VACUOUS"):
        return f"{_VACUOUS_V1}: V1={r.V1}"
    if r.V8.startswith("VACUOUS"):
        return f"{_VACUOUS_V8}: V8={r.V8}"
    if x.full.V5FULL == "VACUOUS[elab]":                       # c-Q4-2: the [elab] reading by itself only
        return f"{_VACUOUS_V5}: V5=VACUOUS[elab]"
    return None


def _v6_split(x: LabelV3Input) -> str:
    """n-2: S3's own V6 printed beside when exactly one of it and V6FULL is a FLAG (neither gates)."""
    return f" | V6[split]={x.row.V6}" if _flag(x.row.V6) != _flag(x.full.V6FULL) else ""


def label_v3(x: LabelV3Input) -> str:
    """Label v3 (sheet v0.5 section 2 with bb h-1..h-5, Q-2): see the outcomes in order below. `label` (v2) and
    `_label_refutation` are not edited; the refutation shapes go through `_label_refutation` unchanged.

    K-5 (C): The vacuity label examines the hypotheses it reaches by unfolding the module's own definitions at the head
    and opening the statement's binders, and, where the INNER reading was made, inside the conclusion: it opens
    implications and for-alls, the fields of a one-constructor structure (a user structure, an and, an iff, an exists)
    and library definitions one step at a time, except the relations it reads whole (LE.le, LT.lt, GE.ge, GT.gt, Eq,
    HEq, Dvd.dvd, and membership outside a Set), whose arguments it reads in depth. It does not open, and reports
    UNREACHED: an or and any other inductive with more than one constructor, a proposition the module itself declares,
    unless it is a structure or a definition, a head that is a projection of a structure term or any other term that is
    not a constant or a variable, a variable inside the conclusion whose type Lean cannot show inhabited, a subset of
    two sets, a predicate or a set passed as an argument, a proposition or a predicate anywhere inside a relation's
    arguments (an if's condition: such a statement reads UNREACHED even when the condition can hold, so UNREACHED is not
    read as 'suspect'; a decide; a filter's test) or a constant of the module's own there or in its instance, a proof
    field that a later field depends on, more than 16 hypothesis groups, and anything deeper than 64 steps. It reads as
    nothing inside, and does not examine: a relation whose meaning comes from a library instance (the order on functions
    over an empty index, a finite subset over an empty element type, a limit along the bottom filter), a value that is
    junk by convention (division by zero, truncated subtraction), functions, finite sets and sums over an empty index,
    and a statement true for a trivial reason. It notes, and does not examine, the outer instance arguments and types
    that V5 skips, so an instance argument whose class cannot hold is not seen. A hypothesis group the tactic does not
    refute is not shown to be satisfiable, and an iff with an unsatisfiable side reads vacuous. The read-back is the
    control."""
    return _label_v3(x, [])


def label_v3_parts(x: LabelV3Input) -> tuple:
    """K-5 K5-2 (bb G-c, c-1): (label v3's string, exactly as label_v3 prints it; the list of its open columns when
    the label comes from the ordinary rule (outcome 6), else None). Door B's pass rule reads the list, never the
    printed string.

    K-5 (C): The vacuity label examines the hypotheses it reaches by unfolding the module's own definitions at the head
    and opening the statement's binders, and, where the INNER reading was made, inside the conclusion: it opens
    implications and for-alls, the fields of a one-constructor structure (a user structure, an and, an iff, an exists)
    and library definitions one step at a time, except the relations it reads whole (LE.le, LT.lt, GE.ge, GT.gt, Eq,
    HEq, Dvd.dvd, and membership outside a Set), whose arguments it reads in depth. It does not open, and reports
    UNREACHED: an or and any other inductive with more than one constructor, a proposition the module itself declares,
    unless it is a structure or a definition, a head that is a projection of a structure term or any other term that is
    not a constant or a variable, a variable inside the conclusion whose type Lean cannot show inhabited, a subset of
    two sets, a predicate or a set passed as an argument, a proposition or a predicate anywhere inside a relation's
    arguments (an if's condition: such a statement reads UNREACHED even when the condition can hold, so UNREACHED is not
    read as 'suspect'; a decide; a filter's test) or a constant of the module's own there or in its instance, a proof
    field that a later field depends on, more than 16 hypothesis groups, and anything deeper than 64 steps. It reads as
    nothing inside, and does not examine: a relation whose meaning comes from a library instance (the order on functions
    over an empty index, a finite subset over an empty element type, a limit along the bottom filter), a value that is
    junk by convention (division by zero, truncated subtraction), functions, finite sets and sums over an empty index,
    and a statement true for a trivial reason. It notes, and does not examine, the outer instance arguments and types
    that V5 skips, so an instance argument whose class cannot hold is not seen. A hypothesis group the tactic does not
    refute is not shown to be satisfiable, and an iff with an unsatisfiable side reads vacuous. The read-back is the
    control."""
    box: list = []
    text = _label_v3(x, box)
    return text, (list(box[0]) if box else None)


def _label_v3(x: LabelV3Input, box: list) -> str:
    """label_v3's body (K5-2: moved here unchanged; `box` receives outcome 6's open columns)."""
    r = x.row
    v9 = STATEMENT_AUTHORS[x.author].v9 if x.author is not None else r.V9
    f = _f_class(r.F)
    # 1. ERROR: non-passing, never a choice between two readings; F printed when REFUTED (n-1)
    why = _v3_error(x)
    if why is not None:
        return f"ERROR | {why}{f' | F: {r.F}' if f == 'refuted' else ''} | {v9}"
    # 2. FALSE (refuted), exactly as v2
    if f == "refuted":
        return f"FALSE (refuted) | F: {r.F} | {v9}"
    # 3. INCONSISTENT (Q-2): a proved False, its own outcome
    if r.V8.startswith("INCONSISTENT"):
        return f"INCONSISTENT | {_INCONSISTENT}: V8={r.V8} | {v9}"
    # 4. VACUOUS, by kind, on any shape, before the refutation route (h-2)
    note = f" | {x.full.V5_note}" if x.full.V5_note else ""      # K3-3c: emptiness by the statement's hypothesis
    note += f" | {x.full.skipped_note}" if x.full.skipped_note else ""   # G7-8e: the binders V5 skipped, a note only
    note += f" | {x.full.inner_note}" if x.full.inner_note else ""  # G7-1: the descent into the conclusion
    kind = _vacuous_kind(x)
    if kind is not None:
        return f"VACUOUS | {kind} | {v9}{note}"
    # 5. the refutation shapes: _label_refutation, with V6FULL and (Not-form) V3[premises] from V3FULL
    if r.shape.startswith("refutation") or r.shape.startswith("DISCREPANCY"):
        r5 = replace(r, V6=x.full.V6FULL, V5=x.full.V5FULL)          # k-4: V5 from TELE, as V6
        if _form_of(r.shape) == NOT_FORM:
            r5 = replace(r5, V3prem=_v3prem_v3(x))
        probe = f" | V3FULL[probe]={x.full.V3FULL_probe}" if x.full.V3FULL_probe != "-" else ""
        return _label_refutation(r5) + probe + _v6_split(x) + note
    # 6. the ordinary rule of v2, with V3FULL in place of V3 (F-2 (2)), V2 and V9 from the author's table (c-1)
    open_cols = []
    if f == "block":
        open_cols.append(f"F={r.F}")
    for c, v in (("V1", r.V1), ("V5", x.full.V5FULL), ("V8", r.V8)):       # V5 from TELE (K3-3c)
        if not v.startswith("PASS"):
            open_cols.append(f"{c}={v}")
    if x.full.V3FULL != "PROBE_ONLY":
        open_cols.append(f"V3FULL={x.full.V3FULL}")
    if not (r.V4 == "WITNESSED" or (r.V4.startswith("N/A") and r.V4 != "N/A(refutation)")):
        open_cols.append(f"V4={r.V4}")
    if x.author is not None:
        v2_allowed = {STATEMENT_AUTHORS[x.author].v2}
    elif r.emitter is None:
        v2_allowed = {"NOT_APPLICABLE(no certificate)"}
    else:
        v2_allowed = {"PASS[gateB]"}
        structural = _structural_v2(r.emitter)
        if structural is not None:
            v2_allowed.add(structural)
    if r.V2 not in v2_allowed:
        open_cols.append(f"V2={r.V2}")
    if v9 == "UNDECLARED":
        open_cols.append("V9=UNDECLARED")
    box.append(list(open_cols))                         # K5-2 (bb c-1): the open columns, as data
    flags = [f"V6={x.full.V6FULL}"] if x.full.V6FULL != "-" else []
    flags += [f"V7={r.V7}"] if r.V7 != "-" else []
    extra = (f" | V2={r.V2}" if r.V2.startswith("NOT_APPLICABLE") else "") + \
        (f" | flags: {', '.join(flags)}" if flags else "") + \
        (f" | shape={r.shape}" if r.shape != ORDINARY else "")      # as v2 (bb i-1)
    f_text = f" | F: {r.F}" if f == "unsearched" else ""
    suffix = f" | V3={r.V3} examined {x.examined}" + _v6_split(x) + note
    if open_cols:
        return f"kernel-checked; open: {', '.join(open_cols)}{f_text} | {v9}{extra}{suffix}"
    names = _conditional_names(v9)
    if names is not None:
        return f"verified; non-vacuity CONDITIONAL on: {names}{f_text}{extra}{suffix}"
    return f"verified, non-vacuous{f_text} | {v9}{extra}{suffix}"
