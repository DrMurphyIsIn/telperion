"""Vacuity battery, S3a: the Lean-side columns F (with F+), V3, V4, V1[elab] and V6, read from ONE replay callback
(run sheet VACUITY_S3_SHEET v0.2 §2; spec VACUITY_SPEC v0.16 §2, §2e, R1).

ONE CALLBACK, ONE REPLAY. The callback is checks/negation_probe's, rendered by ``negation_probe.render_callback``,
plus the S3 sections, in the same replay and under the same per-section budget of 200000 heartbeats. The probe's
files are not changed. Its rendered text is patched by PATCHES, each of which must match EXACTLY ONCE (the render
refuses otherwise, so a moved probe line fails closed):
  - the budget prints ``<kind> RUNTIME`` for a runtime exception (``isRuntime``: deep recursion, a memory bound)
    that is not a heartbeat timeout, for FALSE, NEGATION and the S3 sections. The probe folds these into FAILED /
    UNAVAILABLE. WITNESS, REDUCED and ALLOW keep the probe's fold, so a witness that hits one is still ERROR;
  - the FALSE probe's own ``catch`` hands a runtime exception on to the budget (it never prints FAILED for one);
  - the NEGATION probe also stores plausible's counterexample in a ref, for F+ (two patches: the ref, its set);
  - the S3 helpers (``namespace TelperionS3``) go before the callback.
The theorem name reaches Lean only as DATA, through the probe's ``_lean_name_expr``. S3 adds no name and no text from
the submission (its own auxiliary theorems have fixed names). The F+ values are plausible's printed counterexample values: they come from trusted ``Repr`` instances
(replay loads none from the module), and are parsed and elaborated as terms.

S3 SECTIONS (each prints exactly one result line; the sheet's §2b-2d):
  - FPLUS (only after ``NEGATION FAILURE``): instantiate the statement at the counterexample (data binders by name;
    Prop binders and then the negated conclusion by ``first | decide | norm_num``), and kernel-check the closed proof
    of ``¬ <statement>`` synchronously. ``PROVED axioms=[...]`` / ``FAILED`` / ``INCOMPLETE`` / TIMEOUT / RUNTIME.
    The statement is the statement as the probe reads it (its head-unfolded type, ``unfoldHeads``), not the declared
    type as written; the two are definitionally equal (bb N-4). Binders are matched to plausible's entries by NAME,
    so a shadowed or macro-scoped binder name gives a wrong or missing value, which ends as "kernel check failed"
    (safe: REFUTED still outranks; bb N-3).
  - ELAB: the conclusion of the non-reducing telescope (the probe's statement); with head Eq / Iff / HEq, its sides
    compared by ``withTransparency .instances (isDefEq l r)``. ``FLAG`` (defeq, mentions a telescope variable),
    ``CLOSED`` (defeq, closed), ``PASS``, ``NA head=<name>``.
  - TRIV: V6's fixed battery TRIV_BATTERY on the probe's premise telescope with every Prop premise cleared, each
    tactic in its own budget; the first that closes it (no mvars, no sorry, kernel-checked, clean axioms) prints
    ``FLAG <index> axioms=[...]``; else ``NONE``; ``NA depends`` / ``NA nohyp``.

S3b SECTIONS (VACUITY_S3B_SHEET v0.4 §2; each prints exactly one result line):
  - HEAD: the head of the conclusion after the FULL non-reducing telescope over the head-unfolded type (`OK <name>`,
    or `OK (non-constant:fvar|lam|other)`); PREMISES stays the probe's BOUNDED count. HEAD feeds decide_shape
    (battery_shape) and PREMISES > 0 feeds derive_v3_premises.
  - V8: VACUOUS when the expanded statement is exactly True or False, or its conclusion is True; INCONSISTENT when it
    is exactly False and the theorem is proved without sorryAx (top severity, never VACUOUS); else PASS. PASS[elab]
    means only "not a literal True/False after head unfolding" (V8_LIMIT).
  - V5: every non-Prop binder of the full telescope, instance and Sort binders skipped and listed; IsEmpty, then
    Nonempty, by synthInstance in each binder's own budget; anything else, a budget run out or a synthInstance error
    leaves the binder undetermined (UNCHECKED[elab](<binders>), never PASS).
`battery_row` builds the battery Row from the RAW probe values, every gating column through derive_v3 /
derive_v3_premises / derive_v4 (bb ruling 2da1831b R-3); V5 and V8 take the [elab] value (combine_v5 / combine_v8, a
V8 text-VACUOUS / elab-PASS disagreement is a blocking DISCREPANCY); `report_lines` prints V5[text] and V8[text]
beside them.

COLUMNS. `columns` maps the callback's lines to column values exactly per the sheet's §2a table, never from
classify()'s single verdict. classify() still runs on the same lines (RUNTIME folded back to the probe's own status,
`probe_lines`) and `cross_check` compares its verdict with the columns: a disagreement is a DISCREPANCY about S3
itself (`require_agreement` raises). V1[elab] never prints the word VACUOUS (bb H-2): it does not gate, and is
printed beside the label (`s3_label`). V6 never gates either; the battery prints it among the flags.
"""
from __future__ import annotations

from typing import NamedTuple

from .checks import lean_replay  # noqa: F401  (tests patch vacuity_probes.lean_replay.run_replay: the same module)
from .checks import negation_probe as probe  # noqa: F401
from .vacuity_battery import (ORDINARY, Row, decide_shape, derive_v3, derive_v3_premises, derive_v4, label, v1_text,
                              v5_text, v8_text)

# K-1 K1-2 (sheet v0.3 Q-2): the Lean side (the S3 callback, its parsers, run_s3) lives at L1 in
# checks/vacuity_sections.py, moved there verbatim; every name is re-exported (`vacuity_probes.X is
# checks.vacuity_sections.X`). The battery glue below stays here: it needs vacuity_battery.
from .checks.vacuity_sections import (  # noqa: F401
    TRIV_BATTERY, FPLUS_TACTIC, RUNTIME_KINDS, STATUSES, _PROBE_FOLD, F_NOT_REFUTED, F_UNSEARCHED, GAVEUP_REASON,
    V1_ELAB_VALUES, V6_NA, V8_ELAB_VALUES, V8_LIMIT, INCONSISTENT_ALERT, EXEMPT_UNCLEAN_FALSE, EXEMPT_INCONCLUSIVE,
    S3Discrepancy, S3Columns, _HELPERS, _LINE, _SECTIONS, _RUNTIME_LIST, PATCHES, render_callback, probe_lines, _one,
    _protocol_error, _all_error, _V5_DONE, _names, _v5, _head, _unclean, _v3, _fplus, _f, _v4, _v6, columns,
    expected_verdict, cross_check, require_agreement, columns_from_replay, run_s3,
)


# ---------------------------------------------------------------- into the battery

def s3_row(theorem: str, cols: S3Columns, **python_cols) -> Row:
    """A battery Row whose Lean columns F, V3, V4 and V6 come from `cols`; the Python columns (V1[text], V2, V5, V8,
    V9, shape, emitter) are the caller's."""
    return Row(theorem, F=cols.F, V3=cols.V3, V4=cols.V4, V6=cols.V6, **python_cols)


def combine_v8(text_value: str, elab: str) -> str:
    """S3b §2b: V8[elab] replaces V8[text] in the label when present. A disagreement (text VACUOUS, elab PASS) is a
    DISCREPANCY that BLOCKS the label (fail closed, bb A-5)."""
    if not elab:
        return text_value
    if text_value.startswith("VACUOUS") and elab.startswith("PASS"):
        return f"DISCREPANCY(V8[text]={text_value}, V8[elab]={elab})"
    return elab


def combine_v5(text_value: str, elab: str) -> str:
    """S3b §2c: V5[elab] replaces V5[text] in the label when present; V5[text] is printed beside (report_lines)."""
    return elab or text_value


def battery_shape(theorem: str, cols: S3Columns, emitter: str | None = None, emit_shape: str | None = None) -> str:
    """S3b §2a: the shape from the Lean-side HEAD (decide_shape, with its registry cross-check when an emitter is
    named). An all-ERROR row stays `ordinary` (its ERROR columns block it); a HEAD that was not read is a DISCREPANCY
    that blocks, never a silent `ordinary`."""
    if cols.HEAD == "ERROR":
        return ORDINARY
    if not cols.HEAD or cols.HEAD.startswith("UNREAD("):
        return f"DISCREPANCY(HEAD not read: {cols.HEAD or 'no HEAD'})"
    return decide_shape(cols.HEAD, emitter, theorem if emitter is not None else None, emit_shape)


def battery_row(theorem: str, cols: S3Columns, text: str, *, emitter: str | None = None,
                emit_shape: str | None = None, artifact_hash: str = "-", records=(), **python_cols) -> Row:
    """The battery Row of one probed theorem (S3b). Every gating column is derived by the battery from the RAW probe
    values in `cols` (bb ruling 2da1831b R-3):
    - shape from HEAD (battery_shape: decide_shape and its registry cross-check);
    - V3 and V3[probe] by derive_v3 (on a refutation shape V3 needs a K3 record for THIS theorem at `artifact_hash`
      among `records`, else OPEN(no kernel record), and the false probe's own result is V3[probe]; on an ordinary
      shape the probe's value stands);
    - V3[premises] by derive_v3_premises, has_premises = PREMISES > 0 (the probe's bounded count);
    - V4 by derive_v4 (N/A(refutation) on a refutation shape);
    - V1[text] from `text`; V5 and V8 the [elab] values when present (combine_v5 / combine_v8, which keep the text
      value otherwise and turn a V8 text/elab disagreement into a blocking DISCREPANCY).
    F and V6 are the probe's. V2, V9 and anything else are the caller's (`python_cols`)."""
    shape = battery_shape(theorem, cols, emitter, emit_shape)
    v3 = derive_v3(shape, cols.V3, theorem, artifact_hash, records)
    return Row(theorem, F=cols.F, V3=v3.V3, V3p=v3.V3p, K3=v3.K3, V4=derive_v4(shape, cols.V4), V6=cols.V6,
               V1=v1_text(text).get(theorem, "NOT_RUN"),
               V5=combine_v5(v5_text(text).get(theorem, "UNCHECKED[text]"), cols.V5elab),
               V8=combine_v8(v8_text(text).get(theorem, "UNCHECKED[text]"), cols.V8elab),
               shape=shape, V3prem=derive_v3_premises(shape, (cols.PREMISES or 0) > 0, cols.V3), emitter=emitter,
               **python_cols)


def report_lines(theorem: str, cols: S3Columns, text: str, **kw) -> tuple[str, str]:
    """The two report lines of one row, in the registration's format (sheet §4): the columns, with V5[text] and
    V8[text] printed beside the [elab] values that replace them in the label, then the label."""
    row = battery_row(theorem, cols, text, **kw)
    head = (f"{theorem} | HEAD {cols.HEAD} | PREMISES {cols.PREMISES} | shape {row.shape} | "
            f"V5[text] {v5_text(text).get(theorem, 'UNCHECKED[text]')} | "
            f"V8[text] {v8_text(text).get(theorem, 'UNCHECKED[text]')} | V1[text] {row.V1}")
    return head, f"   LABEL: {s3_label(row, cols)}"


def s3_label(row: Row, cols: S3Columns) -> str:
    """The battery's label with V1[elab] printed beside it (non-gating, spec §2 / bb P-2). No label past a
    DISCREPANCY: S3Discrepancy is raised instead."""
    require_agreement(cols)
    return f"{label(row)} | V1[elab]={cols.V1elab}"


# ---------------------------------------------------------------- §4 the zoo (the sheet's table)

class ZooRow(NamedTuple):
    name: str
    lean: str
    witness: str | None = None
    allow_sorry: bool = False         # bb G-1: only the planted t_false carries a sorry

    @property
    def module(self) -> str:
        return f"S3Zoo_{self.name}"


ZOO = (
    ZooRow("t_refl", "theorem t_refl (x : ℕ) : x = x := rfl"),
    ZooRow("t_addzero", "theorem t_addzero (a : ℕ) : a + 0 = a := Nat.add_zero a"),
    ZooRow("t_closed", "theorem t_closed : (2 : ℕ) + 2 = 4 := rfl"),
    ZooRow("t_contra", "theorem t_contra (x : ℤ) (h1 : x < 0) (h2 : 0 < x) : x = 7 := by omega"),
    ZooRow("t_unsat", "theorem t_unsat (x : ℝ) (h : x * x < 0) : x = 1 := by nlinarith [mul_self_nonneg x]"),
    ZooRow("t_false", "theorem t_false : ∀ n : ℕ, n < 5 := sorry", allow_sorry=True),
    ZooRow("t_alone", "theorem t_alone (x : ℕ) (h : 3 < x) : 0 ≤ x := Nat.zero_le x", "⟨4, by norm_num, trivial⟩"),
    ZooRow("t_gen", "theorem t_gen (x : ℕ) (h : 3 < x) : 4 ≤ x := h", "⟨4, by norm_num, trivial⟩"),
    ZooRow("t_def", "def t_def : ℕ := 3"),
    ZooRow("t_real", "theorem t_real (x : ℝ) (h : 0 < x) : 0 < x * x := by positivity"),
    ZooRow("t_rare", "theorem t_rare (n : ℕ) (h : n = 123456789) : n % 2 = 1 := by subst h; norm_num"),
    # S3b zoo v2 (VACUITY_S3B_SHEET v0.3 §4)
    ZooRow("t_true_stub", "def StubP : Prop := True\ntheorem t_true_stub : StubP := trivial"),
    ZooRow("t_hidden_stub", "def HidP (n : ℕ) : Prop := 0 ≤ n → True\ntheorem t_hidden_stub : ∀ n, HidP n := fun _ _ => trivial"),
    ZooRow("t_list", "theorem t_list (l : List ℕ) : l.length ≤ l.length + 1 := Nat.le_succ _"),
    ZooRow("t_notform", "theorem t_notform : ¬ ((2 : ℕ) + 2 = 5) := by decide"),
    ZooRow("t_false_form", "theorem t_false_form (h : (1 : ℕ) = 2) : False := absurd h (by decide)"),
    ZooRow("t_fin0", "theorem t_fin0 (i : Fin 0) : (i : ℕ) = 7 := i.elim0"),
    ZooRow("t_fin_n", "theorem t_fin_n (n : ℕ) (i : Fin n) : (i : ℕ) < n := i.isLt"),
    ZooRow("t_rare_w", "theorem t_rare_w (n : ℕ) (h : n = 123456789) : n % 2 = 1 := by subst h; norm_num",
           "⟨123456789, rfl, trivial⟩"),
)
