"""Vacuity battery, S2 (Python side, no Lean): spec VACUITY_SPEC v0.3.

Columns computed here: V1 (text audit), V2 (derived from the registry + the per-instance Gate B result), V5 and V8
(text checks), V9 (declared conditionality), and the LABEL. Columns F, V3, V4, V6, V7 come from Lean-side probe
records (S3); here they are inputs. The zoo plants one case per column; a truth-table test pins the label rule R1.
"""
from __future__ import annotations

import itertools

import pytest

from telperion import emitter_sensitivity as es
from telperion.vacuity_battery import (
    LIMITS_TEXT,
    Row,
    decide_shape,
    derive_v2,
    derive_v4,
    label,
    v1_text,
    v5_text,
    v8_text,
)

# ---------------------------------------------------------------- the zoo (one planted case per column)

REFLEXIVE = "theorem t_refl : (2 : ℕ) = 2 := rfl\n"
RING_IDENTITY = "theorem t_ring (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n"
EMPTY_DOMAIN = "theorem t_fin0 (f : Fin 0 → ℕ) : ∀ i : Fin 0, f i = 7 := fun i => i.elim0\n"
STUB_DEF = "def StubP : Prop := True\n\ntheorem t_stub : StubP := trivial\n"
GENUINE = "theorem t_gen (x : ℝ) (hx : 0 < x) : 0 < x ^ 2 := by positivity\n"


def test_V1_catches_reflexive():
    assert v1_text(REFLEXIVE) == {"t_refl": "VACUOUS[text]"}


def test_V1_text_misses_ring_identity_by_design():
    """TRUSTED_FLOOR Finding 1: the text check's located gap; V2/V7 are the columns that catch it."""
    assert v1_text(RING_IDENTITY) == {"t_ring": "PASS[text]"}


def test_V5_catches_empty_domain():
    assert v5_text(EMPTY_DOMAIN) == {"t_fin0": "VACUOUS[text]"}


def test_V5_genuine_is_pass_and_bounded_unknown_is_unchecked():
    assert v5_text(GENUINE) == {"t_gen": "PASS[text]"}          # no bounded or finite binder at all
    assert v5_text("theorem t_b (n : ℕ) : ∀ k ∈ Finset.range n, k < n := by simp\n") == {"t_b": "UNCHECKED[text]"}


@pytest.mark.parametrize("stmt", ["(f : Fin (k - k) → ℕ) : True", "∀ x ∈ Finset.Icc 5 3, x = 0",
                                  "∀ x : {n : ℕ // n < 0}, x.1 = 7", "∀ x ∈ (S : Set ℕ), x = 0"])
def test_B2_V5_unsettled_binders_are_unchecked_not_pass(stmt):
    """bb B-2: text cannot settle these; PASS means only 'no bounded or finite binder at all'."""
    assert v5_text(f"theorem t_u {stmt} := sorry\n") == {"t_u": "UNCHECKED[text]"}


def test_V8_catches_stub_definition():
    assert v8_text(STUB_DEF) == {"t_stub": "VACUOUS[text]"}
    assert v8_text(GENUINE) == {"t_gen": "UNCHECKED[text]"}      # bb B-2: text mode is VACUOUS or UNCHECKED only


@pytest.mark.parametrize("src", ["abbrev StubQ : Prop := True\n\ntheorem t_q : StubQ := trivial\n",
                                 "def StubR := True\n\ntheorem t_r : StubR := trivial\n"])
def test_B2_V8_other_stub_forms_caught_or_unchecked(src):
    out = list(v8_text(src).values())[0]
    assert out in ("VACUOUS[text]", "UNCHECKED[text]")


def test_V2_derived_from_registry():
    sens = next(n for n, s in es.REGISTRY.items()
                if s.stance == es.CERTIFICATE_SENSITIVE and s.neg_control.kind == es.NEG_CONTROL_ADAPTER)
    assert derive_v2(sens, True) == "PASS[gateB]"
    assert derive_v2(sens, False) == "VACUOUS[gateB]"
    assert derive_v2(sens, None) == "OPEN[gateB not run]"            # Gate B not run on this instance
    structural = next(n for n, s in es.REGISTRY.items() if s.stance == es.STRUCTURALLY_NONVACUOUS)
    assert derive_v2(structural, None).startswith("NOT_APPLICABLE(")
    assert derive_v2(None, None) == "NOT_APPLICABLE(no certificate)"  # vendored theorem (spec 2b)


def test_V2_open_for_declared_unwired():
    unwired = es.neg_control_unwired_emitters()
    if not unwired:
        pytest.skip("no DECLARED_UNWIRED emitter in the registry")
    assert derive_v2(unwired[0], True) == "OPEN[declared_unwired]"     # an adapter is possible but not built: never PASS


def test_V2_unknown_emitter_refused():
    with pytest.raises(KeyError):
        derive_v2("NoSuchEmitter", True)


# ---------------------------------------------------------------- the label (rule R1)

FULL = dict(F="NOT_REFUTED", V1="PASS[elab]", V2="PASS[gateB]", V3="PROBE_ONLY", V4="WITNESSED", V5="PASS[elab]",
            V6="-", V7="-", V8="PASS[elab]", V9="UNCONDITIONAL")


def test_genuine_hypothesised_theorem_reaches_full_label():
    assert label(Row("t_gen", **FULL)) == "verified, non-vacuous | UNCONDITIONAL"


def test_refuted_outranks_everything():
    assert label(Row("t", **{**FULL, "F": "REFUTED"})).startswith("FALSE (refuted)")


def test_conditional_always_printed():
    out = label(Row("t", **{**FULL, "V9": "CONDITIONAL(GRH; LLS Lemma 2.5)"}))
    assert out == "verified; non-vacuity CONDITIONAL on: GRH; LLS Lemma 2.5"   # bb B-1


def test_B1_undeclared_conditionality_blocks():
    out = label(Row("t", **{**FULL, "V9": "UNDECLARED"}))
    assert out.startswith("kernel-checked; open:") and "V9" in out


def test_flags_do_not_block_but_are_printed():
    out = label(Row("t", **{**FULL, "V6": "FLAG(conclusion provable alone)"}))
    assert out.startswith("verified, non-vacuous") and "V6=FLAG" in out


@pytest.mark.parametrize("col,val", [("V1", "VACUOUS"), ("V2", "OPEN"), ("V2", "VACUOUS"), ("V3", "VACUOUS"),
                                     ("V3", "inconclusive"), ("V3", "NOT_RUN"), ("V4", "PROBE_ONLY"),
                                     ("V5", "UNCHECKED[text]"), ("V5", "VACUOUS[text]"), ("V8", "VACUOUS[text]"),
                                     ("V8", "UNCHECKED[text]"), ("F", "NOT_RUN"), ("V9", "UNDECLARED")])
def test_each_open_column_blocks_the_label(col, val):
    out = label(Row("t", **{**FULL, col: val}))
    assert out.startswith("kernel-checked; open:") and col in out


VALUES = {
    "F": ["NOT_REFUTED", "REFUTED", "NOT_RUN"],
    "V1": ["PASS[elab]", "VACUOUS[text]"],
    "V2": ["PASS[gateB]", "VACUOUS[gateB]", "OPEN[declared_unwired]", "NOT_APPLICABLE(x)",
           "NOT_APPLICABLE(no certificate)"],
    "V3": ["PROBE_ONLY", "VACUOUS", "inconclusive", "NOT_RUN", "REFUTATION(kernel-checked)"],
    "V4": ["WITNESSED", "PROBE_ONLY", "N/A(no hypotheses)", "ALLOW(why, who)", "N/A(refutation)"],
    "V5": ["PASS[elab]", "VACUOUS[text]", "UNCHECKED[text]"],
    "V8": ["PASS[elab]", "VACUOUS[text]"],
    "V9": ["UNCONDITIONAL", "CONDITIONAL(GRH)", "UNDECLARED"],
    "shape": ["ordinary", "refutation", "refutation[elab only]", "DISCREPANCY(elab=refutation, registry=ordinary)"],
}


def _expected(r: dict) -> str:
    """An independent restatement of R1 (spec v0.8), written separately from the module, for the truth table."""
    if r["F"] == "REFUTED":
        return "FALSE"
    if r["shape"].startswith("DISCREPANCY"):
        return "OPEN"
    common = (r["F"] == "NOT_REFUTED" and r["V1"].startswith("PASS") and r["V5"].startswith("PASS")
              and r["V8"].startswith("PASS") and r["V9"] != "UNDECLARED")
    if r["shape"].startswith("refutation"):
        v2_ok = r["V2"].startswith("PASS") or (r["shape"] == "refutation[elab only]"
                                               and r["V2"] == "NOT_APPLICABLE(no certificate)")
        ok = common and v2_ok and r["V3"] == "REFUTATION(kernel-checked)" and r["V4"] == "N/A(refutation)"
        return "REFUTATION" if ok else "OPEN"
    ok = (common and r["V3"] == "PROBE_ONLY"
          and (r["V4"] == "WITNESSED" or (r["V4"].startswith("N/A") and r["V4"] != "N/A(refutation)"))
          and (r["V2"].startswith("PASS") or r["V2"].startswith("NOT_APPLICABLE")))
    if not ok:
        return "OPEN"
    return "CONDITIONAL" if r["V9"].startswith("CONDITIONAL") else "VERIFIED"


def test_label_truth_table():
    cols = list(VALUES)
    n = 0
    seen = set()
    for combo in itertools.product(*(VALUES[c] for c in cols)):
        r = dict(zip(cols, combo))
        out = label(Row("t", V6="-", V7="-", **r))
        exp = _expected(r)
        seen.add(exp)
        if exp == "FALSE":
            assert out.startswith("FALSE (refuted)"), (r, out)
        elif exp == "VERIFIED":
            assert out.startswith("verified, non-vacuous"), (r, out)
        elif exp == "CONDITIONAL":
            assert out.startswith("verified; non-vacuity CONDITIONAL on:"), (r, out)
        elif exp == "REFUTATION":
            assert out.startswith("verified refutation |"), (r, out)
        else:
            assert out.startswith("kernel-checked; open:"), (r, out)
        n += 1
    assert n == 3 * 2 * 5 * 5 * 5 * 3 * 2 * 3 * 4
    assert seen == {"FALSE", "VERIFIED", "CONDITIONAL", "REFUTATION", "OPEN"}


def test_allow_waiver_is_not_witnessed():
    """An ALLOW line on V4 is a recorded waiver, not a witness: it blocks the full label (R1, R4)."""
    out = label(Row("t", **{**FULL, "V4": "ALLOW(no witness constructible, reviewer)"}))
    assert out.startswith("kernel-checked; open:") and "V4" in out


def test_limits_text_is_printed_verbatim():
    assert "named classes" in LIMITS_TEXT.lower() and "cannot show that a statement means" in LIMITS_TEXT.lower()


def test_note_V2_reason_printed_beside_label():
    out = label(Row("t", **{**FULL, "V2": "NOT_APPLICABLE(positivity shape)"}))
    assert "V2=NOT_APPLICABLE(positivity shape)" in out


# ---------------------------------------------------------------- refutation shape (spec v0.8 §2d)

REF = dict(F="NOT_REFUTED", V1="PASS[elab]", V2="PASS[gateB]", V3="REFUTATION(kernel-checked)",
           V4="N/A(refutation)", V5="PASS[elab]", V6="-", V7="-", V8="PASS[elab]", V9="UNCONDITIONAL",
           shape="refutation")


def test_refutation_emitters_are_registered_and_certificate_sensitive():
    assert es.REFUTATION_SHAPED == {"InfeasibilityEmitter", "SOSRefutationEmitter", "RealNullstellensatzEmitter",
                                    "OrderBalanceEmitter"}
    for n in es.REFUTATION_SHAPED:
        assert es.REGISTRY[n].stance == es.CERTIFICATE_SENSITIVE


def test_decide_shape_cross_checks_the_registry():
    assert decide_shape(True, "InfeasibilityEmitter") == "refutation"
    assert decide_shape(False, "SOSEmitter") == "ordinary"
    assert decide_shape(False, "InfeasibilityEmitter").startswith("DISCREPANCY(")
    assert decide_shape(True, "SOSEmitter").startswith("DISCREPANCY(")
    assert decide_shape(True, None) == "refutation[elab only]"          # bb F-3: no emitter
    assert decide_shape(False, None) == "ordinary"
    with pytest.raises(KeyError):
        decide_shape(True, "NoSuchEmitter")


def test_v4_on_a_refutation_is_decided_by_the_battery():
    assert derive_v4("refutation", "PROBE_ONLY") == "N/A(refutation)"
    assert derive_v4("refutation[elab only]", "WITNESSED") == "N/A(refutation)"
    assert derive_v4("ordinary", "PROBE_ONLY") == "PROBE_ONLY"
    assert derive_v4("ordinary", "N/A(refutation)") == "ERROR(N/A(refutation) on an ordinary shape)"


def test_z_infeas_reaches_verified_refutation():
    assert label(Row("z_infeas", **REF)) == "verified refutation | UNCONDITIONAL"


def test_z_contra_ordinary_contradiction_stays_vacuous():
    out = label(Row("z_contra", **{**REF, "shape": "ordinary", "V3": "VACUOUS", "V4": "PROBE_ONLY"}))
    assert out.startswith("kernel-checked; open:") and "V3=VACUOUS" in out


def test_z_trivref_prints_the_v4p_flag_without_gating():
    out = label(Row("z_trivref", **REF, V4p="FLAG(hypothesis h unsatisfiable alone)"))
    assert out.startswith("verified refutation |") and "V4'=FLAG(hypothesis h unsatisfiable alone)" in out


def test_z_not_elab_only_with_no_certificate_reaches_the_label():
    out = label(Row("z_not", **{**REF, "shape": "refutation[elab only]", "V2": "NOT_APPLICABLE(no certificate)"}))
    assert out.startswith("verified refutation |") and "[elab only]" in out


def test_emitter_refutation_without_gate_b_stays_open():
    out = label(Row("t", **{**REF, "V2": "NOT_APPLICABLE(no certificate)"}))
    assert out.startswith("kernel-checked; open:") and "V2" in out


def test_z_ne_is_ordinary():
    assert decide_shape(False, None) == "ordinary"
    assert label(Row("z_ne", **{**REF, "shape": "ordinary", "V3": "PROBE_ONLY", "V4": "N/A(no hypotheses)"})) \
        == "verified, non-vacuous | UNCONDITIONAL"


def test_refutation_F_still_runs_and_refuted_outranks():
    assert label(Row("t", **{**REF, "F": "REFUTED"})).startswith("FALSE (refuted)")
    out = label(Row("t", **{**REF, "F": "NOT_RUN"}))
    assert out.startswith("kernel-checked; open:") and "F=NOT_RUN" in out


def test_discrepancy_blocks():
    out = label(Row("t", **{**REF, "shape": "DISCREPANCY(elab=ordinary, registry=refutation)"}))
    assert out.startswith("kernel-checked; open:") and "shape=DISCREPANCY" in out
