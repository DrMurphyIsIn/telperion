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
    derive_v2,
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
    assert v1_text(REFLEXIVE) == {"t_refl": "VACUOUS"}


def test_V1_text_misses_ring_identity_by_design():
    """TRUSTED_FLOOR Finding 1: the text check's located gap; V2/V7 are the columns that catch it."""
    assert v1_text(RING_IDENTITY) == {"t_ring": "PASS"}


def test_V5_catches_empty_domain():
    assert v5_text(EMPTY_DOMAIN) == {"t_fin0": "VACUOUS"}


def test_V5_genuine_is_pass_and_bounded_unknown_is_unchecked():
    assert v5_text(GENUINE) == {"t_gen": "PASS"}
    assert v5_text("theorem t_b (n : ℕ) : ∀ k ∈ Finset.range n, k < n := by simp\n") == {"t_b": "UNCHECKED"}


def test_V8_catches_stub_definition():
    assert v8_text(STUB_DEF) == {"t_stub": "VACUOUS"}
    assert v8_text(GENUINE) == {"t_gen": "PASS"}


def test_V2_derived_from_registry():
    sens = next(n for n, s in es.REGISTRY.items()
                if s.stance == es.CERTIFICATE_SENSITIVE and s.neg_control.kind == es.NEG_CONTROL_ADAPTER)
    assert derive_v2(sens, True) == "PASS"
    assert derive_v2(sens, False) == "VACUOUS"
    assert derive_v2(sens, None) == "OPEN"            # Gate B not run on this instance
    structural = next(n for n, s in es.REGISTRY.items() if s.stance == es.STRUCTURALLY_NONVACUOUS)
    assert derive_v2(structural, None).startswith("NOT_APPLICABLE(")
    assert derive_v2(None, None) == "NOT_APPLICABLE(no certificate)"  # vendored theorem (spec 2b)


def test_V2_open_for_declared_unwired():
    unwired = es.neg_control_unwired_emitters()
    if not unwired:
        pytest.skip("no DECLARED_UNWIRED emitter in the registry")
    assert derive_v2(unwired[0], True) == "OPEN"     # an adapter is possible but not built: never PASS


def test_V2_unknown_emitter_refused():
    with pytest.raises(KeyError):
        derive_v2("NoSuchEmitter", True)


# ---------------------------------------------------------------- the label (rule R1)

FULL = dict(F="-", V1="PASS", V2="PASS", V3="PROBE_ONLY", V4="WITNESSED", V5="PASS", V6="-", V7="-",
            V8="PASS", V9="UNCONDITIONAL")


def test_genuine_hypothesised_theorem_reaches_full_label():
    assert label(Row("t_gen", **FULL)) == "verified, non-vacuous | UNCONDITIONAL"


def test_refuted_outranks_everything():
    assert label(Row("t", **{**FULL, "F": "REFUTED"})).startswith("FALSE (refuted)")


def test_conditional_always_printed():
    out = label(Row("t", **{**FULL, "V9": "CONDITIONAL(GRH; LLS Lemma 2.5)"}))
    assert out == "verified, non-vacuous | CONDITIONAL(GRH; LLS Lemma 2.5)"


def test_flags_do_not_block_but_are_printed():
    out = label(Row("t", **{**FULL, "V6": "FLAG(conclusion provable alone)"}))
    assert out.startswith("verified, non-vacuous") and "V6=FLAG" in out


@pytest.mark.parametrize("col,val", [("V1", "VACUOUS"), ("V2", "OPEN"), ("V2", "VACUOUS"), ("V3", "VACUOUS"),
                                     ("V3", "inconclusive"), ("V3", "NOT_RUN"), ("V4", "PROBE_ONLY"),
                                     ("V5", "UNCHECKED"), ("V5", "VACUOUS"), ("V8", "VACUOUS"), ("F", "NOT_RUN")])
def test_each_open_column_blocks_the_label(col, val):
    out = label(Row("t", **{**FULL, col: val}))
    assert out.startswith("kernel-checked; open:") and col in out


VALUES = {
    "F": ["-", "REFUTED", "NOT_RUN"],
    "V1": ["PASS", "VACUOUS"],
    "V2": ["PASS", "VACUOUS", "OPEN", "NOT_APPLICABLE(x)"],
    "V3": ["PROBE_ONLY", "VACUOUS", "inconclusive", "NOT_RUN"],
    "V4": ["WITNESSED", "PROBE_ONLY", "N/A(no hypotheses)", "ALLOW(why, who)"],
    "V5": ["PASS", "VACUOUS", "UNCHECKED"],
    "V8": ["PASS", "VACUOUS"],
}


def _expected(r: dict) -> str:
    """An independent restatement of R1, written separately from the module, for the truth table."""
    if r["F"] == "REFUTED":
        return "FALSE"
    ok = (r["F"] == "-" and r["V1"] == "PASS" and r["V5"] == "PASS" and r["V8"] == "PASS"
          and r["V3"] == "PROBE_ONLY"
          and (r["V4"] == "WITNESSED" or r["V4"].startswith("N/A"))
          and (r["V2"] == "PASS" or r["V2"].startswith("NOT_APPLICABLE")))
    return "VERIFIED" if ok else "OPEN"


def test_label_truth_table():
    cols = list(VALUES)
    n = 0
    for combo in itertools.product(*(VALUES[c] for c in cols)):
        r = dict(zip(cols, combo))
        out = label(Row("t", V6="-", V7="-", V9="UNCONDITIONAL", **r))
        exp = _expected(r)
        if exp == "FALSE":
            assert out.startswith("FALSE (refuted)"), (r, out)
        elif exp == "VERIFIED":
            assert out.startswith("verified, non-vacuous"), (r, out)
        else:
            assert out.startswith("kernel-checked; open:"), (r, out)
        n += 1
    assert n == 3 * 2 * 4 * 4 * 4 * 3 * 2


def test_allow_waiver_is_not_witnessed():
    """An ALLOW line on V4 is a recorded waiver, not a witness: it blocks the full label (R1, R4)."""
    out = label(Row("t", **{**FULL, "V4": "ALLOW(no witness constructible, reviewer)"}))
    assert out.startswith("kernel-checked; open:") and "V4" in out


def test_limits_text_is_printed_verbatim():
    assert "named classes" in LIMITS_TEXT.lower() and "cannot show that a statement means" in LIMITS_TEXT.lower()
