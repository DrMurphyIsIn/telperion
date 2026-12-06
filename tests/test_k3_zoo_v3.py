"""K-3 K3-1 (K3_SHEET v0.2 F-4, the zoo v3 table; bb REVIEW_K3_SHEET_v0.2 nits): the zoo v3 rows and their
registration, as test data only (no Lean, no Lean text changed).

Placement: S3b's zoo (vacuity_probes.ZOO, 19 rows) and its registry (tests/s3b_registry.py, a verbatim copy pinned by
the S3b label test) are left untouched. ZOO is pinned by tests/test_k1_moves.py (what stays in vacuity_probes is
unchanged and nothing new is defined there), and c-5 asks that S3b's outputs stay reproducible. So zoo v3 lives in
tests/k3_zoo_v3.py: ZOO_V3 = S3b's 19 rows (the same objects) + the 9 new rows, each registered twice, at what
today's probe is expected to give and at what V3FULL (B1) should give. The values are registrations, measured only
by the K-3 block."""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

import k3_zoo_v3 as z3
from telperion import vacuity_probes
from telperion.trust import scan

NEW = ("t_contra_arrow", "t_neg_arrow", "t_v6_arrow", "t_ne_arrow", "t_false_arrow", "t_partial", "t_after_arrow",
       "t_r2", "t_inst", "t_not_contra", "t_not_sat",          # K3-3 (Q-A): the Not-form pair
       "t_fin0_after", "t_isempty_inst", "t_isempty_hyp", "t_empty_mixed",   # K3-3c: an empty domain
       "t_false_real")                                          # K3-9: h-6's row; measured at K3-10
EXAMINED = re.compile(r"\d+/\d+|UNEXAMINED\(0 of \d+\)|PARTIAL\(\d+ of \d+\)|N/A\(no hypotheses\)")


def test_s3b_zoo_is_reused_unchanged():
    assert z3.ZOO_V3[:19] == vacuity_probes.ZOO and len(vacuity_probes.ZOO) == 19
    assert all(a is b for a, b in zip(z3.ZOO_V3[:19], vacuity_probes.ZOO))


def test_the_new_rows_in_order_and_unique():
    assert tuple(r.name for r in z3.ZOO_V3[19:]) == NEW
    assert len(z3.ZOO_V3) == 35              # 19 + 9 (K3-1) + 2 (K3-3) + 4 (K3-3c) + 1 (K3-9); 36 statements
    names = [r.name for r in z3.ZOO_V3]
    assert len(set(names)) == len(names) and len({r.module for r in z3.ZOO_V3}) == len(names)


# the statements, exactly (sheet v0.2 F-4 with bb's nits: t_partial intro, t_r2 mul_nonneg;
# K3-1 review n-3: t_r2's def is t_r2_stmt, not a one-letter root name)
TEXTS = {
    "t_contra_arrow": "theorem t_contra_arrow : ∀ x : ℤ, x < 0 → 0 < x → x = 7 := by intro x; omega",
    "t_neg_arrow": "theorem t_neg_arrow : ∀ x : ℤ, x < 0 → 0 < x → False := by intro x; omega",
    "t_v6_arrow": "theorem t_v6_arrow : ∀ x : ℕ, 3 < x → 0 ≤ x := fun x _ => Nat.zero_le x",
    "t_ne_arrow": "theorem t_ne_arrow : ∀ x : ℤ, 0 < x → x ≠ 0 := by intro x; omega",
    "t_false_arrow": "theorem t_false_arrow (P Q : Prop) (hp : P) (hq : Q) : P → Q → False := sorry",
    "t_partial": "theorem t_partial (x : ℤ) (h : x < 0) : 0 < x → x = 7 := by intro h'; omega",
    "t_after_arrow": ("theorem t_after_arrow : ∀ x : ℤ, x < 0 → ∀ y : ℤ, y = x → 0 < y → x = 7 := "
                      "by intro x hx y hy hy'; omega"),
    "t_r2": ("def t_r2_stmt : Prop := ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ u * v\n"
             "theorem t_r2 : t_r2_stmt := by intro u v hu hv; exact mul_nonneg hu hv"),
    "t_inst": "theorem t_inst (p : ℕ) [Fact p.Prime] : 2 ≤ p := (Fact.out : p.Prime).two_le",
    "t_not_contra": "theorem t_not_contra : ∀ x : ℤ, x < 0 → 0 < x → ¬ (x = 7) := by intro x h1 h2; omega",
    "t_not_sat": "theorem t_not_sat : ∀ x : ℤ, 0 < x → ¬ (x = 0) := by intro x h; omega",
    "t_fin0_after": ("theorem t_fin0_after : ∀ x : ℕ, 0 < x → ∀ i : Fin 0, (i : ℕ) = x := "
                     "fun _ _ i => i.elim0"),
    "t_isempty_inst": "theorem t_isempty_inst (α : Type) [IsEmpty α] (x y : α) : x = y := isEmptyElim x",
    "t_isempty_hyp": "theorem t_isempty_hyp (α : Type) (h : IsEmpty α) (x y : α) : x = y := (h.false x).elim",
    "t_empty_mixed": ("theorem t_empty_mixed (α : Type) [IsEmpty α] (x : α) (i : Fin 0) : (i : ℕ) = 7 := "
                      "i.elim0"),
    # K3-9 (bb p-1): sos_ref_x2_plus_1's statement and proof, which built at the K-3 block, renamed; copied by
    # arch/k3/code/K3_9_extract_v0.1.py from examples/sos_refutation/frozen/SOSRefutation.lean lines 12-16 (md5
    # 9301895a15a7088198a2eaf12ee09294, SOSREF_SOURCES), never typed
    "t_false_real": ("theorem t_false_real : ∀ x : ℝ, 1 + x ^ 2 = 0 → False := by\n"
                     "  intro x he1\n"
                     "  have s0 : (0:ℝ) ≤ 1 * (x)^2 := by positivity\n"
                     "  have key : (-1:ℝ) = 1 * (x)^2 := by linear_combination (0 - 1) * he1\n"
                     "  linarith"),
}


@pytest.mark.parametrize("name", NEW)
def test_each_new_row_text(name):
    row = next(r for r in z3.ZOO_V3 if r.name == name)
    assert row.lean == TEXTS[name]
    assert row.allow_sorry is (name == "t_false_arrow")       # only the planted refutation shape carries a sorry


@pytest.mark.parametrize("name", NEW)
def test_each_new_row_through_the_trust_scan(name):
    text = TEXTS[name]
    thms = [d.name for d in scan.declarations(text) if d.kind == "theorem"]
    assert thms == [name]
    assert scan.unmatched_keywords(text) == []
    refused = [r.what for r in scan.refusals(text)]
    assert refused == (["sorry"] if name == "t_false_arrow" else [])


def test_the_omega_rows_intro_first():
    """bb (v0.1 F-4, v0.2 nit): omega never on a goal that still starts with a ∀ or an arrow."""
    for name in NEW:
        if "omega" in TEXTS[name]:
            assert re.search(r":= by intro [^;]+; omega$", TEXTS[name]), name


def test_only_t_r2_has_a_witness_and_it_is_the_arity_formula():
    """F-8: the R2 witness is a function of the symbol count alone: n zeros, n le_rfl, then trivial."""
    wit = {r.name: r.witness for r in z3.ZOO_V3[19:]}
    assert {k for k, v in wit.items() if v is not None} == {"t_r2"}
    assert wit["t_r2"] == "⟨0, 0, le_rfl, le_rfl, trivial⟩" == z3.r2_witness(2)


@pytest.mark.parametrize("n,want", [(1, "⟨0, le_rfl, trivial⟩"), (2, "⟨0, 0, le_rfl, le_rfl, trivial⟩"),
                                    (3, "⟨0, 0, 0, le_rfl, le_rfl, le_rfl, trivial⟩")])
def test_the_arity_witness(n, want):
    assert z3.r2_witness(n) == want
    assert z3.r2_witness(0) is None             # K3-4: the product function; 0 symbols, no witness (F-8)


# ---------------------------------------------------------------- the registration (sheet v0.2 F-4 table)
def test_every_new_row_is_registered_twice():
    assert set(z3.REG) == set(NEW)
    for name, reg in z3.REG.items():
        assert set(reg) == {"route", "today", "expected"}, name
        assert reg["route"] in ("ordinary", "refutation"), name
        for side in ("today", "expected"):
            ex = reg[side].get("examined")
            assert ex is None or EXAMINED.fullmatch(ex), (name, side, ex)


@pytest.mark.parametrize("name,today_ex,expected_ex,v3full", [
    ("t_contra_arrow", "UNEXAMINED(0 of 2)", "2/2", "VACUOUS"),
    ("t_v6_arrow", "UNEXAMINED(0 of 1)", "1/1", "PROBE_ONLY"),
    ("t_ne_arrow", "UNEXAMINED(0 of 1)", "1/1", "PROBE_ONLY"),
    ("t_partial", "PARTIAL(1 of 2)", "2/2", "VACUOUS"),
    ("t_after_arrow", "UNEXAMINED(0 of 3)", "3/3", "VACUOUS"),
    ("t_r2", "UNEXAMINED(0 of 2)", "2/2", "PROBE_ONLY"),
    ("t_inst", "1/1", "1/1", "PROBE_ONLY"),
])
def test_the_ordinary_rows(name, today_ex, expected_ex, v3full):
    reg = z3.REG[name]
    assert reg["route"] == "ordinary"
    assert reg["today"]["examined"] == today_ex and reg["expected"]["examined"] == expected_ex
    assert reg["expected"]["V3FULL"] == v3full


def test_the_v6_and_witness_rows():
    assert z3.REG["t_v6_arrow"]["today"]["V6"] == "N/A(no hypotheses)"
    assert z3.REG["t_v6_arrow"]["expected"]["V6"].startswith("FLAG")
    for side in ("today", "expected"):          # K3-1 review n-1: neither depends on V3FULL
        assert z3.REG["t_r2"][side]["V4"] == "WITNESSED", side
        assert z3.REG["t_r2"][side]["F"] == "UNSEARCHED(no Testable instance)", side


# ---------------------------------------------------------------- K3-2 (sheet v0.4 section 5; bb's B1 ruling f3e86a7b)
REFUTATION_SHAPE = "refutation(False-form)[elab only]"          # no emitter is named for a zoo row
FULL = ("pkm", "V3FULL", "V3FULL[probe]", "examined", "V6FULL")
# p/k/n/m, V3FULL, V3FULL[probe], examined[full], V6FULL: sheet v0.4 section 5, derived by the rule, not measured
# ("MEASURED" = recorded by the block, not registered)
# K3-8 (bb g-3, g-4): two V6FULL entries are MEASURED in Lean at the K-3 block (run_20261205T190244Z), read
# from the fixture by key, never typed
_K3_8 = json.loads((Path(__file__).parent / "fixtures" / "k3_block_190244Z.json").read_text(
    encoding="utf-8"))["values"]
# K3-10 (bb t-3): t_false_real's V3FULL[probe] is MEASURED at the v3 block (run_20261206T173708Z), read from the
# fixture by key, never typed
_K3_10 = json.loads((Path(__file__).parent / "fixtures" / "k3_block_173708Z.json").read_text(
    encoding="utf-8"))["values"]
SECTION5 = {
    "t_contra_arrow": ((1, 0, 2, 3), "VACUOUS", "-", "2/2", "-"),
    "t_neg_arrow": ((1, 0, 2, 3), "N/A(refutation)", "VACUOUS", "2/2", "-"),
    "t_v6_arrow": ((1, 0, 1, 2), "PROBE_ONLY", "-", "1/1", "FLAG"),
    "t_ne_arrow": ((1, 0, 1, 2), "PROBE_ONLY", "-", "1/1", "-"),
    "t_false_arrow": ((4, 2, 4, 6), "N/A(refutation)", "PROBE_ONLY", "4/4", "-"),
    "t_partial": ((2, 1, 2, 3), "VACUOUS", "-", "2/2", "-"),
    "t_after_arrow": ((1, 0, 3, 5), "VACUOUS", "-", "3/3", "-"),
    "t_r2": ((2, 0, 2, 4), "PROBE_ONLY", "-", "2/2", "-"),
    "t_inst": ((2, 1, 1, 2), "PROBE_ONLY", "-", "1/1", "MEASURED"),
    # K3-3 (sheet v0.5 section 3; bb: p/k/n/m and HEAD Not right): V3FULL is computed, not routed, on the Not-form
    "t_not_contra": ((1, 0, 2, 3), "VACUOUS", "-", "2/2", "-"),
    "t_not_sat": ((1, 0, 1, 2), "PROBE_ONLY", "-", "1/1", "-"),
    # K3-3c (note v0.2 section 6); V3FULL PROBE_ONLY on these is a prediction (bb k-2)
    "t_fin0_after": ((1, 0, 1, 3), "PROBE_ONLY", "-", "1/1", _K3_8["t_fin0_after/expected V6FULL"]["value"]),
    "t_isempty_inst": ((4, 1, 1, 4), "PROBE_ONLY", "-", "1/1", "-"),
    "t_isempty_hyp": ((4, 1, 1, 4), "PROBE_ONLY", "-", "1/1", "-"),
    "t_empty_mixed": ((4, 1, 1, 4), "PROBE_ONLY", "-", "1/1", _K3_8["t_empty_mixed/expected V6FULL"]["value"]),
    # K3-9 (note v0.1 1.2): sos_ref_x2_plus_1's telescope (L6c PASS); V3FULL[probe] is one of EITHER's two
    # (measured, K3-10)
    "t_false_real": ((1, 0, 1, 2), "N/A(refutation)", _K3_10["t_false_real/expected V3FULL[probe]"]["value"],
                     "1/1", "-"),
}


@pytest.mark.parametrize("name", NEW)
def test_section5_full_columns(name):
    exp = z3.REG[name]["expected"]
    assert tuple(exp[f] for f in FULL) == SECTION5[name]
    assert "pending" not in exp


@pytest.mark.parametrize("name", ["t_neg_arrow", "t_false_arrow", "t_false_real"])
def test_the_refutation_rows_field_by_field(name):
    """c-6 at K3-2: the refutation route (B1 (ii)). V3 from the kernel record (none in the block), the old probe as
    V3[probe], V3FULL N/A(refutation), the full probe as V3FULL[probe]; a FLAG on V6FULL is a DISCREPANCY for these
    registered rows (e-1)."""
    reg = z3.REG[name]
    assert reg["route"] == "refutation"
    assert reg["today"]["HEAD"] == "False" and reg["today"]["shape"] == REFUTATION_SHAPE
    assert reg["today"]["V3"] == "OPEN(no kernel record)" and reg["today"]["V3[probe]"] == "PROBE_ONLY"
    assert reg["expected"]["V3FULL"] == "N/A(refutation)" and reg["expected"]["V6FULL"] == "-"


def test_the_refutation_rows_old_examined():
    assert z3.REG["t_neg_arrow"]["today"]["examined"] == "UNEXAMINED(0 of 2)"
    assert z3.REG["t_false_arrow"]["today"]["examined"] == "PARTIAL(2 of 4)"


def test_v6_expected_agrees_with_v6full():
    """t_v6_arrow's K3-1 `V6` (expected) is the full-premise V6, the same thing as V6FULL."""
    assert z3.REG["t_v6_arrow"]["expected"]["V6"] == z3.REG["t_v6_arrow"]["expected"]["V6FULL"] == "FLAG"


def test_t_inst_is_p_equals_m():
    """Sheet v0.4 section 4: p = m, so V3FULL must equal V3 and V6FULL must equal V6 (both measured in one replay)."""
    p, _, _, m = z3.REG["t_inst"]["expected"]["pkm"]
    assert p == m and z3.REG["t_inst"]["expected"]["same_telescope"] is True
    assert all(z3.REG[n]["expected"].get("same_telescope", False) is False for n in NEW if n != "t_inst")


NOT_FORM_SHAPE = "refutation(Not-form)[elab only]"


@pytest.mark.parametrize("name,prem_v2,prem_v3,examined", [
    ("t_not_contra", "PROBE_ONLY", "VACUOUS", "UNEXAMINED(0 of 2)"),
    ("t_not_sat", "PROBE_ONLY", "PROBE_ONLY", "UNEXAMINED(0 of 1)"),
])
def test_the_not_form_pair(name, prem_v2, prem_v3, examined):
    """Q-A (sheet v0.5 section 3): label v3 takes V3[premises] from V3FULL; v2 keeps the old split's."""
    reg = z3.REG[name]
    assert reg["route"] == "refutation" and reg["today"]["HEAD"] == "Not" and reg["today"]["shape"] == NOT_FORM_SHAPE
    assert reg["today"]["V3[premises]"] == prem_v2 and reg["expected"]["V3[premises]"] == prem_v3
    assert reg["today"]["examined"] == examined


def test_every_new_row_registers_its_label_inputs():
    """K3-3 (h-3): the raw S3 values each row's registered label v3 string is computed from."""
    for name in NEW:
        today = z3.REG[name]["today"]
        assert {"F", "V3", "V4", "V6", "HEAD"} <= set(today), name


@pytest.mark.parametrize("name,v5full", [("t_fin0_after", "VACUOUS[elab]"),
                                         ("t_isempty_inst", "EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4)"),
                                         ("t_isempty_hyp", "EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4)"),
                                         ("t_empty_mixed", "VACUOUS[elab]")])
def test_the_empty_domain_rows(name, v5full):
    """K3-3c (the user's c-Q4-1 ruling; bb k-2): S3's V5 reads VACUOUS[elab] on all four (the local instance is in
    scope there); TELE's V5 tells by itself from by hypothesis. The IsEmpty rows' V3/V3FULL and hyp readings are
    predictions, marked."""
    reg = z3.REG[name]
    assert reg["today"]["V5"] == "VACUOUS[elab]" and reg["expected"]["V5FULL"] == v5full
    if name != "t_fin0_after":
        assert {"V3", "V3FULL", "V5raw"} <= set(reg["expected"]["predicted"])
    assert ("V5" in reg["expected"]["predicted"]) is (name == "t_isempty_hyp")      # bb n-f: the explicit bracket


def test_every_earlier_new_row_reads_v5_pass():
    for name in NEW[:11]:
        assert z3.REG[name]["expected"]["V5FULL"] == "PASS[elab]", name
