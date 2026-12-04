"""K-3 zoo v3 (K3_SHEET v0.2 F-4): S3b's 19 rows, unchanged, plus 9 new rows (28 rows; 29 statements with t_r2's
def). Test data only: nothing here runs Lean.

S3b's ZOO (vacuity_probes) and its registry (tests/s3b_registry.py) are not edited: ZOO is pinned by
tests/test_k1_moves.py and the registry is a verbatim, md5-pinned copy of S3b's, which c-5 keeps reproducible.

REG registers each new row twice: `today` is what the probe as it stands should give (old split; examined is the
K3-0 field, derived by the sheet's n rule where the sheet's "today" column is blank), `expected` is what V3FULL (B1)
should give. t_r2's V4 and F are registered on both sides, as neither depends on V3FULL (K3-1 review n-1). The
refutation rows (literal False) are registered field by field at K3-2 (c-6; B1 (ii))."""
from __future__ import annotations

from telperion.vacuity_probes import ZOO, ZooRow

NH = "N/A(no hypotheses)"
UNS = "UNSEARCHED(no Testable instance)"


def r2_witness(n: int) -> str:
    """F-8: R2's witness depends only on the symbol count: n zeros, n `le_rfl`, then `trivial`."""
    if n < 1:
        raise ValueError(f"R2 renders at least one symbol, got {n}")
    return "⟨" + ", ".join(["0"] * n + ["le_rfl"] * n + ["trivial"]) + "⟩"


NEW_ROWS = (
    ZooRow("t_contra_arrow", "theorem t_contra_arrow : ∀ x : ℤ, x < 0 → 0 < x → x = 7 := by intro x; omega"),
    ZooRow("t_neg_arrow", "theorem t_neg_arrow : ∀ x : ℤ, x < 0 → 0 < x → False := by intro x; omega"),
    ZooRow("t_v6_arrow", "theorem t_v6_arrow : ∀ x : ℕ, 3 < x → 0 ≤ x := fun x _ => Nat.zero_le x"),
    ZooRow("t_ne_arrow", "theorem t_ne_arrow : ∀ x : ℤ, 0 < x → x ≠ 0 := by intro x; omega"),
    ZooRow("t_false_arrow", "theorem t_false_arrow (P Q : Prop) (hp : P) (hq : Q) : P → Q → False := sorry",
           allow_sorry=True),
    ZooRow("t_partial", "theorem t_partial (x : ℤ) (h : x < 0) : 0 < x → x = 7 := by intro h'; omega"),
    ZooRow("t_after_arrow", "theorem t_after_arrow : ∀ x : ℤ, x < 0 → ∀ y : ℤ, y = x → 0 < y → x = 7 := "
                            "by intro x hx y hy hy'; omega"),
    ZooRow("t_r2", "def t_r2_stmt : Prop := ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ u * v\n"
                   "theorem t_r2 : t_r2_stmt := by intro u v hu hv; exact mul_nonneg hu hv", witness=r2_witness(2)),
    ZooRow("t_inst", "theorem t_inst (p : ℕ) [Fact p.Prime] : 2 ≤ p := (Fact.out : p.Prime).two_le"),
    # K3-3 (sheet v0.5 section 3, Q-A): the Not-form pair, `¬ (...)` so that HEAD is Not (`≠` would be Ne)
    ZooRow("t_not_contra",
           "theorem t_not_contra : ∀ x : ℤ, x < 0 → 0 < x → ¬ (x = 7) := by intro x h1 h2; omega"),
    ZooRow("t_not_sat", "theorem t_not_sat : ∀ x : ℤ, 0 < x → ¬ (x = 0) := by intro x h; omega"),
)

ZOO_V3 = ZOO + NEW_ROWS

RS = "refutation(False-form)[elab only]"          # no emitter is named for a zoo row
NS = "refutation(Not-form)[elab only]"
F_OK = "NOT_REFUTED[plausible, seed=271828]"
GAVE = ("inconclusive(plausible gave up after 200: too few generated values satisfied the statement's decidable "
        "hypotheses)")

# K3-2 (sheet v0.4 section 5; bb's B1 ruling f3e86a7b): `expected` gains pkm (TELE's p/k/n/m), V3FULL, V3FULL[probe],
# examined (= examined[full]) and V6FULL; "MEASURED" means recorded by the block, not registered. `same_telescope`
# marks p = m (section 4: V3FULL must equal V3, V6FULL must equal V6).
REG = {
    "t_contra_arrow": {"route": "ordinary",
                       "today": {"V3": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 2)", "V6": NH, "F": GAVE,
                                 "V4": "PROBE_ONLY", "HEAD": "Eq"},
                       "expected": {"pkm": (1, 0, 2, 3), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "2/2",
                                    "V6FULL": "-"}},
    "t_neg_arrow": {"route": "refutation",
                    "today": {"HEAD": "False", "shape": RS, "V3": "OPEN(no kernel record)", "V3[probe]": "PROBE_ONLY",
                              "examined": "UNEXAMINED(0 of 2)", "V6": NH, "F": GAVE, "V4": "PROBE_ONLY"},
                    "expected": {"pkm": (1, 0, 2, 3), "V3FULL": "N/A(refutation)", "V3FULL[probe]": "VACUOUS",
                                 "examined": "2/2", "V6FULL": "-"}},
    "t_v6_arrow": {"route": "ordinary",
                   "today": {"examined": "UNEXAMINED(0 of 1)", "V6": NH, "V3": "PROBE_ONLY", "F": F_OK,
                             "V4": "PROBE_ONLY", "HEAD": "LE.le"},
                   "expected": {"pkm": (1, 0, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                                "V6": "FLAG", "V6FULL": "FLAG"}},
    "t_ne_arrow": {"route": "ordinary",
                   "today": {"examined": "UNEXAMINED(0 of 1)", "V3": "PROBE_ONLY", "V6": NH, "F": F_OK,
                             "V4": "PROBE_ONLY", "HEAD": "Ne"},
                   "expected": {"pkm": (1, 0, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                                "V6FULL": "-"}},
    "t_false_arrow": {"route": "refutation",
                      "today": {"HEAD": "False", "shape": RS, "V3": "OPEN(no kernel record)",
                                "V3[probe]": "PROBE_ONLY", "examined": "PARTIAL(2 of 4)", "V6": "MEASURED", "F": UNS,
                                "V4": "PROBE_ONLY"},
                      "expected": {"pkm": (4, 2, 4, 6), "V3FULL": "N/A(refutation)", "V3FULL[probe]": "PROBE_ONLY",
                                   "examined": "4/4", "V6FULL": "-"}},
    "t_partial": {"route": "ordinary",
                  "today": {"V3": "PROBE_ONLY", "examined": "PARTIAL(1 of 2)", "V6": "-", "F": GAVE, "V4": "PROBE_ONLY",
                            "HEAD": "Eq"},
                  "expected": {"pkm": (2, 1, 2, 3), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "2/2",
                               "V6FULL": "-"}},
    "t_after_arrow": {"route": "ordinary",
                      "today": {"examined": "UNEXAMINED(0 of 3)", "V6": NH, "V3": "PROBE_ONLY", "F": GAVE,
                                "V4": "PROBE_ONLY", "HEAD": "Eq"},
                      "expected": {"pkm": (1, 0, 3, 5), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "3/3",
                                   "V6FULL": "-"}},
    "t_r2": {"route": "ordinary",
             "today": {"V3": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 2)", "V4": "WITNESSED", "F": UNS, "V6": NH,
                       "HEAD": "LE.le"},
             "expected": {"pkm": (2, 0, 2, 4), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "2/2",
                          "V4": "WITNESSED", "F": UNS, "V6FULL": "-"}},
    "t_inst": {"route": "ordinary",
               "today": {"examined": "1/1", "V6": "MEASURED", "V3": "PROBE_ONLY", "F": UNS, "V4": "PROBE_ONLY",
                         "HEAD": "LE.le"},
               "expected": {"pkm": (2, 1, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                            "V6FULL": "MEASURED", "same_telescope": True}},
    # K3-3 (Q-A): the Not-form pair; V3[premises] v2 is the old split's, v3 is V3FULL's
    "t_not_contra": {"route": "refutation",
                     "today": {"HEAD": "Not", "shape": NS, "V3": "OPEN(no kernel record)", "V3[probe]": "PROBE_ONLY",
                               "V3[premises]": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 2)", "V6": NH, "F": GAVE,
                               "V4": "PROBE_ONLY"},
                     "expected": {"pkm": (1, 0, 2, 3), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "2/2",
                                  "V6FULL": "-", "V3[premises]": "VACUOUS"}},
    "t_not_sat": {"route": "refutation",
                  "today": {"HEAD": "Not", "shape": NS, "V3": "OPEN(no kernel record)", "V3[probe]": "PROBE_ONLY",
                            "V3[premises]": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 1)", "V6": NH, "F": F_OK,
                            "V4": "PROBE_ONLY"},
                  "expected": {"pkm": (1, 0, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                               "V6FULL": "-", "V3[premises]": "PROBE_ONLY"}},
}

# ---------------------------------------------------------------- K3-3: label v3, registered before RED (bb h-3)
# The reads the label strings below assume for the values section 5 left MEASURED (the block measures them; a
# different measured value changes that column's part of the string, and is reported, never re-registered here).
LABEL_READS = {("t_v6_arrow", "V6FULL"): "FLAG(conclusion provable without hypotheses: omega)",
               ("t_inst", "V6"): "-", ("t_inst", "V6FULL"): "-", ("t_false_arrow", "V6"): "-"}
# The S3b rows (tests/s3b_registry.R) by p/k/n/m (TELE's counts), and the full columns of the one row with p < m
# (t_hidden_stub: HidP unfolds to an arrow; its full TRIV proves `True`). The p = m rows' full columns are their own
# V3 and V6 (sheet v0.4 section 4). t_def is not a theorem: S3 and TELE both refuse it.
S3B_PKNM = {"t_refl": (1, 0, 0, 1), "t_addzero": (1, 0, 0, 1), "t_closed": (0, 0, 0, 0), "t_contra": (3, 2, 2, 3),
            "t_unsat": (2, 1, 1, 2), "t_false": (1, 0, 0, 1), "t_alone": (2, 1, 1, 2), "t_gen": (2, 1, 1, 2),
            "t_real": (2, 1, 1, 2), "t_rare": (2, 1, 1, 2), "t_true_stub": (0, 0, 0, 0),
            "t_hidden_stub": (1, 0, 1, 2), "t_list": (1, 0, 0, 1), "t_notform": (0, 0, 0, 0),
            "t_false_form": (1, 1, 1, 1), "t_fin0": (1, 0, 0, 1), "t_fin_n": (2, 0, 0, 2), "t_rare_w": (2, 1, 1, 2)}
S3B_FULL_P_LT_M = {"t_hidden_stub": ("PROBE_ONLY", "FLAG(conclusion provable without hypotheses: trivial)")}

_NA2 = "V2=NOT_APPLICABLE(no certificate)"
_OPEN_V4 = f"kernel-checked; open: V4=PROBE_ONLY | UNCONDITIONAL | {_NA2}"
_OPEN_V4_UNS = f"kernel-checked; open: V4=PROBE_ONLY | F: {UNS} | UNCONDITIONAL | {_NA2}"
_VAC_HYP = "VACUOUS | hypotheses contradictory (kernel-checked): "
_VAC_V1 = "VACUOUS | conclusion trivially true by its text: V1=VACUOUS[text] | UNCONDITIONAL"
_VAC_V8 = "VACUOUS | statement literally True or False after unfolding: V8=VACUOUS[elab] | UNCONDITIONAL"
LABEL_V3 = {
    # the 19 S3b zoo rows
    "t_refl": _VAC_V1,
    "t_addzero": f"{_OPEN_V4} | flags: V6={NH} | V3=PROBE_ONLY examined {NH}",
    "t_closed": f"{_OPEN_V4} | flags: V6={NH} | V3=PROBE_ONLY examined {NH}",
    "t_contra": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_unsat": f"{_OPEN_V4_UNS} | V3=PROBE_ONLY examined 1/1",
    "t_false": "FALSE (refuted) | F: REFUTED(kernel-checked) | UNCONDITIONAL",
    "t_alone": f"verified, non-vacuous | UNCONDITIONAL | {_NA2} | flags: V6=FLAG(conclusion provable without "
               "hypotheses: omega) | V3=PROBE_ONLY examined 1/1",
    "t_gen": f"verified, non-vacuous | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined 1/1",
    "t_real": f"{_OPEN_V4_UNS} | V3=PROBE_ONLY examined 1/1",
    "t_rare": f"kernel-checked; open: F={GAVE}, V4=PROBE_ONLY | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined 1/1",
    "t_true_stub": _VAC_V8,
    "t_hidden_stub": _VAC_V8,
    "t_list": f"{_OPEN_V4} | flags: V6={NH} | V3=PROBE_ONLY examined {NH}",
    "t_notform": ("kernel-checked; open: V3=OPEN(no kernel record) | UNCONDITIONAL | shape=refutation(Not-form)[elab "
                  f"only] | V3[probe]=PROBE_ONLY | V3[premises]=N/A(no premises) | flags: V6={NH}"),
    "t_false_form": (f"kernel-checked; open: F={GAVE}, V3=OPEN(no kernel record) | UNCONDITIONAL | shape={RS} | "
                     "V3[probe]=VACUOUS | V3FULL[probe]=VACUOUS"),
    "t_fin0": (f"kernel-checked; open: V5=VACUOUS[elab], V4=PROBE_ONLY | F: {UNS} | UNCONDITIONAL | {_NA2} | "
               f"flags: V6={NH} | V3=PROBE_ONLY examined {NH}"),
    "t_fin_n": (f"kernel-checked; open: V5=UNCHECKED[elab](i), V4=PROBE_ONLY | F: {UNS} | UNCONDITIONAL | {_NA2} | "
                f"flags: V6={NH} | V3=PROBE_ONLY examined {NH}"),
    "t_rare_w": f"kernel-checked; open: F={GAVE} | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined 1/1",
    "t_def": "ERROR | ERROR(TELE NOTTHEOREM) | UNCONDITIONAL",
    # the 11 rows of zoo v3
    "t_contra_arrow": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_neg_arrow": (f"kernel-checked; open: F={GAVE}, V3=OPEN(no kernel record) | UNCONDITIONAL | shape={RS} | "
                    "V3[probe]=PROBE_ONLY | V3FULL[probe]=VACUOUS"),
    "t_v6_arrow": (f"{_OPEN_V4} | flags: V6=FLAG(conclusion provable without hypotheses: omega) | V3=PROBE_ONLY "
                   f"examined UNEXAMINED(0 of 1) | V6[split]={NH}"),
    "t_ne_arrow": f"{_OPEN_V4} | V3=PROBE_ONLY examined UNEXAMINED(0 of 1)",
    "t_false_arrow": (f"kernel-checked; open: V3=OPEN(no kernel record) | F: {UNS} | UNCONDITIONAL | shape={RS} | "
                      "V3[probe]=PROBE_ONLY | V3FULL[probe]=PROBE_ONLY"),
    "t_partial": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_after_arrow": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_r2": f"verified, non-vacuous | F: {UNS} | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined UNEXAMINED(0 of 2)",
    "t_inst": f"{_OPEN_V4_UNS} | V3=PROBE_ONLY examined 1/1",
    "t_not_contra": _VAC_HYP + "V3[premises]=VACUOUS | UNCONDITIONAL",
    "t_not_sat": (f"kernel-checked; open: V3=OPEN(no kernel record) | UNCONDITIONAL | shape={NS} | "
                  "V3[probe]=PROBE_ONLY | V3[premises]=PROBE_ONLY"),
}
