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
)

ZOO_V3 = ZOO + NEW_ROWS

RS = "refutation(False-form)[elab only]"          # no emitter is named for a zoo row

# K3-2 (sheet v0.4 section 5; bb's B1 ruling f3e86a7b): `expected` gains pkm (TELE's p/k/n/m), V3FULL, V3FULL[probe],
# examined (= examined[full]) and V6FULL; "MEASURED" means recorded by the block, not registered. `same_telescope`
# marks p = m (section 4: V3FULL must equal V3, V6FULL must equal V6).
REG = {
    "t_contra_arrow": {"route": "ordinary",
                       "today": {"V3": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 2)", "V6": NH},
                       "expected": {"pkm": (1, 0, 2, 3), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "2/2",
                                    "V6FULL": "-"}},
    "t_neg_arrow": {"route": "refutation",
                    "today": {"HEAD": "False", "shape": RS, "V3": "OPEN(no kernel record)", "V3[probe]": "PROBE_ONLY",
                              "examined": "UNEXAMINED(0 of 2)", "V6": NH},
                    "expected": {"pkm": (1, 0, 2, 3), "V3FULL": "N/A(refutation)", "V3FULL[probe]": "VACUOUS",
                                 "examined": "2/2", "V6FULL": "-"}},
    "t_v6_arrow": {"route": "ordinary",
                   "today": {"examined": "UNEXAMINED(0 of 1)", "V6": NH},
                   "expected": {"pkm": (1, 0, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                                "V6": "FLAG", "V6FULL": "FLAG"}},
    "t_ne_arrow": {"route": "ordinary",
                   "today": {"examined": "UNEXAMINED(0 of 1)"},
                   "expected": {"pkm": (1, 0, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                                "V6FULL": "-"}},
    "t_false_arrow": {"route": "refutation",
                      "today": {"HEAD": "False", "shape": RS, "V3": "OPEN(no kernel record)",
                                "V3[probe]": "PROBE_ONLY", "examined": "PARTIAL(2 of 4)", "V6": "MEASURED"},
                      "expected": {"pkm": (4, 2, 4, 6), "V3FULL": "N/A(refutation)", "V3FULL[probe]": "PROBE_ONLY",
                                   "examined": "4/4", "V6FULL": "-"}},
    "t_partial": {"route": "ordinary",
                  "today": {"V3": "PROBE_ONLY", "examined": "PARTIAL(1 of 2)", "V6": "-"},
                  "expected": {"pkm": (2, 1, 2, 3), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "2/2",
                               "V6FULL": "-"}},
    "t_after_arrow": {"route": "ordinary",
                      "today": {"examined": "UNEXAMINED(0 of 3)", "V6": NH},
                      "expected": {"pkm": (1, 0, 3, 5), "V3FULL": "VACUOUS", "V3FULL[probe]": "-", "examined": "3/3",
                                   "V6FULL": "-"}},
    "t_r2": {"route": "ordinary",
             "today": {"V3": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 2)", "V4": "WITNESSED", "F": UNS, "V6": NH},
             "expected": {"pkm": (2, 0, 2, 4), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "2/2",
                          "V4": "WITNESSED", "F": UNS, "V6FULL": "-"}},
    "t_inst": {"route": "ordinary",
               "today": {"examined": "1/1", "V6": "MEASURED"},
               "expected": {"pkm": (2, 1, 1, 2), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                            "V6FULL": "MEASURED", "same_telescope": True}},
}
