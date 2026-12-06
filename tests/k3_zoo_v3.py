"""K-3 zoo v3 (K3_SHEET v0.2 F-4): S3b's 19 rows, unchanged, plus 9 new rows (28 rows; 29 statements with t_r2's
def). Test data only: nothing here runs Lean.

S3b's ZOO (vacuity_probes) and its registry (tests/s3b_registry.py) are not edited: ZOO is pinned by
tests/test_k1_moves.py and the registry is a verbatim, md5-pinned copy of S3b's, which c-5 keeps reproducible.

REG registers each new row twice: `today` is what the probe as it stands should give (old split; examined is the
K3-0 field, derived by the sheet's n rule where the sheet's "today" column is blank), `expected` is what V3FULL (B1)
should give. t_r2's V4 and F are registered on both sides, as neither depends on V3FULL (K3-1 review n-1). The
refutation rows (literal False) are registered field by field at K3-2 (c-6; B1 (ii))."""
from __future__ import annotations

import json
from pathlib import Path

from telperion.kernel.render_ref import r2_witness       # K3-4 (bb n-2): one source, the product function
from telperion.vacuity_probes import ZOO, ZooRow

NH = "N/A(no hypotheses)"
UNS = "UNSEARCHED(no Testable instance)"
# K3-8 (bb g-1..g-4, j-1): the values below written `_M(<key>)` are MEASURED in Lean at the K-3 block
# (arch/k3/block/run_20261205T190244Z, gate af8df98b), read from tests/fixtures/k3_block_190244Z.json by its key
# (each value there names its record file and md5), never typed. Every other value here is a registration or a
# prediction. MEASURED_IN lists them: (row, side, field) -> fixture key; side "LABEL_V3" is the label.
_K3_8 = json.loads((Path(__file__).parent / "fixtures" / "k3_block_190244Z.json").read_text(
    encoding="utf-8"))["values"]


def _M(key: str) -> str:
    return _K3_8[key]["value"]


# K3-10 (bb t-3): the values written `_M10(<key>)` are MEASURED in Lean at the v3 block
# (arch/k3/block/run_20261206T173708Z, gate 733059bc; record files LINES.txt ba34169c and
# records/zoo/t_false_real.json 8cf24e8d), read from tests/fixtures/k3_block_173708Z.json by its key, never typed.
_K3_10 = json.loads((Path(__file__).parent / "fixtures" / "k3_block_173708Z.json").read_text(
    encoding="utf-8"))["values"]


def _M10(key: str) -> str:
    return _K3_10[key]["value"]


MEASURED_IN = {("t_false_arrow", "today", "F"): "t_false_arrow/today F",
               ("t_false_arrow", "LABEL_V3", None): "t_false_arrow/LABEL_V3",
               ("t_inst", "today", "F"): "t_inst/today F",
               ("t_inst", "LABEL_V3", None): "t_inst/LABEL_V3",
               ("t_fin0_after", "expected", "V6FULL"): "t_fin0_after/expected V6FULL",
               ("t_empty_mixed", "today", "V6"): "t_empty_mixed/today V6",
               ("t_empty_mixed", "expected", "V6FULL"): "t_empty_mixed/expected V6FULL",
               # K3-10: these three keys are in the K3-10 fixture (k3_block_173708Z.json, read by _M10); the
               # seven above are in the K3-8 fixture (k3_block_190244Z.json, read by _M)
               ("t_false_real", "today", "F"): "t_false_real/today F",
               ("t_false_real", "expected", "V3FULL[probe]"): "t_false_real/expected V3FULL[probe]",
               ("t_false_real", "LABEL_V3", None): "t_false_real/LABEL_V3"}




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
    # K3-3c (note v0.2; the user's c-Q4-1 ruling): an empty domain, by itself or by the statement's own hypothesis
    ZooRow("t_fin0_after",
           "theorem t_fin0_after : ∀ x : ℕ, 0 < x → ∀ i : Fin 0, (i : ℕ) = x := fun _ _ i => i.elim0"),
    ZooRow("t_isempty_inst", "theorem t_isempty_inst (α : Type) [IsEmpty α] (x y : α) : x = y := isEmptyElim x"),
    ZooRow("t_isempty_hyp",
           "theorem t_isempty_hyp (α : Type) (h : IsEmpty α) (x y : α) : x = y := (h.false x).elim"),
    ZooRow("t_empty_mixed",
           "theorem t_empty_mixed (α : Type) [IsEmpty α] (x : α) (i : Fin 0) : (i : ℕ) = 7 := i.elim0"),
    # K3-9 (bb p-1): sos_ref_x2_plus_1's statement and proof, which built at the K-3 block, renamed; copied by
    # arch/k3/code/K3_9_extract_v0.1.py from examples/sos_refutation/frozen/SOSRefutation.lean lines 12-16 (md5
    # 9301895a15a7088198a2eaf12ee09294, SOSREF_SOURCES), never typed
    ZooRow("t_false_real", ("theorem t_false_real : ∀ x : ℝ, 1 + x ^ 2 = 0 → False := by\n"
                            "  intro x he1\n"
                            "  have s0 : (0:ℝ) ≤ 1 * (x)^2 := by positivity\n"
                            "  have key : (-1:ℝ) = 1 * (x)^2 := by linear_combination (0 - 1) * he1\n"
                            "  linarith")),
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
                                "V3[probe]": "PROBE_ONLY", "examined": "PARTIAL(2 of 4)", "V6": "MEASURED",
                                "F": _M("t_false_arrow/today F"),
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
               "today": {"examined": "1/1", "V6": "MEASURED", "V3": "PROBE_ONLY", "F": _M("t_inst/today F"),
                         "V4": "PROBE_ONLY",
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
    # K3-3c (note v0.2 section 6). "V5" (today) is S3's V5[elab] with the local instances in scope, "V5raw" TELE's
    # V5 line (0-based positions), "V5FULL" its column (1-based). PREDICTED (bb k-2, n-f): V3 and V3FULL PROBE_ONLY
    # on the three IsEmpty rows (their premises are contradictory in the literal sense: a VACUOUS there is a STOP to
    # bb and a question for the user), the hyp readings (t_isempty_hyp's explicit bracket above all), t_fin0_after's
    # V3FULL, and every F.
    "t_fin0_after": {"route": "ordinary",
                     "today": {"V3": "PROBE_ONLY", "examined": "UNEXAMINED(0 of 1)", "V6": NH, "F": UNS,
                               "V4": "PROBE_ONLY", "HEAD": "Eq", "V5": "VACUOUS[elab]"},
                     "expected": {"pkm": (1, 0, 1, 3), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-", "examined": "1/1",
                                  "V6FULL": _M("t_fin0_after/expected V6FULL"),
                                  "V5raw": "DONE self=2 hyp= unknown= skipped=",
                                  "V5FULL": "VACUOUS[elab]", "predicted": ("F", "V3FULL")}},
    "t_isempty_inst": {"route": "ordinary",
                       "today": {"V3": "PROBE_ONLY", "examined": "1/1", "V6": "-", "F": UNS, "V4": "PROBE_ONLY",
                                 "HEAD": "Eq", "V5": "VACUOUS[elab]"},
                       "expected": {"pkm": (4, 1, 1, 4), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-",
                                    "examined": "1/1", "V6FULL": "-",
                                    "V5raw": "DONE self= hyp=2:1,3:1 unknown= skipped=0",
                                    "V5FULL": "EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4)",
                                    "predicted": ("F", "V3", "V3FULL", "V5raw")}},
    "t_isempty_hyp": {"route": "ordinary",
                      "today": {"V3": "PROBE_ONLY", "examined": "1/1", "V6": "-", "F": UNS, "V4": "PROBE_ONLY",
                                "HEAD": "Eq", "V5": "VACUOUS[elab]"},
                      "expected": {"pkm": (4, 1, 1, 4), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-",
                                   "examined": "1/1", "V6FULL": "-",
                                   "V5raw": "DONE self= hyp=2:1,3:1 unknown= skipped=0",
                                   "V5FULL": "EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4)",
                                   "predicted": ("F", "V3", "V3FULL", "V5raw", "V5")}},
    "t_empty_mixed": {"route": "ordinary",
                      "today": {"V3": "PROBE_ONLY", "examined": "1/1", "V6": _M("t_empty_mixed/today V6"),
                                "F": UNS, "V4": "PROBE_ONLY",
                                "HEAD": "Eq", "V5": "VACUOUS[elab]"},
                      "expected": {"pkm": (4, 1, 1, 4), "V3FULL": "PROBE_ONLY", "V3FULL[probe]": "-",
                                   "examined": "1/1", "V6FULL": _M("t_empty_mixed/expected V6FULL"),
                                   "V5raw": "DONE self=3 hyp=2:1 unknown= skipped=0",
                                   "V5FULL": "VACUOUS[elab]", "predicted": ("F", "V3", "V3FULL", "V5raw")}},
    # K3-9 (note v0.1 1.2; bb p-1, Q-1, Q-2): h-6's row. The telescope is sos_ref_x2_plus_1's (LINES.txt line 62,
    # L6c PASS); HEAD, shape, V3, V3[probe], V6, V4 as t_neg_arrow (L9 PASS). K3-10 (bb t-3): F, V3FULL[probe] and
    # the label are MEASURED in Lean at the v3 block (run_20261206T173708Z, gate 733059bc), read from the K3-10
    # fixture; h-6 CLOSED there. No field of this row is predicted now.
    "t_false_real": {"route": "refutation",
                     "today": {"HEAD": "False", "shape": RS, "V3": "OPEN(no kernel record)", "V3[probe]": "PROBE_ONLY",
                               "examined": "UNEXAMINED(0 of 1)", "V6": NH, "F": _M10("t_false_real/today F"),
                               "V4": "PROBE_ONLY"},
                     "expected": {"pkm": (1, 0, 1, 2), "V3FULL": "N/A(refutation)",
                                  "V3FULL[probe]": _M10("t_false_real/expected V3FULL[probe]"),
                                  "examined": "1/1", "V6FULL": "-", "V5FULL": "PASS[elab]"}},
}
# K3-9: V3FULL[probe] on t_false_real is "PROBE_ONLY or VACUOUS" (c-6's precedent, sos_ref_x2_plus_1); REG holds the
# first, h-6's value. A block runner reads this as a bound only (bb p-2): a reading outside it is a DISCREPANCY.
# K3-10: the v3 block read PROBE_ONLY (kept, bb Q-1).
EITHER = {"t_false_real": {"V3FULL[probe]": ("PROBE_ONLY", "VACUOUS")}}
# K3-3c: the 11 earlier zoo v3 rows have no empty or unknown binder: TELE's V5 reads PASS[elab] there
for _n in ("t_contra_arrow", "t_neg_arrow", "t_v6_arrow", "t_ne_arrow", "t_false_arrow", "t_partial", "t_after_arrow",
           "t_r2", "t_inst", "t_not_contra", "t_not_sat"):
    REG[_n]["expected"]["V5FULL"] = "PASS[elab]"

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
# K3-3c (bb k-1): TELE's V5 column on the S3b rows where it differs from S3's V5[elab] (positions, not names; Fin 0 by
# itself). Every other S3b row reads its own V5[elab].
S3B_V5FULL = {"t_fin0": "VACUOUS[elab]", "t_fin_n": "UNCHECKED[elab](binder 2 of 2)"}

_NA2 = "V2=NOT_APPLICABLE(no certificate)"
_OPEN_V4 = f"kernel-checked; open: V4=PROBE_ONLY | UNCONDITIONAL | {_NA2}"
_OPEN_V4_UNS = f"kernel-checked; open: V4=PROBE_ONLY | F: {UNS} | UNCONDITIONAL | {_NA2}"
_VAC_HYP = "VACUOUS | hypotheses contradictory (kernel-checked): "
_VAC_V1 = "VACUOUS | conclusion trivially true by its text: V1=VACUOUS[text] | UNCONDITIONAL"
_VAC_V8 = "VACUOUS | statement literally True or False after unfolding: V8=VACUOUS[elab] | UNCONDITIONAL"
_VAC_V5 = "VACUOUS | a binder's type is empty by itself: V5=VACUOUS[elab] | UNCONDITIONAL"
_NOTE = ("note: {b} of 4 {v} empty only under the statement's own hypothesis (an instance from binder 2); not marked "
         "vacuous by that binder")
# K3-9: t_false_real's label up to its V3FULL[probe] reading (EITHER)
_FR = (f"kernel-checked; open: V3=OPEN(no kernel record) | F: {UNS} | UNCONDITIONAL | shape={RS} | "
       "V3[probe]=PROBE_ONLY | V3FULL[probe]=")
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
    "t_fin0": _VAC_V5,                                                           # K3-3c: changed (k-1)
    "t_fin_n": (f"kernel-checked; open: V5=UNCHECKED[elab](binder 2 of 2), V4=PROBE_ONLY | F: {UNS} | UNCONDITIONAL "
                f"| {_NA2} | flags: V6={NH} | V3=PROBE_ONLY examined {NH}"),               # K3-3c: changed (k-1)
    "t_rare_w": f"kernel-checked; open: F={GAVE} | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined 1/1",
    "t_def": "ERROR | ERROR(TELE NOTTHEOREM) | UNCONDITIONAL",
    # the 11 rows of zoo v3
    "t_contra_arrow": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_neg_arrow": (f"kernel-checked; open: F={GAVE}, V3=OPEN(no kernel record) | UNCONDITIONAL | shape={RS} | "
                    "V3[probe]=PROBE_ONLY | V3FULL[probe]=VACUOUS"),
    "t_v6_arrow": (f"{_OPEN_V4} | flags: V6=FLAG(conclusion provable without hypotheses: omega) | V3=PROBE_ONLY "
                   f"examined UNEXAMINED(0 of 1) | V6[split]={NH}"),
    "t_ne_arrow": f"{_OPEN_V4} | V3=PROBE_ONLY examined UNEXAMINED(0 of 1)",
    "t_false_arrow": _M("t_false_arrow/LABEL_V3"),        # K3-8 g-1: measured FALSE (refuted); h-6 for the old string
    "t_partial": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_after_arrow": _VAC_HYP + "V3FULL=VACUOUS | UNCONDITIONAL",
    "t_r2": f"verified, non-vacuous | F: {UNS} | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined UNEXAMINED(0 of 2)",
    "t_inst": _M("t_inst/LABEL_V3"),                      # K3-8 g-2: measured, F NOT_REFUTED
    "t_not_contra": _VAC_HYP + "V3[premises]=VACUOUS | UNCONDITIONAL",
    "t_not_sat": (f"kernel-checked; open: V3=OPEN(no kernel record) | UNCONDITIONAL | shape={NS} | "
                  "V3[probe]=PROBE_ONLY | V3[premises]=PROBE_ONLY"),
    # K3-3c (note v0.2 section 6): an empty domain
    "t_fin0_after": _VAC_V5,
    "t_isempty_inst": ("kernel-checked; open: V5=EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4), V4=PROBE_ONLY | "
                       f"F: {UNS} | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined 1/1 | "
                       + _NOTE.format(b="binders 3, 4", v="are")),
    "t_isempty_hyp": ("kernel-checked; open: V5=EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4), V4=PROBE_ONLY | "
                      f"F: {UNS} | UNCONDITIONAL | {_NA2} | V3=PROBE_ONLY examined 1/1 | "
                      + _NOTE.format(b="binders 3, 4", v="are")),
    "t_empty_mixed": _VAC_V5 + " | " + _NOTE.format(b="binder 3", v="is"),
    # K3-10: measured, string A; h-6 CLOSED (with V3FULL[probe] VACUOUS it would have been _FR + "VACUOUS", B)
    "t_false_real": _M10("t_false_real/LABEL_V3"),
}
# the note each K3-3c row's V5 column carries (telescope.full_columns' V5_note)
REG["t_isempty_inst"]["expected"]["V5note"] = _NOTE.format(b="binders 3, 4", v="are")
REG["t_isempty_hyp"]["expected"]["V5note"] = _NOTE.format(b="binders 3, 4", v="are")
REG["t_empty_mixed"]["expected"]["V5note"] = _NOTE.format(b="binder 3", v="is")
