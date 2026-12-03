"""S3b zoo v2 registration (VACUITY_S3B_SHEET v0.3 §4), shared by tests/test_vacuity_probes.py (the lean-marked zoo)
and tests/test_vacuity_s3b.py (the byte-for-byte label test).

R is copied VERBATIM from s3/s3b/register_labels_v4.py (md5 ad7865acf08144efedab22961aba692f; bb ruling
2da1831b: RAW probe values, every gating column derived by the battery): name -> (lean, HEAD,
PREMISES, F, V3, V4, V1elab, V6, verdict, V5elab, V8elab), the RAW probe values. LABELS_V4 is s3/s3b/labels_v4.txt
VERBATIM (sheet v0.4); its md5 is pinned (LABELS_V4_MD5) by a test. The either-or rows (sheet §4) register their FIRST branch here; OTHER_BRANCH lists
the alternatives the sheet allows, each with the condition that must still hold.
"""
F_OK = "NOT_REFUTED[plausible, seed=271828]"
UNS = "UNSEARCHED(no Testable instance)"
GAVE = "inconclusive(plausible gave up after 200: too few generated values satisfied the statement's decidable hypotheses)"
NH = "N/A(no hypotheses)"
R = {
 "t_refl":   ("theorem t_refl (x : ℕ) : x = x := rfl", "Eq", 1, F_OK, "PROBE_ONLY", "PROBE_ONLY", "FLAG(sides defeq at instances)", NH, "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_addzero":("theorem t_addzero (a : ℕ) : a + 0 = a := Nat.add_zero a", "Eq", 1, F_OK, "PROBE_ONLY", "PROBE_ONLY", "FLAG(sides defeq at instances)", NH, "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_closed": ("theorem t_closed : (2 : ℕ) + 2 = 4 := rfl", "Eq", 0, F_OK, "PROBE_ONLY", "PROBE_ONLY", "CLOSED[elab]", NH, "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_contra": ("theorem t_contra (x : ℤ) (h1 : x < 0) (h2 : 0 < x) : x = 7 := by omega", "Eq", 3, GAVE, "VACUOUS", "PROBE_ONLY", "PASS[elab]", "-", "VACUOUS", "PASS[elab]", "PASS[elab]"),
 "t_unsat":  ("theorem t_unsat (x : ℝ) (h : x * x < 0) : x = 1 := by nlinarith [mul_self_nonneg x]", "Eq", 2, UNS, "PROBE_ONLY", "PROBE_ONLY", "PASS[elab]", "-", "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_false":  ("theorem t_false : ∀ n : ℕ, n < 5 := sorry", "LT.lt", 1, "REFUTED(kernel-checked)", "PROBE_ONLY", "PROBE_ONLY", "N/A", NH, "REFUTED", "PASS[elab]", "PASS[elab]"),
 "t_alone":  ("theorem t_alone (x : ℕ) (h : 3 < x) : 0 ≤ x := Nat.zero_le x", "LE.le", 2, F_OK, "PROBE_ONLY", "WITNESSED", "N/A", "FLAG(conclusion provable without hypotheses: omega)", "WITNESSED", "PASS[elab]", "PASS[elab]"),
 "t_gen":    ("theorem t_gen (x : ℕ) (h : 3 < x) : 4 ≤ x := h", "LE.le", 2, F_OK, "PROBE_ONLY", "WITNESSED", "N/A", "-", "WITNESSED", "PASS[elab]", "PASS[elab]"),
 "t_real":   ("theorem t_real (x : ℝ) (h : 0 < x) : 0 < x * x := by positivity", "LT.lt", 2, UNS, "PROBE_ONLY", "PROBE_ONLY", "N/A", "-", "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_rare":   ("theorem t_rare (n : ℕ) (h : n = 123456789) : n % 2 = 1 := by subst h; norm_num", "Eq", 2, GAVE, "PROBE_ONLY", "PROBE_ONLY", "PASS[elab]", "-", "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_true_stub": ("def StubP : Prop := True\ntheorem t_true_stub : StubP := trivial", "True", 0, F_OK, "PROBE_ONLY", "PROBE_ONLY", "N/A", NH, "PROBE_ONLY", "PASS[elab]", "VACUOUS[elab]"),
 "t_hidden_stub": ("def HidP (n : ℕ) : Prop := 0 ≤ n → True\ntheorem t_hidden_stub : ∀ n, HidP n := fun _ _ => trivial", "True", 1, F_OK, "PROBE_ONLY", "PROBE_ONLY", "N/A", NH, "PROBE_ONLY", "PASS[elab]", "VACUOUS[elab]"),
 "t_list":   ("theorem t_list (l : List ℕ) : l.length ≤ l.length + 1 := Nat.le_succ _", "LE.le", 1, F_OK, "PROBE_ONLY", "PROBE_ONLY", "N/A", NH, "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_notform":("theorem t_notform : ¬ ((2 : ℕ) + 2 = 5) := by decide", "Not", 0, F_OK, "PROBE_ONLY", "PROBE_ONLY", "N/A", NH, "PROBE_ONLY", "PASS[elab]", "PASS[elab]"),
 "t_false_form": ("theorem t_false_form (h : (1 : ℕ) = 2) : False := absurd h (by decide)", "False", 1, GAVE, "VACUOUS", "PROBE_ONLY", "N/A", "-", "VACUOUS", "PASS[elab]", "PASS[elab]"),
}
R["t_fin0"]=("theorem t_fin0 (i : Fin 0) : (i : ℕ) = 7 := i.elim0","Eq",1,UNS,"PROBE_ONLY","PROBE_ONLY","PASS[elab]",NH,"PROBE_ONLY","VACUOUS[elab]","PASS[elab]")
R["t_fin_n"]=("theorem t_fin_n (n : ℕ) (i : Fin n) : (i : ℕ) < n := i.isLt","LT.lt",2,UNS,"PROBE_ONLY","PROBE_ONLY","N/A",NH,"PROBE_ONLY","UNCHECKED[elab](i)","PASS[elab]")
R["t_rare_w"]=("theorem t_rare_w (n : ℕ) (h : n = 123456789) : n % 2 = 1 := by subst h; norm_num","Eq",2,GAVE,"PROBE_ONLY","WITNESSED","PASS[elab]","-","WITNESSED","PASS[elab]","PASS[elab]")
V3P={}   # the premise probe reads the false probe on the premises; PREMISES 0 -> N/A by derive_v3_premises

LABELS_V4_MD5 = "0617c0b4d7202fda85b828af53861346"
LABELS_V4 = (
    't_refl | HEAD Eq | PREMISES 1 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] VACUOUS[text]\n',
    '   LABEL: kernel-checked; open: V1=VACUOUS[text], V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=FLAG(sides defeq at instances)\n',
    't_addzero | HEAD Eq | PREMISES 1 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=FLAG(sides defeq at instances)\n',
    't_closed | HEAD Eq | PREMISES 0 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=CLOSED[elab]\n',
    't_contra | HEAD Eq | PREMISES 3 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    "   LABEL: kernel-checked; open: F=inconclusive(plausible gave up after 200: too few generated values satisfied the statement's decidable hypotheses), V3=VACUOUS, V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | V1[elab]=PASS[elab]\n",
    't_unsat | HEAD Eq | PREMISES 2 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V4=PROBE_ONLY | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | V1[elab]=PASS[elab]\n',
    't_false | HEAD LT.lt | PREMISES 1 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: FALSE (refuted) | F: REFUTED(kernel-checked) | UNCONDITIONAL | V1[elab]=N/A\n',
    't_alone | HEAD LE.le | PREMISES 2 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: verified, non-vacuous | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=FLAG(conclusion provable without hypotheses: omega) | V1[elab]=N/A\n',
    't_gen | HEAD LE.le | PREMISES 2 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: verified, non-vacuous | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | V1[elab]=N/A\n',
    't_real | HEAD LT.lt | PREMISES 2 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V4=PROBE_ONLY | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | V1[elab]=N/A\n',
    't_rare | HEAD Eq | PREMISES 2 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    "   LABEL: kernel-checked; open: F=inconclusive(plausible gave up after 200: too few generated values satisfied the statement's decidable hypotheses), V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | V1[elab]=PASS[elab]\n",
    't_true_stub | HEAD True | PREMISES 0 | shape ordinary | V5[text] PASS[text] | V8[text] VACUOUS[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V8=VACUOUS[elab], V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=N/A\n',
    't_hidden_stub | HEAD True | PREMISES 1 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V8=VACUOUS[elab], V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=N/A\n',
    't_list | HEAD LE.le | PREMISES 1 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V4=PROBE_ONLY | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=N/A\n',
    't_notform | HEAD Not | PREMISES 0 | shape refutation(Not-form)[elab only] | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V3=OPEN(no kernel record) | UNCONDITIONAL | shape=refutation(Not-form)[elab only] | V3[probe]=PROBE_ONLY | V3[premises]=N/A(no premises) | flags: V6=N/A(no hypotheses) | V1[elab]=N/A\n',
    't_false_form | HEAD False | PREMISES 1 | shape refutation(False-form)[elab only] | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    "   LABEL: kernel-checked; open: F=inconclusive(plausible gave up after 200: too few generated values satisfied the statement's decidable hypotheses), V3=OPEN(no kernel record) | UNCONDITIONAL | shape=refutation(False-form)[elab only] | V3[probe]=VACUOUS | V1[elab]=N/A\n",
    't_fin0 | HEAD Eq | PREMISES 1 | shape ordinary | V5[text] VACUOUS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V5=VACUOUS[elab], V4=PROBE_ONLY | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=PASS[elab]\n',
    't_fin_n | HEAD LT.lt | PREMISES 2 | shape ordinary | V5[text] UNCHECKED[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    '   LABEL: kernel-checked; open: V5=UNCHECKED[elab](i), V4=PROBE_ONLY | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: V6=N/A(no hypotheses) | V1[elab]=N/A\n',
    't_rare_w | HEAD Eq | PREMISES 2 | shape ordinary | V5[text] PASS[text] | V8[text] UNCHECKED[text] | V1[text] PASS[text]\n',
    "   LABEL: kernel-checked; open: F=inconclusive(plausible gave up after 200: too few generated values satisfied the statement's decidable hypotheses) | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | V1[elab]=PASS[elab]\n",
)
LABELS_V4_TEXT = "".join(LABELS_V4)

# The sheet's either-or registrations (§4): row -> list of (column overrides, what must still hold).
T_FALSE_FORM_SECOND = ("kernel-checked; open: V3=OPEN(no kernel record) | UNCONDITIONAL | "
                       "shape=refutation(False-form)[elab only] | V3[probe]=VACUOUS | V1[elab]=N/A")   # sheet v0.4 §4, bb N-6
OTHER_BRANCH = {      # row -> [(column overrides, the open column that must still hold, the exact label or None)]
    "t_fin0": [({"F": GAVE}, "V5=VACUOUS[elab]", None),
               ({"V3": "VACUOUS", "verdict": "VACUOUS"}, "V5=VACUOUS[elab]", None),
               ({"F": GAVE, "V3": "VACUOUS", "verdict": "VACUOUS"}, "V5=VACUOUS[elab]", None)],
    "t_fin_n": [({"F": GAVE}, "V5=UNCHECKED[elab](i)", None)],
    "t_false_form": [({"F": F_OK}, "V3=OPEN(no kernel record)", T_FALSE_FORM_SECOND)],
}
WITNESS = {"t_alone": "⟨4, by norm_num, trivial⟩", "t_gen": "⟨4, by norm_num, trivial⟩",
           "t_rare_w": "⟨123456789, rfl, trivial⟩"}
