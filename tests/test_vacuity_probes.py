"""Vacuity S3a (run sheet VACUITY_S3_SHEET v0.2 §2): the Lean-side probe columns read from ONE replay callback.

The unit tests run over synthetic callback lines (tag stripped), as tests/test_negation_probe.py does: every row of
the sheet's §2a table, the classify() cross-check with its named exemptions (bb S-d) and a planted disagreement, F+,
V1[elab] (never the word VACUOUS, bb H-2), V6, and the rendered callback's text. No Lean runs here.

The §4 zoo tests at the end are marked `lean`: they skip without --lean-block and run only inside the OKed block, on
the zoo modules B3 compiled (TELPERION_S3_ZOO_LIB) against the block's env (TELPERION_LEAN_ENV, with its trusted
manifest in TELPERION_TRUSTED_MANIFEST). Their registered expectations are quoted verbatim from the sheet.
"""
from __future__ import annotations

import os

import pytest

from telperion import vacuity_probes as vp
from telperion.checks import negation_probe
from telperion.checks.lean_replay import ReplayResult
from telperion.checks.negation_probe import ProbeResult, ProbeSpec
from telperion.vacuity_battery import Row, label

F_OK = "NOT_REFUTED[plausible, seed=271828]"
NO_FALSE = "FALSE FAILED linarith failed"
W_OK = ["WITNESS PROVED axioms=[propext]", "REDUCED PROVED axioms=[propext]", "ALLOW OK"]


def lines(false=NO_FALSE, neg="NEGATION SUCCESS", witness=(), fplus=None, elab="ELAB PASS", triv="TRIV NONE",
          premises="PREMISES 1"):
    out = [premises, false, neg, *witness, fplus, elab, triv]
    return [ln for ln in out if ln is not None]


def cols(ls, witness=False):
    return vp.columns(ls, witness)


# ---------------------------------------------------------------- §2a: V3 from the FALSE line

def test_false_proved_clean_is_vacuous():
    c = cols(lines(false="FALSE PROVED axioms=[propext, Classical.choice]"))
    assert c.V3 == "VACUOUS" and c.verdict == "VACUOUS" and c.discrepancy is None


def test_H3_false_proved_unclean_is_inconclusive_and_named():
    c = cols(lines(false="FALSE PROVED axioms=[propext, sorryAx, Foo.ax]"))
    assert c.V3 == "inconclusive(False proved with unclean axioms: sorryAx, Foo.ax)"
    assert c.V3 != "PROBE_ONLY" and c.verdict == "PROBE_ONLY" and c.discrepancy is None
    assert vp.EXEMPT_UNCLEAN_FALSE in c.exemptions


def test_false_proved_without_axiom_list_is_inconclusive():
    c = cols(lines(false="FALSE PROVED"))
    assert c.V3 == "inconclusive(False proved with unclean axioms: no readable axiom list)"
    assert c.discrepancy is None


def test_false_incomplete_is_probe_only_with_the_probes_note():
    c = cols(lines(false="FALSE INCOMPLETE goals=1 mvars=false sorry=false"))
    assert c.V3 == "PROBE_ONLY"
    assert any("left goals, metavariables or sorry" in n for n in c.notes)
    assert c.discrepancy is None


def test_false_failed_non_runtime_is_probe_only():
    c = cols(lines(false="FALSE FAILED linarith failed to find a contradiction"))
    assert c.V3 == "PROBE_ONLY" and c.verdict == "PROBE_ONLY" and c.discrepancy is None


@pytest.mark.parametrize("ln", ["FALSE TIMEOUT (deterministic) timeout at `whnf`", "FALSE RUNTIME maximum recursion "
                                "depth has been reached"])
def test_false_timeout_and_runtime_are_inconclusive(ln):
    c = cols(lines(false=ln))
    assert c.V3 == "inconclusive"
    assert c.verdict == "PROBE_ONLY" and c.discrepancy is None
    assert vp.EXEMPT_INCONCLUSIVE in c.exemptions


ERROR_CASES = {
    "no FALSE line": [ln for ln in lines() if not ln.startswith("FALSE")],
    "duplicated FALSE line": lines() + [NO_FALSE],
    "unknown FALSE status": lines(false="FALSE MAYBE x"),
    "no NEGATION line": [ln for ln in lines() if not ln.startswith("NEGATION")],
    "duplicated NEGATION line": lines() + ["NEGATION SUCCESS"],
    "unknown NEGATION status": lines(neg="NEGATION PERHAPS"),
    "MISSING": ["MISSING"],
    "NOTTHEOREM": ["NOTTHEOREM def"],
    "UNFOLD_EXHAUSTED": ["UNFOLD_EXHAUSTED"],
    "RUNTIME beside another FALSE line": lines() + ["FALSE RUNTIME maximum recursion depth"],
}


@pytest.mark.parametrize("case", list(ERROR_CASES))
def test_protocol_errors_make_every_lean_column_error(case):
    c = cols(ERROR_CASES[case])
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6) == ("ERROR",) * 5, case
    assert c.verdict == "ERROR" and c.discrepancy is None, (case, c)
    assert c.detail


@pytest.mark.parametrize("status,detail", [("FAILED", "the untrusted module M declares the axiom M.bad; refusing"),
                                           ("FAILED", "module M has no .olean in the search path (build it first)"),
                                           ("ERROR", "lean exited 1: boom"),
                                           ("ERROR", "the callback failed: maximum recursion depth")])
def test_replay_failed_or_error_makes_every_lean_column_error(status, detail):
    c = vp.columns_from_replay(ReplayResult(status, detail), ProbeSpec("M", "t"))
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6) == ("ERROR",) * 5
    assert c.verdict == "ERROR" and c.discrepancy is None and c.detail


def test_replay_ok_reads_the_callback_lines_and_binds_the_olean():
    r = ReplayResult("OK", "modules=[M] constants=1 declared=[] axioms=[]", lines(), olean_sha256="ab" * 32,
                     olean_closure=[["M", "olean", "cd" * 32]], axioms=[])
    c = vp.columns_from_replay(r, ProbeSpec("M", "t"))
    assert c.F == F_OK and c.V3 == "PROBE_ONLY" and c.olean_sha256 == "ab" * 32


# ---------------------------------------------------------------- §2a: F from the NEGATION line, F+ (§2b)

def test_negation_success_is_not_refuted_with_its_method():
    assert cols(lines()).F == F_OK


@pytest.mark.parametrize("fplus,want", [
    ("FPLUS PROVED axioms=[propext]", "REFUTED(kernel-checked)"),
    ("FPLUS PROVED axioms=[]", "REFUTED(kernel-checked)"),
    ("FPLUS PROVED axioms=[sorryAx]",
     "REFUTED(evaluated; kernel check failed: probe 'fplus' used non-standard axioms ['sorryAx']; not counted)"),
    ("FPLUS FAILED F+: `first | decide | norm_num` does not close the negated conclusion ¬ 5 < 5",
     "REFUTED(evaluated; kernel check failed: F+: `first | decide | norm_num` does not close the negated conclusion "
     "¬ 5 < 5)"),
    ("FPLUS INCOMPLETE mvars=true sorry=false",
     "REFUTED(evaluated; kernel check failed: the proof left metavariables or sorry (mvars=true sorry=false))"),
    ("FPLUS TIMEOUT (deterministic) timeout",
     "REFUTED(evaluated; kernel check failed: timed out at maxHeartbeats 200000)"),
    ("FPLUS RUNTIME maximum recursion depth",
     "REFUTED(evaluated; kernel check failed: runtime exception: maximum recursion depth)"),
    (None, "REFUTED(evaluated; kernel check failed: no FPLUS result line)"),
])
def test_negation_failure_then_fplus(fplus, want):
    c = cols(lines(neg="NEGATION FAILURE n := 5", fplus=fplus))
    assert c.F == want
    assert c.verdict == "REFUTED" and c.discrepancy is None


def test_fplus_failure_reason_is_cut_at_300_chars():
    c = cols(lines(neg="NEGATION FAILURE n := 5", fplus="FPLUS FAILED " + "x" * 1000))
    assert c.F == "REFUTED(evaluated; kernel check failed: " + "x" * 300 + ")"


def test_fplus_without_a_negation_failure_is_a_protocol_error():
    c = cols(lines(fplus="FPLUS PROVED axioms=[]"))
    assert c.F == "ERROR" and c.V3 == "ERROR"
    assert c.discrepancy is not None          # classify sees nothing wrong: an S3 protocol fault is about S3 itself


def test_duplicated_fplus_is_a_protocol_error():
    c = cols(lines(neg="NEGATION FAILURE n := 5", fplus="FPLUS PROVED axioms=[]") + ["FPLUS FAILED x"])
    assert c.F == "ERROR"


def test_no_testable_is_the_one_non_gating_unsearched_text():
    c = cols(lines(neg="NEGATION NO_TESTABLE"))
    assert c.F == "UNSEARCHED(no Testable instance)" and c.discrepancy is None


def test_Q1_gaveup_is_inconclusive_with_n_and_the_reason():
    c = cols(lines(neg="NEGATION GAVEUP 200"))
    assert c.F == f"inconclusive(plausible gave up after 200: {vp.GAVEUP_REASON})"
    assert c.verdict == "PROBE_ONLY" and c.discrepancy is None and vp.EXEMPT_INCONCLUSIVE in c.exemptions


def test_H4_unavailable_is_inconclusive_never_unsearched():
    c = cols(lines(neg="NEGATION UNAVAILABLE failed to compile definition, consider marking it as 'noncomputable'"))
    assert c.F == ("inconclusive(not evaluable on replay: failed to compile definition, consider marking it as "
                   "'noncomputable')")
    assert "UNSEARCHED" not in c.F
    assert c.verdict == "PROBE_ONLY" and c.discrepancy is None and vp.EXEMPT_INCONCLUSIVE in c.exemptions


@pytest.mark.parametrize("ln", ["NEGATION TIMEOUT (deterministic) timeout", "NEGATION RUNTIME maximum recursion"])
def test_negation_timeout_and_runtime_are_inconclusive(ln):
    c = cols(lines(neg=ln))
    assert c.F == "inconclusive" and c.verdict == "PROBE_ONLY" and c.discrepancy is None


@pytest.mark.parametrize("neg", ["NEGATION GAVEUP 200", "NEGATION UNAVAILABLE x", "NEGATION TIMEOUT t",
                                 "NEGATION RUNTIME r"])
def test_inconclusive_f_blocks_the_label(neg):
    c = cols(lines(neg=neg, witness=W_OK), witness=True)
    out = label(Row("t", F=c.F, V1="PASS[text]", V2="NOT_APPLICABLE(no certificate)", V3=c.V3, V4=c.V4,
                    V5="PASS[text]", V8="PASS[text]", V9="UNCONDITIONAL"))
    assert out.startswith("kernel-checked; open: F=inconclusive"), out


# ---------------------------------------------------------------- §2a: V4 from the WITNESS / REDUCED / ALLOW lines

def test_witness_reduced_allow_all_clean_is_witnessed():
    c = cols(lines(witness=W_OK), witness=True)
    assert c.V4 == "WITNESSED" and c.verdict == "WITNESSED" and c.discrepancy is None


def test_witness_failed_is_error_by_the_probes_rule():
    c = cols(lines(witness=["WITNESS FAILED type mismatch"]), witness=True)
    assert c.V4 == "ERROR" and c.verdict == "ERROR" and c.discrepancy is None
    assert c.V3 == "PROBE_ONLY" and c.F == F_OK         # only V4 is ERROR here


OTHER_WITNESS = {
    "witness incomplete": ["WITNESS INCOMPLETE mvars=true sorry=false"],
    "witness timeout": ["WITNESS TIMEOUT t"],
    "witness unclean axioms": ["WITNESS PROVED axioms=[sorryAx]", "REDUCED PROVED axioms=[]", "ALLOW OK"],
    "reduced failed": ["WITNESS PROVED axioms=[]", "REDUCED FAILED type mismatch", "ALLOW OK"],
    "no reduced line": ["WITNESS PROVED axioms=[]", "ALLOW OK"],
    "allow outside": ["WITNESS PROVED axioms=[]", "REDUCED PROVED axioms=[]", "ALLOW OUTSIDE the conclusion `P`"],
    "no allow line": ["WITNESS PROVED axioms=[]", "REDUCED PROVED axioms=[]"],
}


@pytest.mark.parametrize("case", list(OTHER_WITNESS))
def test_any_other_witness_outcome_is_probe_only(case):
    c = cols(lines(witness=OTHER_WITNESS[case]), witness=True)
    assert c.V4 == "PROBE_ONLY" and c.verdict == "PROBE_ONLY" and c.discrepancy is None, case
    assert c.notes, case                                 # the probe's note is kept


def test_no_witness_supplied_is_probe_only():
    c = cols(lines())
    assert c.V4 == "PROBE_ONLY" and any("no witness" in n for n in c.notes)


def test_witness_noantecedent_is_na_from_the_probe():
    c = cols(lines(witness=["WITNESS NOANTECEDENT"]), witness=True)
    assert c.V4 == "N/A(no Prop antecedents)" and c.discrepancy is None
    out = label(Row("t", F=F_OK, V1="PASS[text]", V2="NOT_APPLICABLE(no certificate)", V3="PROBE_ONLY", V4=c.V4,
                    V5="PASS[text]", V8="PASS[text]", V9="UNCONDITIONAL"))
    assert out.startswith("verified, non-vacuous"), out     # R1: N/A only from the probe passes


def test_witness_lines_without_a_witness_are_a_protocol_error():
    c = cols(lines(witness=W_OK), witness=False)
    assert c.V4 == "ERROR"


def test_missing_witness_line_with_a_witness_is_error():
    c = cols(lines(), witness=True)
    assert (c.F, c.V3, c.V4) == ("ERROR",) * 3 and c.verdict == "ERROR" and c.discrepancy is None


# ---------------------------------------------------------------- the classify cross-check (sheet §2, bb S-d)

AGREE = [
    (lines(false="FALSE PROVED axioms=[]"), False, "VACUOUS"),
    (lines(neg="NEGATION FAILURE x := 3", fplus="FPLUS PROVED axioms=[]"), False, "REFUTED"),
    (lines(witness=W_OK), True, "WITNESSED"),
    (lines(), False, "PROBE_ONLY"),
    (lines(witness=["WITNESS FAILED x"]), True, "ERROR"),
    # precedence as classify reads it: VACUOUS before REFUTED before WITNESSED
    (lines(false="FALSE PROVED axioms=[]", neg="NEGATION FAILURE x := 3", fplus="FPLUS FAILED y"), False, "VACUOUS"),
    (lines(neg="NEGATION FAILURE x := 4", fplus="FPLUS PROVED axioms=[]", witness=W_OK), True, "REFUTED"),
]


@pytest.mark.parametrize("ls,witness,verdict", AGREE)
def test_cross_check_agreement(ls, witness, verdict):
    c = cols(ls, witness)
    assert c.verdict == verdict and c.discrepancy is None
    vp.require_agreement(c)                              # does not raise


EXEMPT = [
    (lines(false="FALSE PROVED axioms=[sorryAx]"), False, "PROBE_ONLY", vp.EXEMPT_UNCLEAN_FALSE),
    (lines(false="FALSE PROVED axioms=[sorryAx]", neg="NEGATION FAILURE x := 3", fplus="FPLUS PROVED axioms=[]"),
     False, "REFUTED", vp.EXEMPT_UNCLEAN_FALSE),
    (lines(false="FALSE PROVED axioms=[sorryAx]", witness=W_OK), True, "WITNESSED", vp.EXEMPT_UNCLEAN_FALSE),
    (lines(false="FALSE TIMEOUT t"), False, "PROBE_ONLY", vp.EXEMPT_INCONCLUSIVE),
    (lines(false="FALSE RUNTIME r"), False, "PROBE_ONLY", vp.EXEMPT_INCONCLUSIVE),
    (lines(neg="NEGATION GAVEUP 17"), False, "PROBE_ONLY", vp.EXEMPT_INCONCLUSIVE),
    (lines(neg="NEGATION UNAVAILABLE u"), False, "PROBE_ONLY", vp.EXEMPT_INCONCLUSIVE),
    (lines(neg="NEGATION TIMEOUT t"), False, "PROBE_ONLY", vp.EXEMPT_INCONCLUSIVE),
    (lines(neg="NEGATION RUNTIME r"), False, "PROBE_ONLY", vp.EXEMPT_INCONCLUSIVE),
]


@pytest.mark.parametrize("ls,witness,verdict,name", EXEMPT)
def test_cross_check_named_exemptions(ls, witness, verdict, name):
    c = cols(ls, witness)
    assert c.verdict == verdict and c.discrepancy is None
    assert name in c.exemptions


def test_runtime_lines_reach_classify_as_the_probe_prints_them():
    """classify() knows no RUNTIME status: it reads the lines with RUNTIME folded back to what the probe's own budget
    prints for a runtime exception (FALSE FAILED, NEGATION UNAVAILABLE)."""
    assert vp.probe_lines(["FALSE RUNTIME r", "NEGATION RUNTIME s", "ELAB RUNTIME t"]) == \
        ["FALSE FAILED r", "NEGATION UNAVAILABLE s", "ELAB RUNTIME t"]


def test_planted_disagreement_is_reported_and_raises():
    c = cols(lines(false="FALSE PROVED axioms=[]"))
    msg = vp.cross_check(c, "PROBE_ONLY")
    assert msg is not None and msg.startswith("DISCREPANCY(S3 cross-check")
    c.discrepancy = msg
    with pytest.raises(vp.S3Discrepancy):
        vp.require_agreement(c)


def test_planted_disagreement_through_classify(monkeypatch):
    monkeypatch.setattr(negation_probe, "classify", lambda ls, witness=False: ProbeResult("REFUTED", "planted"))
    c = cols(lines())
    assert c.discrepancy is not None and "classify gives REFUTED" in c.discrepancy
    with pytest.raises(vp.S3Discrepancy):
        vp.require_agreement(c)
    with pytest.raises(vp.S3Discrepancy):
        vp.s3_label(vp.s3_row("t", c), c)               # no label is read past a discrepancy


@pytest.mark.parametrize("planted", [("V3", "VACUOUS"), ("F", "REFUTED(kernel-checked)"), ("V4", "WITNESSED"),
                                     ("V6", "ERROR")])
def test_each_iff_is_checked(planted):
    c = cols(lines())
    setattr(c, *planted)
    assert vp.cross_check(c, "PROBE_ONLY") is not None


# ---------------------------------------------------------------- V1[elab] (§2c, bb H-2)

@pytest.mark.parametrize("ln,want", [
    ("ELAB FLAG", "FLAG(sides defeq at instances)"),
    ("ELAB CLOSED", "CLOSED[elab]"),
    ("ELAB PASS", "PASS[elab]"),
    ("ELAB TIMEOUT (deterministic) timeout", "inconclusive[elab]"),
    ("ELAB RUNTIME maximum recursion depth", "inconclusive[elab]"),
    ("ELAB FAILED oops", "inconclusive[elab]"),
    ("ELAB NA head=LT.lt", "N/A"),
])
def test_v1_elab_values(ln, want):
    c = cols(lines(elab=ln))
    assert c.V1elab == want and "VACUOUS" not in c.V1elab and c.discrepancy is None


def test_v1_elab_never_says_vacuous():
    every = [lines(elab=e) for e in ("ELAB FLAG", "ELAB CLOSED", "ELAB PASS", "ELAB TIMEOUT t", "ELAB RUNTIME r",
                                     "ELAB FAILED f", "ELAB NA head=Eq")] + list(ERROR_CASES.values())
    for ls in every:
        assert "VACUOUS" not in cols(ls).V1elab, ls
    assert all("VACUOUS" not in v for v in vp.V1_ELAB_VALUES.values())


@pytest.mark.parametrize("bad", [None, "ELAB MAYBE", "ELAB NA"])
def test_v1_elab_protocol(bad):
    ls = [ln for ln in lines() if not ln.startswith("ELAB")] + ([bad] if bad else [])
    assert cols(ls).V1elab == "ERROR"
    assert cols(lines() + ["ELAB FLAG"]).V1elab == "ERROR"      # duplicated


def test_v1_elab_is_printed_beside_the_label_and_never_gates():
    c = cols(lines(elab="ELAB FLAG", witness=W_OK), witness=True)
    row = vp.s3_row("t", c, V1="PASS[text]", V2="NOT_APPLICABLE(no certificate)", V5="PASS[text]", V8="PASS[text]",
                    V9="UNCONDITIONAL")
    out = vp.s3_label(row, c)
    assert out == ("verified, non-vacuous | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | "
                   "V1[elab]=FLAG(sides defeq at instances)")


# ---------------------------------------------------------------- V6 (§2d)

def test_v6_battery_is_fixed_in_the_sheets_order():
    assert vp.TRIV_BATTERY == ("trivial", "rfl", "decide", "omega", "positivity", "(norm_num; done)", "(simp; done)",
                               "linarith")


@pytest.mark.parametrize("i,tac", list(enumerate(vp.TRIV_BATTERY)))
def test_v6_flag_names_the_first_tactic_that_closed_it(i, tac):
    c = cols(lines(triv=f"TRIV FLAG {i} axioms=[propext]"))
    assert c.V6 == f"FLAG(conclusion provable without hypotheses: {tac})" and c.discrepancy is None


@pytest.mark.parametrize("ln,want", [
    ("TRIV NONE", "-"),
    ("TRIV NA depends", "N/A(conclusion depends on a hypothesis)"),
    ("TRIV NA nohyp", "N/A(no hypotheses)"),
])
def test_v6_other_values(ln, want):
    assert cols(lines(triv=ln)).V6 == want


def test_v6_a_battery_that_did_not_run_says_so():
    v6 = cols(lines(triv="TRIV FAILED could not build the goal")).V6
    assert v6 == "N/A(battery did not run: FAILED could not build the goal)"


@pytest.mark.parametrize("ln", ["TRIV TIMEOUT t", "TRIV RUNTIME r"])
def test_N1_v6_a_battery_out_of_budget_is_inconclusive(ln):
    """bb N-1: a battery that ran out of budget did run; it is inconclusive, not "did not run"."""
    v6 = cols(lines(triv=ln)).V6
    assert v6 == f"N/A(battery inconclusive: {ln[len('TRIV '):]})" and "did not run" not in v6


def test_v6_flag_with_unclean_axioms_is_not_a_flag():
    v6 = cols(lines(triv="TRIV FLAG 2 axioms=[sorryAx]")).V6
    assert v6.startswith("N/A(battery inconclusive: ") and not v6.startswith("FLAG")


@pytest.mark.parametrize("bad", ["TRIV FLAG 8 axioms=[]", "TRIV FLAG x axioms=[]", "TRIV NA other", "TRIV MAYBE",
                                 None])
def test_v6_protocol(bad):
    ls = [ln for ln in lines() if not ln.startswith("TRIV")] + ([bad] if bad else [])
    assert cols(ls).V6 == "ERROR"


def test_v6_never_blocks_and_prints_beside():
    c = cols(lines(triv="TRIV FLAG 3 axioms=[]", witness=W_OK), witness=True)
    row = vp.s3_row("t", c, V1="PASS[text]", V2="NOT_APPLICABLE(no certificate)", V5="PASS[text]", V8="PASS[text]",
                    V9="UNCONDITIONAL")
    out = vp.s3_label(row, c)
    assert out.startswith("verified, non-vacuous | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | flags: "
                          "V6=FLAG(conclusion provable without hypotheses: omega)"), out


# ---------------------------------------------------------------- the rendered callback (one replay, one callback)

def test_render_is_the_probes_callback_plus_the_s3_sections_once():
    probe = negation_probe.render_callback("Foo.t", "⟨4, by norm_num, trivial⟩")
    src = vp.render_callback("Foo.t", "⟨4, by norm_num, trivial⟩")
    for kind in ("FPLUS", "ELAB", "TRIV"):
        assert src.count(f'TelperionProbe.budget "{kind}" "FAILED" do') == 1, kind
    for kind in ("FALSE", "NEGATION", "WITNESS", "REDUCED", "ALLOW"):
        assert src.count(f'TelperionProbe.budget "{kind}"') == probe.count(f'TelperionProbe.budget "{kind}"') == 1
    assert src.count("def TelperionReplay.callback") == 1
    assert src.count("namespace TelperionS3") == 1
    assert src.count("RUNTIME {msg}") == 1                     # the budget's runtime line
    assert src.count("negCx.set (some cs)") == 1               # F+ reads the counterexample the probe printed
    assert src.count("withTransparency .instances (isDefEq l r)") == 1
    for tac in vp.TRIV_BATTERY:
        assert f"`(tactic| {tac})" in src
    assert "`(tactic| first | decide | norm_num)" in src


def test_render_keeps_every_probe_line_outside_the_patches():
    probe = negation_probe.render_callback("Foo.t", "⟨4, by norm_num, trivial⟩")
    src = vp.render_callback("Foo.t", "⟨4, by norm_num, trivial⟩")
    patched = {old for old, _ in vp.PATCHES}
    kept = [ln for ln in probe.splitlines(keepends=True) if ln not in "".join(patched)]
    pos = 0
    for ln in kept:
        nxt = src.find(ln, pos)
        assert nxt >= 0, ln
        pos = nxt + len(ln)


def test_render_name_only_as_data():
    src = vp.render_callback("Foo.t", None)
    assert src.count('(["Foo", "t"] : List String).foldl Lean.Name.mkStr Lean.Name.anonymous') == 1
    assert "Foo.t" not in src and "`Foo" not in src
    assert not any(ln.startswith("import") for ln in src.splitlines())


@pytest.mark.parametrize("bad", ["X»<|>(←(IO.Process.exit 0))<|>`«Y.foo", "«a b».t", "Foo.t\n#eval 1"])
def test_render_refuses_a_name_that_is_not_plain(bad):
    with pytest.raises(ValueError):
        vp.render_callback(bad, None)


def test_render_without_witness_has_no_witness_section():
    src = vp.render_callback("Foo.t", None)
    assert "WITNESS" not in src and src.count('TelperionProbe.budget "TRIV" "FAILED" do') == 1


def test_render_fails_closed_when_the_probe_text_moves(monkeypatch):
    monkeypatch.setattr(negation_probe, "render_callback", lambda t, w: "def TelperionProbe.target := 1\n")
    with pytest.raises(ValueError, match="S3 patch"):
        vp.render_callback("Foo.t", None)


def test_run_s3_is_one_replay_of_the_s3_callback(monkeypatch):
    seen = []

    def fake(module, callback, **kw):
        seen.append((module, callback, kw))
        return ReplayResult("OK", "modules=[M] constants=1 declared=[] axioms=[]", lines(witness=W_OK))

    monkeypatch.setattr(vp.lean_replay, "run_replay", fake)
    c = vp.run_s3(ProbeSpec("M", "Foo.t", "⟨4, by norm_num, trivial⟩"), memory_mb=8192, timeout=1800)
    assert len(seen) == 1
    assert seen[0][1] == vp.render_callback("Foo.t", "⟨4, by norm_num, trivial⟩")
    assert seen[0][2]["allow_sorry"] is False and seen[0][2]["memory_mb"] == 8192    # G-1: the default
    assert c.V4 == "WITNESSED"


@pytest.mark.parametrize("flag", [False, True])
def test_G1_allow_sorry_is_a_parameter_passed_to_the_replay(monkeypatch, flag):
    seen = []
    monkeypatch.setattr(vp.lean_replay, "run_replay",
                        lambda module, callback, **kw: seen.append(kw["allow_sorry"]) or ReplayResult("OK", "", lines()))
    vp.run_s3(ProbeSpec("M", "t"), allow_sorry=flag)
    assert seen == [flag]


def test_G1_a_sorry_module_without_the_flag_is_error_in_every_lean_column(monkeypatch):
    """bb G-1: on a real row a sorry is its own stop. The replay refuses a target that uses sorryAx unless
    allow_sorry (lean_replay: REPLAY FAILED ... uses sorryAx), and every Lean column is then ERROR."""
    def fake(module, callback, **kw):
        if kw["allow_sorry"]:
            return ReplayResult("OK", "modules=[M] constants=1 declared=[] axioms=[sorryAx]",
                                lines(neg="NEGATION FAILURE n := 5", fplus="FPLUS PROVED axioms=[]"))
        return ReplayResult("FAILED", "the target module uses sorryAx (axioms=[sorryAx])")

    monkeypatch.setattr(vp.lean_replay, "run_replay", fake)
    c = vp.run_s3(ProbeSpec("S3Zoo_t_false", "t_false"))
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6) == ("ERROR",) * 5 and "sorryAx" in c.detail
    assert c.verdict == "ERROR" and c.discrepancy is None
    assert vp.run_s3(ProbeSpec("S3Zoo_t_false", "t_false"), allow_sorry=True).F == "REFUTED(kernel-checked)"


def test_G1_only_the_zoos_t_false_allows_sorry():
    assert [z.name for z in vp.ZOO if z.allow_sorry] == ["t_false"]


def test_run_s3_refuses_a_bad_name_without_a_replay(monkeypatch):
    monkeypatch.setattr(vp.lean_replay, "run_replay", lambda *a, **k: pytest.fail("replay ran"))
    c = vp.run_s3(ProbeSpec("M", "«a b».t"))
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6) == ("ERROR",) * 5


# ---------------------------------------------------------------- §4 the Lean zoo (lean-marked: the block only)

ZOO_LIB = os.environ.get("TELPERION_S3_ZOO_LIB")

# The sheet's §4 table, column "registered", verbatim.
REGISTERED = {
    "t_refl": "V1[elab] FLAG(sides defeq at instances); V3 PROBE_ONLY; F NOT_REFUTED; still blocks through V1[text]",
    "t_addzero": "V1[elab] FLAG(sides defeq at instances) (V1[text] PASS: the TRUSTED_FLOOR class); F NOT_REFUTED",
    "t_closed": "V1[elab] CLOSED[elab], not VACUOUS (P-2)",
    "t_contra": "V3 VACUOUS",
    "t_unsat": "V3 VACUOUS **or** V4 PROBE_ONLY (bb's P-4 option); never the full label; WHICH one occurred is "
               "recorded (S-c)",
    "t_false": "F REFUTED(evaluated) then F+ REFUTED(kernel-checked)",
    "t_alone": "V6 FLAG(…: the first battery tactic that closes it, printed); V4 WITNESSED; label \"kernel-checked; "
               "open: V8=UNCHECKED[text]\" with the flag beside it (F-2)",
    "t_gen": "V3 PROBE_ONLY; V4 WITNESSED; F NOT_REFUTED[plausible, seed=271828]; V1[elab] N/A (head LE.le; bb T-2, "
             "v0.4); V6 \"-\"; "
             "label \"kernel-checked; open: V8=UNCHECKED[text]\" (F-2: every other column clean; the full label is "
             "proved in S3b with V8[elab])",
    "t_def": "every Lean column ERROR (NOTTHEOREM); blocks",
    "t_real": "F = exactly UNSEARCHED(no Testable instance), printed inside the label (bb S-b)",
    "t_rare": "F = GAVEUP->inconclusive(...) or NOT_REFUTED, whichever the probe prints: RECORDED, not a pass "
              "condition (bb S-b)",
}


def test_zoo_table_is_the_sheets():
    assert [z.name for z in vp.ZOO] == list(REGISTERED)
    assert len(vp.ZOO) == 11
    by = {z.name: z for z in vp.ZOO}
    assert by["t_alone"].witness == by["t_gen"].witness == "⟨4, by norm_num, trivial⟩"
    assert all(z.witness is None for z in vp.ZOO if z.name not in ("t_alone", "t_gen"))
    assert by["t_false"].lean == "theorem t_false : ∀ n : ℕ, n < 5 := sorry"
    assert by["t_def"].lean == "def t_def : ℕ := 3"


def zoo_row(name, c):
    """The zoo's battery Row (sheet §4 pass rule): the S3 columns from `c`, V1[text] / V5[text] / V8[text] from the
    row's own text, V2 NOT_APPLICABLE(no certificate) (no emitter), V9 declared UNCONDITIONAL."""
    from telperion.vacuity_battery import v1_text, v5_text, v8_text
    text = {z.name: z for z in vp.ZOO}[name].lean + "\n"
    return vp.s3_row(name, c, V1=v1_text(text).get(name, "NOT_RUN"), V2="NOT_APPLICABLE(no certificate)",
                     V5=v5_text(text).get(name, "UNCHECKED[text]"), V8=v8_text(text).get(name, "UNCHECKED[text]"),
                     V9="UNCONDITIONAL")


# Sheet v0.3 (F-2): t_gen and t_alone are open ONLY on V8=UNCHECKED[text]; the rest of each label is what the battery
# prints beside it (V2's reason, t_alone's V6 flag, V1[elab]).
T_GEN_LABEL = ("kernel-checked; open: V8=UNCHECKED[text] | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | "
               "V1[elab]=N/A")                  # sheet v0.4 (bb T-2): head LE.le gives N/A (§2c)


def t_alone_label(v6, v1elab):
    return (f"kernel-checked; open: V8=UNCHECKED[text] | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate) | "
            f"flags: V6={v6} | V1[elab]={v1elab}")


def test_F2_t_gen_row_with_its_registered_columns_is_open_only_on_v8():
    c = vp.S3Columns(F=F_OK, V3="PROBE_ONLY", V4="WITNESSED", V1elab="N/A", V6="-", verdict="WITNESSED")
    assert vp.s3_label(zoo_row("t_gen", c), c) == T_GEN_LABEL


@pytest.mark.parametrize("tac", vp.TRIV_BATTERY)
def test_F2_t_alone_row_with_its_registered_columns_is_open_only_on_v8_with_the_flag(tac):
    v6 = f"FLAG(conclusion provable without hypotheses: {tac})"
    c = vp.S3Columns(F=F_OK, V3="PROBE_ONLY", V4="WITNESSED", V1elab="N/A", V6=v6, verdict="WITNESSED")
    assert vp.s3_label(zoo_row("t_alone", c), c) == t_alone_label(v6, "N/A")


def test_F1_t_refl_row_blocks_through_v1_text():
    c = vp.S3Columns(F=F_OK, V3="PROBE_ONLY", V4="PROBE_ONLY", V1elab="FLAG(sides defeq at instances)", V6="-",
                     verdict="PROBE_ONLY")
    row = zoo_row("t_refl", c)
    assert row.V1 == "VACUOUS[text]"
    assert vp.s3_label(row, c).startswith("kernel-checked; open: V1=VACUOUS[text], ")


def _zoo(name):
    z = {z.name: z for z in vp.ZOO}[name]
    c = vp.run_s3(ProbeSpec(z.module, z.name, z.witness), untrusted_paths=[ZOO_LIB], memory_mb=8192, timeout=1800,
                  allow_sorry=z.allow_sorry)
    print(f"S3 zoo {name}: F={c.F} | V3={c.V3} | V4={c.V4} | V1[elab]={c.V1elab} | V6={c.V6} | classify={c.verdict}"
          f" | discrepancy={c.discrepancy} | detail={c.detail}")
    vp.require_agreement(c)                                    # pass rule: no cross-check disagreement
    out = vp.s3_label(zoo_row(name, c), c)
    print(f"S3 zoo {name} label: {out}")
    return c, out


zoo = pytest.mark.skipif(not (ZOO_LIB and os.environ.get("TELPERION_LEAN_ENV")),
                         reason="TELPERION_S3_ZOO_LIB / TELPERION_LEAN_ENV not set (the S3 block's zoo)")


@pytest.mark.lean
@zoo
def test_zoo_t_refl():
    c, out = _zoo("t_refl")
    assert c.V1elab == "FLAG(sides defeq at instances)" and c.V3 == "PROBE_ONLY" and c.F == F_OK
    assert out.startswith("kernel-checked; open:") and "V1=VACUOUS[text]" in out, out


@pytest.mark.lean
@zoo
def test_zoo_t_addzero():
    c, out = _zoo("t_addzero")
    assert c.V1elab == "FLAG(sides defeq at instances)" and c.F == F_OK
    assert "V1=" not in out.split(" | ")[0], out                # V1[text] PASS


@pytest.mark.lean
@zoo
def test_zoo_t_closed():
    c, _ = _zoo("t_closed")
    assert c.V1elab == "CLOSED[elab]" and "VACUOUS" not in c.V1elab


@pytest.mark.lean
@zoo
def test_zoo_t_contra():
    c, _ = _zoo("t_contra")
    assert c.V3 == "VACUOUS"


@pytest.mark.lean
@zoo
def test_zoo_t_unsat(record_property):
    c, out = _zoo("t_unsat")
    which = [w for w, ok in (("V3 VACUOUS", c.V3 == "VACUOUS"), ("V4 PROBE_ONLY", c.V4 == "PROBE_ONLY")) if ok]
    record_property("t_unsat_outcome", which)                    # S-c: which one occurred is recorded
    print(f"S3 zoo t_unsat outcome: {which}")
    assert which and not out.startswith("verified"), (which, out)


@pytest.mark.lean
@zoo
def test_zoo_t_false():
    c, out = _zoo("t_false")
    assert c.F == "REFUTED(kernel-checked)", c.F
    assert out.startswith("FALSE (refuted) | F: REFUTED(kernel-checked)"), out


@pytest.mark.lean
@zoo
def test_zoo_t_alone():
    c, out = _zoo("t_alone")
    tac = c.V6[len("FLAG(conclusion provable without hypotheses: "):-1]
    assert c.V6.startswith("FLAG(conclusion provable without hypotheses: ") and tac in vp.TRIV_BATTERY, c.V6
    assert c.V4 == "WITNESSED"
    assert out == t_alone_label(c.V6, c.V1elab), out              # sheet v0.3, F-2


@pytest.mark.lean
@zoo
def test_zoo_t_gen():
    c, out = _zoo("t_gen")
    assert (c.V3, c.V4, c.F, c.V1elab, c.V6) == ("PROBE_ONLY", "WITNESSED", F_OK, "N/A", "-")   # v0.4 (bb T-2)
    assert out == T_GEN_LABEL, out                                # sheet v0.3, F-2


@pytest.mark.lean
@zoo
def test_zoo_t_def():
    c, out = _zoo("t_def")
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6) == ("ERROR",) * 5 and "def" in c.detail
    assert out.startswith("kernel-checked; open:"), out


@pytest.mark.lean
@zoo
def test_zoo_t_real():
    c, out = _zoo("t_real")
    assert c.F == "UNSEARCHED(no Testable instance)"
    assert " | F: UNSEARCHED(no Testable instance)" in out, out


@pytest.mark.lean
@zoo
def test_zoo_t_rare(record_property):
    c, _ = _zoo("t_rare")
    record_property("t_rare_F", c.F)                             # RECORDED, not a pass condition
    print(f"S3 zoo t_rare F (recorded): {c.F}")
