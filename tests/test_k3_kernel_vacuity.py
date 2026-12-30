"""K-3 K3-5: `prove --kernel` gains the vacuity stage (K3_5_SHEET_NOTE v0.2 2d516ae8; bb REVIEW_K3_5_NOTE v0.1
db628419 p-1..p-8 and v0.2 164d276d q-1..q-6; the user's decisions of 2026-12-04/05), with no Lean.

- The --kernel plan with vacuity is AUDIT, TIE, FP, S3(main), TELE(main); without it, K-2's three sections.
- composite_facts splits the section errors (p-3): AUDIT/TIE/FP to row 9; S3/TELE to row 13v (never dropped);
  a PROTOCOL error stays row 9.
- judge, after row 13: 13v (S3/TELE raised, 11 vacuity); 3w (the witnessed replay's INFRA, 9; q-1: after 13v);
  14e ERROR (11 vacuity); 14f REFUTED (11 refuted); 14i INCONSISTENT (11 inconsistent); 14v VACUOUS (12); 14o OPEN
  (0, or VACUITY_OPEN 8 with strict); 14 FULL (0). With no vacuity outcome the label stays K-2's (q-3).
- The label is computed above the kernel layer by kernel_vacuity.vacuity_outcome (p-4), injected by the --kernel door
  (cli), fail-closed in the pipeline (q-2); the witnessed replay runs only after the composite passed (q-1, w-3)."""
from __future__ import annotations

import hashlib
import re

import pytest
import sympy as sp

from test_k2_verdict import R, audit, good, ok_replay
from telperion import kernel_vacuity as KV
from telperion import vacuity_battery as vb
from telperion.checks import vacuity_sections
from telperion.checks.lean_replay import ReplayResult
from telperion.kernel import composite as K
from telperion.kernel import pipeline as P
from telperion.kernel import prove_plan
from telperion.kernel import telescope as T
from telperion.kernel import verdict as V
from telperion.kernel.render_ref import render_stmt
from telperion.kernel.verdict import VacuityOutcome, judge
from telperion.statement_authors import STATEMENT_AUTHORS
from telperion.trust import claims
from telperion.trust.claims import KERNEL_EXIT, RESERVED_EXIT, GATE_STAGES, SENTENCE, Status, status_line

R2 = STATEMENT_AUTHORS["R2"]
UNS = "UNSEARCHED(no Testable instance)"
NH = "N/A(no hypotheses)"
U, W_ = (sp.Symbol(n, nonnegative=True) for n in ("u", "w"))


# ---------------------------------------------------------------- the exit table (the user's word, now recorded)
def test_the_exit_table_with_vacuity():
    assert KERNEL_EXIT[Status.VACUOUS] == 12 and KERNEL_EXIT[Status.VACUITY_OPEN] == 8
    assert RESERVED_EXIT == {15: "DISPROVED"}                   # R2-1a a-1 (U-1): 15 reserved for DISPROVED
    assert len(set(KERNEL_EXIT.values())) == len(KERNEL_EXIT)
    assert {"vacuity", "refuted", "inconsistent"} <= set(GATE_STAGES)


def test_label_v3_exit_is_the_real_table():
    assert vb.LABEL_V3_EXIT == {"ERROR": (11, "vacuity"), "REFUTED": (11, "refuted"),
                                "INCONSISTENT": (11, "inconsistent")}
    for code, stage in vb.LABEL_V3_EXIT.values():
        assert code == KERNEL_EXIT[Status.GATE_ERROR] and stage in GATE_STAGES
    assert not hasattr(vb, "LABEL_V3_PENDING_EXIT")


def test_the_new_sentences_are_ascii_and_never_say_kernel_checked():
    pat = re.compile(r"kernel[- ]checked", re.IGNORECASE)
    for s in (Status.VACUOUS, Status.VACUITY_OPEN):
        assert SENTENCE[s].isascii() and not pat.search(SENTENCE[s])
    for stage in ("refuted", "inconsistent"):
        assert claims.STAGE_SENTENCE[stage].isascii() and not pat.search(claims.STAGE_SENTENCE[stage])
        assert claims.STAGE_SENTENCE[stage].endswith("no Lean shown") and "please report it" in \
            claims.STAGE_SENTENCE[stage]


def test_status_lines_for_vacuity():
    assert status_line(Status.VACUOUS, emitter="SOSEmitter", kind="x", digest="ab") == \
        "telperion: VACUOUS via SOSEmitter - " + SENTENCE[Status.VACUOUS].format(kind="x", digest="ab")
    assert status_line(Status.VACUITY_OPEN, emitter="SOSEmitter", cols="V4=PROBE_ONLY", digest="ab") == \
        "telperion: VACUITY_OPEN via SOSEmitter - " + SENTENCE[Status.VACUITY_OPEN].format(cols="V4=PROBE_ONLY",
                                                                                            digest="ab")
    assert status_line(Status.GATE_ERROR, stage="refuted") == \
        "telperion: GATE_ERROR at refuted - " + claims.STAGE_SENTENCE["refuted"]
    assert status_line(Status.GATE_ERROR, stage="inconsistent") == \
        "telperion: GATE_ERROR at inconsistent - " + claims.STAGE_SENTENCE["inconsistent"]
    assert status_line(Status.GATE_ERROR, stage="vacuity").endswith("no Lean shown")


# ---------------------------------------------------------------- judge, after row 13
def _vo(kind, label="L", detail="d"):
    return VacuityOutcome(kind, label, detail)


@pytest.mark.parametrize("kind,row,status,stage,code", [
    ("ERROR", "14e", Status.GATE_ERROR, "vacuity", 11),
    ("REFUTED", "14f", Status.GATE_ERROR, "refuted", 11),
    ("INCONSISTENT", "14i", Status.GATE_ERROR, "inconsistent", 11),
    ("VACUOUS", "14v", Status.VACUOUS, "vacuous", 12),
    ("OPEN", "14o", Status.KERNEL_CHECKED, "open", 0),                # K3-6 u-2: the top-level stage says open
    ("FULL", "14", Status.KERNEL_CHECKED, "checked", 0),
])
def test_the_vacuity_rows(kind, row, status, stage, code):
    v = judge(good(vacuity=_vo(kind, label=f"{kind} label")))
    assert (v.row, v.status, v.stage, v.exit_code) == (row, status, stage, code)
    assert v.label.endswith(f"; {kind} label")


def test_strict_vacuity_makes_open_8():
    v = judge(good(vacuity=_vo("OPEN", label="kernel-checked; open: V4=PROBE_ONLY | x"), strict_vacuity=True))
    assert (v.row, v.status, v.exit_code) == ("14o", Status.VACUITY_OPEN, 8)
    assert v.label == "VACUITY_OPEN; kernel-checked; open: V4=PROBE_ONLY | x"
    assert judge(good(vacuity=_vo("FULL"), strict_vacuity=True)).status is Status.KERNEL_CHECKED


def test_the_label_with_an_outcome():
    assert judge(good(vacuity=_vo("FULL", label="verified, non-vacuous | X"))).label == \
        "KERNEL_CHECKED; verified, non-vacuous | X"
    assert judge(good(audit=audit(cert_const=False), vacuity=_vo("FULL", label="L"))).label == \
        "KERNEL_CHECKED; attributed=false; L"
    assert judge(good(vacuity=_vo("VACUOUS", label="VACUOUS | k | U"))).label == "VACUOUS; VACUOUS | k | U"


def test_without_an_outcome_the_label_stays_k2s():
    """q-3: with vacuity=None the label must not look examined."""
    assert judge(good()).label == "KERNEL_CHECKED; vacuity not examined"


def test_13v_fires_even_without_an_outcome():
    """p-3: an S3 or TELE raise is never dropped."""
    v = judge(good(vacuity_section_errors=("S3 section RAISED: boom",)))
    assert (v.row, v.status, v.stage, v.exit_code) == ("13v", Status.GATE_ERROR, "vacuity", 11)


def test_3w_is_judged_after_13v_and_before_14e():
    v = judge(good(witness_infra="replay did not finish", vacuity=_vo("FULL")))
    assert (v.row, v.status, v.exit_code) == ("3w", Status.INFRA, 9)
    v = judge(good(witness_infra="replay did not finish", vacuity_section_errors=("TELE section RAISED: x",)))
    assert v.row == "13v"


def test_unclean_axioms_outrank_a_witnessed_infra():
    """q-1: a witnessed INFRA never outranks rows 4-13 (unclean axioms: 7, not 9)."""
    f = good(audit=audit(main_axioms=("propext", "sorryAx")), replay=ok_replay(("propext", "sorryAx")),
             witness_infra="replay did not finish")
    assert judge(f).exit_code == 7


@pytest.mark.parametrize("bad", ["not an outcome", VacuityOutcome("MAYBE", "L", "d")])
def test_judge_reads_a_malformed_outcome_as_error(bad):
    """q-2 at judge too (None is K-2's path, q-3, tested above)."""
    v = judge(good(vacuity=bad))
    assert (v.row, v.status, v.stage) == ("14e", Status.GATE_ERROR, "vacuity")


# ---------------------------------------------------------------- q-2: the injected function fails closed
@pytest.mark.parametrize("fn,why", [
    (lambda **kw: (_ for _ in ()).throw(RuntimeError("boom")), "raised RuntimeError: boom"),
    (lambda **kw: None, "returned None"),
    (lambda **kw: VacuityOutcome("MAYBE", "L", "d"), "unknown kind 'MAYBE'"),
])
def test_the_injected_function_fails_closed(fn, why):
    out = P._call_vacuity(fn, theorem="m")
    assert out.kind == "ERROR" and why in out.detail and out.label.startswith("ERROR | ")
    assert judge(good(vacuity=out)).row == "14e"


# ---------------------------------------------------------------- the plan and p-3's split
def test_the_plan_with_and_without_vacuity():
    keys = [s.key for s in prove_plan.prove_sections(R)]
    assert keys == ["AUDIT", "TIE", "FP"]
    secs = prove_plan.prove_sections(R, vacuity=True)
    assert [s.key for s in secs] == ["AUDIT", "TIE", "FP", "S3", "TELE"]
    assert {s.subject for s in secs[3:]} == {f"TpK_{R}.main"} and secs[3].spec.module == f"TpK_{R}_Tie"
    assert secs[3].spec.witness is None                             # K-1 Q-1 d: no witness in the composite


def test_the_vacuity_plan_render_is_pinned():
    secs = prove_plan.prove_sections(R, audit_nonce="a" * 32, fp_nonce="f" * 32, vacuity=True)
    assert hashlib.md5(K.render_composite(secs).encode("utf-8")).hexdigest() == VACUITY_PLAN_MD5


VACUITY_PLAN_MD5 = "dfa4b6f2771442dee2079f2be5c7d6d1"   # G7-8i; G7-8d c826a51e; G7-8c 7a84f1ab; G7-7d 6be5e4b2

TAG = "TR" + "0" * 32


def _comp(raise_in=None, protocol=False):
    """A composite output for the vacuity plan; `raise_in` makes that section RAISED; `protocol` breaks a marker."""
    secs = prove_plan.prove_sections(R, audit_nonce="a" * 32, fp_nonce="f" * 32, vacuity=True)
    rows = []
    for i, s in enumerate(secs):
        rows.append(f"SEC {s.key} {i} BEGIN")
        if s.key == raise_in:
            rows.append(f"SEC {s.key} {i} RAISED boom")
        if protocol and s.key == "S3":
            rows.append("SEC S3 9 END")
        rows.append(f"SEC {s.key} {i} END")
    out = "\n".join([f"{TAG}-REPLAY OK modules=[] constants=3 declared=[] axioms=[propext]",
                     *[f"{TAG}-{r}" for r in rows], f"{TAG}-DONE"]) + "\n"
    r = ReplayResult("OK", "x", [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", out)][1:-1], out, ["propext"],
                     [], "d" * 64, [["TpK", "olean", "c" * 64]], "e" * 64)
    r.tag = TAG
    return secs, r


@pytest.mark.parametrize("key,where", [("AUDIT", "section_errors"), ("TIE", "section_errors"),
                                       ("FP", "section_errors"), ("S3", "vacuity_section_errors"),
                                       ("TELE", "vacuity_section_errors")])
def test_section_errors_split_by_section(key, where):
    secs, r = _comp(raise_in=key)
    facts = V.composite_facts(secs, r)
    other = "vacuity_section_errors" if where == "section_errors" else "section_errors"
    assert any(e.startswith(f"{key} section RAISED") for e in facts[where]) and facts[other] == ()


def test_a_protocol_error_stays_row_9():
    secs, r = _comp(protocol=True)
    facts = V.composite_facts(secs, r)
    assert facts["protocol"] and facts["vacuity_section_errors"] == () and facts["section_errors"] == ()
    assert judge(good(protocol=facts["protocol"])).row == "9"


# ---------------------------------------------------------------- kernel_vacuity: the Row and label v3 (p-4)
def _s3cols(n, *, witness=False, wit_line="WITNESS PROVED axioms=[propext]", false="FALSE FAILED x", neg=None):
    ls = [f"PREMISES {n}", false, neg or "NEGATION NO_TESTABLE", "ELAB PASS", "TRIV NONE", "HEAD OK LE.le",
          "V8 PASS", "V5 DONE empty= unknown= skipped="]
    if witness:
        ls[3:3] = [wit_line, "REDUCED PROVED axioms=[propext]", "ALLOW OK"]
    return vacuity_sections.columns(ls, witness)


def _tele(p, k, n, m, false="FAILED"):
    return T.TeleResult("COUNTS", p, k, n, m, false, "NONE", "DONE self= hyp= unknown= skipped=")


def _stmt(n):
    syms = (U, W_)[:n]
    expr = {0: sp.Integer(2), 1: 1 + U, 2: U * W_ + 1}[n]
    return render_stmt(expr, syms)


def _out(n=1, **kw):
    base = dict(theorem=f"TpK_{R}.main", stmt=_stmt(n), s3=_s3cols(n), tele=_tele(n, 0, n, 2 * n),
                witness=_s3cols(n, witness=True) if n else None, witness_problem=None)
    base.update(kw)
    return KV.vacuity_outcome(**base)


def test_the_full_label_for_an_r2_goal():
    o = _out(1)
    assert o.kind == "FULL"
    assert o.label == (f"verified, non-vacuous | F: {UNS} | UNCONDITIONAL | V2={R2.v2} | "
                       "V3=PROBE_ONLY examined UNEXAMINED(0 of 1)")


def test_v2_and_v9_come_from_the_r2_entry_only():
    o = _out(2)
    assert f"V2={R2.v2}" in o.label and f"| {R2.v9} |" in o.label and o.kind == "FULL"


def test_n0_gives_the_no_witness_v4_and_no_second_replay():
    o = _out(0, s3=_s3cols(0), tele=_tele(0, 0, 0, 0), witness=None)
    assert o.kind == "FULL" and o.facts["V4"] == KV.NO_WITNESS_V4 == "N/A(no hypotheses: no symbol, no witness)"


def test_n0_with_a_counted_hypothesis_is_error():
    """p-2: the N/A is set only when TELE counted no Prop binder."""
    o = _out(0, s3=_s3cols(0), tele=_tele(0, 0, 1, 1), witness=None)
    assert o.kind == "ERROR"


@pytest.mark.parametrize("counts", [(0, 0, 1, 2), (1, 1, 1, 2), (1, 0, 2, 2), (1, 0, 1, 3)])
def test_r2_counts_off_by_one_is_error(counts):
    """p-2: under R2 the counts are n/0/n/2n."""
    s3 = _s3cols(counts[0])
    o = _out(1, s3=s3, tele=_tele(*counts))
    assert o.kind == "ERROR" and "R2 counts" in o.label


@pytest.mark.parametrize("problem,col", [("replay FAILED: x", None), (None, "F")])
def test_the_witnessed_tie(problem, col):
    """w-2: a non-OK witnessed replay, or a non-V4 column that differs, is V4 ERROR: outcome 1."""
    if col is None:
        o = _out(1, witness_problem=problem)
        assert o.kind == "ERROR" and "witnessed replay: replay FAILED" in o.label
    else:
        o = _out(1, witness=_s3cols(1, witness=True, neg="NEGATION SUCCESS"))
        assert o.kind == "ERROR" and "witnessed replay: F " in o.label         # names the column and both values
        assert UNS.replace("(", "[").replace(")", "]") in o.label


def test_a_missing_witnessed_replay_is_error():
    o = _out(1, witness=None)
    assert o.kind == "ERROR" and "missing" in o.label


def test_a_witness_that_does_not_check_is_error():
    """p-1: the witnessed _v4 gives bare ERROR (WITNESS FAILED): under R2, outcome 1."""
    o = _out(1, witness=_s3cols(1, witness=True, wit_line="WITNESS FAILED no"))
    assert o.kind == "ERROR" and "V4=ERROR" in o.label


def test_a_witness_probe_only_stays_open():
    """p-1: PROBE_ONLY from the witnessed replay is an open column, not ERROR (n-l's STOP at the block)."""
    o = _out(1, witness=_s3cols(1, witness=True, wit_line="WITNESS TIMEOUT x"))
    assert o.kind == "OPEN" and "V4=PROBE_ONLY" in o.label


def test_vacuous_and_refuted_outcomes():
    o = _out(1, tele=_tele(1, 0, 1, 2, false="PROVED CLEAN"))
    assert o.kind == "VACUOUS" and o.label.startswith("VACUOUS | hypotheses contradictory")
    s3 = _s3cols(1, neg="NEGATION FAILURE u := 3")
    o = _out(1, s3=s3, witness=_s3cols(1, witness=True, neg="NEGATION FAILURE u := 3"))
    assert o.kind == "REFUTED" and "the evaluator and the kernel disagree" in o.detail and s3.F in o.detail


# ---------------------------------------------------------------- K3-5b r-1: _kind fails closed
@pytest.mark.parametrize("label,kind", [
    ("verified refutation | UNCONDITIONAL", "ERROR"),
    ("verified; non-vacuity CONDITIONAL on: h", "ERROR"),
    ("verified, non-vacuous | UNCONDITIONAL", "FULL"),
])
def test_kind_is_full_only_for_the_full_label(label, kind):
    assert KV._kind(label) == kind


def test_a_foreign_label_is_error_through_vacuity_outcome(monkeypatch):
    monkeypatch.setattr(vb, "label_v3", lambda x: "verified; non-vacuity CONDITIONAL on: h")
    o = _out(1)
    assert o.kind == "ERROR" and "not one label v3 gives under R2" in o.detail


# ---------------------------------------------------------------- K3-5b r-2: 14f carries the counterexample and seed
def test_refuted_detail_carries_the_counterexample_and_seed():
    s3 = _s3cols(1, neg="NEGATION FAILURE u := 3")
    o = _out(1, s3=s3, witness=_s3cols(1, witness=True, neg="NEGATION FAILURE u := 3"))
    assert o.kind == "REFUTED"
    for where in (o.detail, o.facts["counterexample"]):
        assert "seed 271828" in where and "u := 3" in where


def test_refuted_detail_without_a_note():
    s3 = _s3cols(1, neg="NEGATION FAILURE u := 3")
    s3.notes = [n for n in s3.notes if not n.startswith("plausible found a counterexample")]
    o = _out(1, s3=s3, witness=_s3cols(1, witness=True, neg="NEGATION FAILURE u := 3"))
    assert o.kind == "REFUTED" and "no counterexample note was printed" in o.detail


def test_missing_composite_columns_are_error():
    assert _out(1, s3=None).kind == "ERROR" and _out(1, tele=None).kind == "ERROR"


@pytest.mark.parametrize("n,expr_syms", [(0, None), (1, None), (2, None), (1, "div")])
def test_sorry_in_the_unbuilt_text_moves_no_column(n, expr_syms):
    """q-4: V1, V5 and V8 read the same from `theorem main : <prop> := sorry` as from the same text without it."""
    stmt = render_stmt(1 / (U + 1), (U,)) if expr_syms == "div" else _stmt(n)
    a, b = KV.row_text(stmt.prop), KV.row_text(stmt.prop).replace(":= sorry", ":= by trivial")
    assert a == f"theorem main : {stmt.prop} := sorry\n"
    for fn in (vb.v1_text, vb.v5_text, vb.v8_text):
        assert fn(a) == fn(b) and set(fn(a)) == {"main"}, fn.__name__
    assert vb.v1_text(a)["main"] == "PASS[text]" and vb.v5_text(a)["main"] == "PASS[text]"
    assert vb.v8_text(a)["main"] == "UNCHECKED[text]"


# ---------------------------------------------------------------- the pipeline: when the second replay runs
from test_k2_pipeline_prove import World, ev, run as run_k2, unit  # noqa: E402


@pytest.fixture
def world(monkeypatch, tmp_path):
    w = World(monkeypatch, tmp_path)
    monkeypatch.setattr(P, "prove_sections", lambda rand, **kw: prove_plan.prove_sections(
        rand, audit_nonce="a" * 32, fp_nonce="f" * 32))                 # K-2's three sections in the fake replay
    return w


def _prove(world, vacuity, **kw):
    return P.KernelPipeline.prove(unit(world.source([ev()]), **kw), trusted_env="/env", vacuity=vacuity)


def test_no_second_replay_on_a_failed_rung(world):
    """q-1: the composite failed (row 8), so no witnessed replay and no vacuity call."""
    calls = []
    world.replay_for[0] = lambda rand: ReplayResult("FAILED", "kernel rejected", [], "", None)
    out = _prove(world, lambda **kw: calls.append(kw) or VacuityOutcome("FULL", "L", ""))
    assert out.final is None or out.final.row != "14"
    assert len(world.replays) == 1 and calls == []


def test_the_witnessed_replay_runs_after_a_pass_with_the_r2_witness(world):
    calls = []
    out = _prove(world, lambda **kw: calls.append(kw) or VacuityOutcome("FULL", "verified", ""))
    assert len(world.replays) == 2 and len(calls) == 1
    w = world.replays[1]
    assert w["targets"] == world.replays[0]["targets"] and "⟨0, le_rfl, trivial⟩" in w["src"]
    assert w["allow_sorry"] is True
    assert calls[0]["stmt"].symbols == ("u",) and calls[0]["theorem"].endswith(".main")
    assert out.final.row == "14" and out.final.label == "KERNEL_CHECKED; verified"


def test_n0_runs_no_second_replay(world):
    calls = []
    _prove(world, lambda **kw: calls.append(kw) or VacuityOutcome("FULL", "L", ""), expr=sp.Integer(2), symbols=(),
           expression="2")
    assert len(world.replays) == 1 and calls and calls[0]["witness"] is None


@pytest.mark.parametrize("detail", ["replay did not finish within 1800 s", "lean exited -9"])
def test_a_witnessed_infra_is_3w(world, detail):
    """p-6: a timed-out or killed witnessed replay is INFRA, 9."""
    good_rep = world.replay_for.get(0)
    seq = iter([None, ReplayResult("ERROR", detail, [], "", None)])

    def replay_then_fail(rand):
        x = next(seq)
        from test_k2_pipeline_prove import good_replay
        return good_replay(rand) if x is None else x
    world.replay_for[0] = replay_then_fail
    out = _prove(world, lambda **kw: VacuityOutcome("FULL", "L", ""))
    assert (out.final.row, out.final.status, out.final.exit_code) == ("3w", Status.INFRA, 9)


def test_a_raising_function_is_14e_through_the_pipeline(world):
    def boom(**kw):
        raise ValueError("bad")
    out = _prove(world, boom)
    assert (out.final.row, out.final.stage, out.final.exit_code) == ("14e", "vacuity", 11)


def test_without_a_function_k2s_path_is_unchanged(world):
    out = run_k2(world, [ev()])
    assert len(world.replays) == 1 and out.final.label == "KERNEL_CHECKED; vacuity not examined"


# ---------------------------------------------------------------- q-3: the real door passes the function
def test_the_kernel_door_passes_vacuity_outcome(capsys, monkeypatch):
    from telperion.cli import main
    seen = {}

    def prove_(unit_, **kw):
        seen.update(kw)
        raise SystemExit(0)
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(prove_))
    with pytest.raises(SystemExit):
        main(["prove", "1 + u", "--kernel"])
    assert seen.get("vacuity") is KV.vacuity_outcome
