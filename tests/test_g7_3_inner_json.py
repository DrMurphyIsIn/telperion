"""G7-3 (G7_3_NOTE v0.1 cd137525, FIT to RED by bb 951b46c9 with n-1 and n-2): the INNER reading carried into
check.json /2 (`inner`, `S3_HEAD`), the strict reader (/1 and /2, and the consistency refusals), the [checks] record
(`inner`, written when set; information only, no pass rule reads it) and probe-negation's second replay. No pass rule
changes; the island record does not change (bb: no). No Lean."""
from __future__ import annotations

import copy
import json

import pytest

import k3_corpus_v3 as kc
import test_k5_5_probe_fields as PF
from k5_check_fixtures import PADIC, check_doc, facts
from k5_check_fixtures import check_record as rec
from telperion import cli
from telperion.door_b_vacuity import _error, door_b_vacuity
from telperion.kernel import check_json as CJ
from telperion.kernel import telescope as T
from telperion.kernel.pipeline import KernelPipeline
from telperion.missions import check_record as CR
from telperion.missions.schema import ChecksRecord, SchemaError
from test_missions_checks import _cli_campaign, _node

TELE = T.TeleResult("COUNTS", 0, 0, 0, 1, "FAILED", "NA nohyp", "DONE self= hyp= unknown= skipped=")


# ---------------------------------------------------------------- 1. inner_value, INNER_FORMS
@pytest.mark.parametrize("inner,want", [(None, "NOT_MEASURED"), ((1, 2, 0, 0, "PROVED CLEAN"), "1/2/0/0/PROVED CLEAN"),
                                        ((0, 0, 1, 0, "NONE"), "0/0/1/0/NONE"), ("FAILED", "FAILED"),
                                        ("TIMEOUT", "TIMEOUT"), ("RUNTIME", "RUNTIME")])
def test_inner_value_gives_each_form(inner, want):
    from dataclasses import replace
    v = T.inner_value(replace(TELE, inner=inner))
    assert v == want and T.INNER_FORMS.fullmatch(v)


def test_inner_value_of_an_error_or_no_result():
    assert T.inner_value(T.TeleResult("ERROR", detail="x")) == "ERROR"
    assert T.inner_value(None) == "NOT_MEASURED"
    assert not T.INNER_FORMS.fullmatch("1/2/0/0/MAYBE") and not T.INNER_FORMS.fullmatch("")


# ---------------------------------------------------------------- 2. the writers
def test_door_b_facts_and_their_error_form_carry_inner_and_s3_head():
    f = facts()
    assert f["inner"] == "NOT_MEASURED" and f["S3_HEAD"] == kc.s3_of("BernoulliInequality.bernoulli_k2").HEAD
    e = _error("x")
    assert e["inner"] == "ERROR" and e["S3_HEAD"] is None


def test_to_check_json_writes_schema_2_with_the_two_keys():
    assert CJ.CHECK_SCHEMA == "telperion.check/2"
    assert {"inner": ("str",), "S3_HEAD": ("str", "none")}.items() <= CJ.THEOREM_KEYS.items()


# ---------------------------------------------------------------- 3. the reader: /1 and /2
def _doc(tmp_path, **over):
    mroot = _cli_campaign(tmp_path)
    return mroot, check_doc(mroot, **over)


def test_a_2_doc_reads(tmp_path):
    _m, d = _doc(tmp_path)
    assert CJ.read_check_json(d)["schema"] == "telperion.check/2"


def _as_1(d):
    d = copy.deepcopy(d)
    d["schema"] = "telperion.check/1"
    del d["mode"]                                                   # G7-S: /1 has neither mode nor audit_verdict
    for e in d["theorems"].values():
        del e["inner"], e["S3_HEAD"], e["audit_verdict"]
    return d


def test_a_1_doc_reads_as_not_measured_on_a_copy(tmp_path):
    _m, d = _doc(tmp_path)
    one = _as_1(d)
    before = copy.deepcopy(one)
    got = CJ.read_check_json(one)
    assert one == before and got is not one
    e = got["theorems"]["lemma_ck"]
    assert (e["inner"], e["S3_HEAD"], got["schema_read"]) == ("NOT_MEASURED", None, "telperion.check/1")


@pytest.mark.parametrize("schema", ["telperion.check/3", "telperion.check", ""])
def test_another_schema_is_refused(tmp_path, schema):
    _m, d = _doc(tmp_path, top={"schema": schema})
    with pytest.raises(CJ.CheckJsonRefused, match="schema"):
        CJ.read_check_json(d)


def test_a_2_doc_without_inner_and_a_1_doc_with_it_are_refused(tmp_path):
    _m, d = _doc(tmp_path)
    no = copy.deepcopy(d)
    del no["theorems"]["lemma_ck"]["inner"]
    with pytest.raises(CJ.CheckJsonRefused, match="lacks"):
        CJ.read_check_json(no)
    one = _as_1(d)
    one["theorems"]["lemma_ck"]["inner"] = "NOT_MEASURED"
    with pytest.raises(CJ.CheckJsonRefused, match="unknown"):
        CJ.read_check_json(one)


def test_an_inner_value_off_its_forms_is_refused(tmp_path):
    _m, d = _doc(tmp_path, inner="1/2/0/0/MAYBE")
    with pytest.raises(CJ.CheckJsonRefused, match="inner"):
        CJ.read_check_json(d)


# ---------------------------------------------------------------- 4. the consistency refusals (note 2; bb n-1)
CASES = [
    # (inner, examined_full, V3FULL, refused?)
    ("0/0/1/0/NONE", "2/2", "UNEXAMINED", True),                      # u > 0 needs UNREACHED
    ("0/0/1/0/NONE", "UNREACHED(1 heads not opened)", "UNEXAMINED", False),
    ("FAILED", "2/2", "UNEXAMINED", True),                            # unfinished needs UNREACHED
    ("FAILED", "UNREACHED(inner reading did not finish: FAILED)", "UNEXAMINED", False),
    ("0/0/0/0/NONE", "UNREACHED(1 heads not opened)", "UNEXAMINED", True),   # u = 0 forbids UNREACHED
    ("0/0/0/0/NONE", "2/2", "UNEXAMINED", False),
    ("NOT_MEASURED", "UNREACHED(1 heads not opened)", "UNEXAMINED", True),   # UNREACHED exists only from INNER
    ("NOT_MEASURED", "2/2", "UNEXAMINED", False),
    ("1/2/0/0/PROVED CLEAN", "2/2", "UNEXAMINED", True),              # st PROVED CLEAN needs VACUOUS
    ("1/2/0/0/PROVED CLEAN", "2/2", "VACUOUS", False),
    ("1/3/0/0/FAILED", "2/2", "UNEXAMINED", True),                    # n-1 (a): m >= q
    ("1/3/0/0/FAILED", "3/3", "UNEXAMINED", False),
    ("1/1/0/0/FAILED", "N/A(no hypotheses)", "UNEXAMINED", True),     # n-1 (a)/(b): q > 0 never N/A
    ("1/1/0/0/FAILED", "1/1", "UNEXAMINED", False),
    ("0/0/0/1/NONE", "N/A(no hypotheses)", "UNEXAMINED", False),      # n-1 (b): q = 0 (TpG7g: r 1) with N/A
    ("0/0/0/0/NONE", "N/A(no hypotheses)", "UNEXAMINED", False),
]


@pytest.mark.parametrize("inner,ex,v3,refused", CASES)
def test_the_consistency_refusals_each_with_a_passing_neighbour(tmp_path, inner, ex, v3, refused):
    _m, d = _doc(tmp_path)
    e = d["theorems"]["lemma_ck"]
    e.update(inner=inner, examined_full=ex, V3FULL=v3)
    if refused:
        with pytest.raises(CJ.CheckJsonRefused) as ei:
            CJ.read_check_json(d)
        assert inner in str(ei.value) and ex in str(ei.value) or v3 in str(ei.value)
    else:
        CJ.read_check_json(d)


# ---------------------------------------------------------------- 5. the [checks] record; n-2
def test_inner_measured_treats_both_spellings_of_not_measured_alike():
    """bb n-2: "not measured" is NOT_MEASURED (from a /1 JSON) or "" (a record written before G7-3); every reader
    asks inner_measured, which says not measured for both."""
    assert CR.inner_measured("") is False and CR.inner_measured("NOT_MEASURED") is False
    assert CR.inner_shown("") == CR.inner_shown("NOT_MEASURED") == "not measured"
    assert CR.inner_measured("0/0/0/0/NONE") is True and CR.inner_shown("0/0/0/0/NONE") == "0/0/0/0/NONE"


def _record(**kw):
    base = dict(date="2026-12-09", artifact_sha256="a" * 64, olean_sha256="b" * 64, probe_verdict="WITNESSED",
                closure_verdict="PASS", statement_fingerprint="c" * 64)
    base.update(kw)
    return ChecksRecord(**base)


def test_the_record_holds_inner_and_refuses_a_bad_form():
    assert _record().inner == "" and _record(inner="0/0/0/0/NONE").inner == "0/0/0/0/NONE"
    with pytest.raises(SchemaError, match="inner"):
        _record(inner="nonsense")


def test_checks_record_copies_inner_and_row_6_names_it(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    assert rec(mroot, tmp_path, check_doc(mroot)) == 1
    err = " ".join(capsys.readouterr().err.split())
    k = _node(mroot).checks
    assert k.inner == "NOT_MEASURED" and "inner not measured" in err
    toml = (mroot / "demo" / "nodes" / "Demo_ck.toml")
    if toml.exists():
        assert 'inner = "NOT_MEASURED"' in toml.read_text()


def test_a_measured_inner_is_copied_as_is(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    rec(mroot, tmp_path, check_doc(mroot, inner="0/0/0/0/NONE"))
    assert _node(mroot).checks.inner == "0/0/0/0/NONE"
    assert "inner 0/0/0/0/NONE" in " ".join(capsys.readouterr().err.split())


def test_a_1_json_records_not_measured(tmp_path):
    mroot = _cli_campaign(tmp_path)
    rec(mroot, tmp_path, _as_1(check_doc(mroot)))
    assert _node(mroot).checks.inner == "NOT_MEASURED"


def test_row_5_and_5n_answers_do_not_read_inner():
    k = _node_like(facts(), "WITNESSED")
    for inner in ("", "NOT_MEASURED", "0/0/0/0/NONE"):
        assert CR.is_row_5(_node_like(facts(), "WITNESSED", inner=inner)) == CR.is_row_5(k)
        assert CR.is_row_5n(_node_like(facts(PADIC, witnessed=False), "PROBE_ONLY", inner=inner)) == \
            CR.is_row_5n(_node_like(facts(PADIC, witnessed=False), "PROBE_ONLY"))


def _node_like(f, verdict, inner=""):
    return _record(probe_verdict=verdict, source="check-built", label_v3=f["label_v3"],
                   examined_full=f["examined_full"],
                   open_columns=tuple(f["open_columns"]) if f["open_columns"] is not None else None, inner=inner)


# ---------------------------------------------------------------- 6. probe-negation; 7. prove/3
def test_probe_negation_json_and_line_carry_inner(monkeypatch):
    f = {"examined": "UNEXAMINED(0 of 2)", "examined_full": "2/2", "label_kind": "OPEN", "label_v3": "x | y",
         "inner": "0/0/0/0/NONE"}
    monkeypatch.setattr(KernelPipeline, "full_reading", staticmethod(lambda *a, **k: ("ok", f, "")))
    rc, out, err, _ = PF.run(monkeypatch)
    assert json.loads(out)["inner"] == "0/0/0/0/NONE" and "; inner 0/0/0/0/NONE" in PF._lines(err)[0]
    assert rc == 0


def test_probe_negation_inner_is_null_when_not_run(monkeypatch):
    monkeypatch.setattr(KernelPipeline, "full_reading", staticmethod(lambda *a, **k: ("not-run", None, "stub")))
    rc, out, _err, _ = PF.run(monkeypatch)
    assert json.loads(out)["inner"] is None


def test_prove_3s_vacuity_keys_are_unchanged():
    v = cli._vacuity_json({k: 1 for k in ("label_version", "outcome", "label", "columns", "examined", "witness",
                                          "counterexample", "inner", "S3_HEAD")})
    assert tuple(v) == ("label_version", "outcome", "label", "columns", "examined", "witness", "counterexample")


def test_door_b_vacuity_inner_reads_a_measured_tele():
    from dataclasses import replace
    s3 = kc.s3_of("BernoulliInequality.bernoulli_k2")
    tele = replace(kc.tele_of("BernoulliInequality.bernoulli_k2"), inner=(0, 0, 0, 0, "NONE"))
    assert door_b_vacuity(theorem="BernoulliInequality.bernoulli_k2", s3=s3, tele=tele)["inner"] == "0/0/0/0/NONE"
