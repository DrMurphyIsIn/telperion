"""K-5 K5-3a: `mission checks-record --check-json` and the pass table of a check-built [checks] record (K5_NOTE v0.4
sections 3.3 and 3.4; K5_3a_NOTE v0.1; bb n-2, e-3, w-1, w-2, w-3, c-2; bb's split ruling bba79e67). No Lean.

K5-3b: the three-JSON form is refused (exit 10); the helper moved to tests/k5_check_fixtures.py (bb m-4); the
tests that used the three-JSON path as a baseline compare with the record it wrote (test_missions_checks._rec, the
same values; K5_3b RED console). Every rule of the join is held on the one-JSON path
by its own test, and every row of the pass table. The vacuity keys of the check JSONs below are door_b_vacuity's
real output on the corpus' recorded S3 and TELE results (tests/k3_corpus_v3.py), not hand-written labels, except
where a test names a synthetic label."""
from __future__ import annotations

import dataclasses
import importlib
from pathlib import Path

import pytest

from k5_check_fixtures import (BERN, FPRINT, HANDELMAN, OLEAN, PADIC, REAL, REFL, SIGNOFF, SOSREF,  # noqa: F401
                               art_path as _art, check_doc, facts)
from k5_check_fixtures import check_record as rec  # noqa: F401
from k5_check_fixtures import write_doc as _write  # noqa: F401
from telperion.kernel.check_json import read_check_json
from telperion.missions.schema import ChecksRecord, SchemaError, load_node, save_node
from test_missions_checks import (_art_sha, _cli, _cli_campaign, _grant, _grant_campaign, _node, _rec,  # noqa: F401
                                  _with_checks, _write_jsons)


def M():
    """missions.check_record, imported per test (so each test, not the collection, fails while it is absent)."""
    return importlib.import_module("telperion.missions.check_record")


def _problem(mroot: Path, **change) -> str:
    """checks_problem of the node with its recorded [checks] changed by `change`."""
    from telperion.missions.provenance import checks_problem
    n = _node(mroot)
    return checks_problem(mroot / "demo", dataclasses.replace(n, checks=dataclasses.replace(n.checks, **change)))


# ---------------------------------------------------------------- m-4: the helper's default
def test_the_default_object_reads_strictly_and_is_row_5(tmp_path):
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot)
    assert read_check_json(doc) == doc                               # G7-3: the reader returns a copy
    assert M().target_entry(doc, "lemma_ck") is doc["theorems"]["lemma_ck"]
    assert rec(mroot, tmp_path, doc, *SIGNOFF) == 0                  # (C): row 5's shape passes only signed
    assert M().is_row_5(_node(mroot).checks)


# ---------------------------------------------------------------- the forms
def test_check_json_records_a_check_built_record(tmp_path):
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot)
    assert rec(mroot, tmp_path, doc, *SIGNOFF) == 0
    n = _node(mroot)
    c, f = n.checks, doc["theorems"]["lemma_ck"]
    assert (c.source, c.label_v3, c.examined_full, c.open_columns) == \
        ("check-built", f["label_v3"], f["examined_full"], ("V9=UNDECLARED",))
    assert (c.probe_verdict, c.closure_verdict, c.closure_isolated, c.toolchain_status) == \
        ("WITNESSED", "PASS", True, "")
    assert (c.statement_fingerprint, c.olean_sha256, c.axioms, c.theorem) == (FPRINT, OLEAN, ("propext",), "lemma_ck")
    assert c.artifact_sha256 == doc["source_sha256"] and n.status == "open" and n.updated == c.date


@pytest.mark.parametrize("extra", [("--probe-json", "x.json"), ("--closure-json", "x.json"),
                                   ("--fingerprint-json", "x.json")], ids=["probe", "closure", "fingerprint"])
def test_a_mixed_form_is_refused(tmp_path, extra, capsys):
    """K5-3b: any three-JSON flag, with --check-json too, is the old form: exit 10 naming --check-json."""
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *extra) == 10
    assert _node(mroot).checks is None and "--check-json" in capsys.readouterr().err


def test_a_partial_three_json_form_is_refused(tmp_path):
    mroot = _cli_campaign(tmp_path)
    paths = _write_jsons(tmp_path)
    assert _cli(mroot, "checks-record", "Demo_ck", "--campaign", "demo", "--probe-json", str(paths["probe"]),
                "--fingerprint-json", str(paths["fp"])) == 10                  # K5-3b: the old form, refused
    assert _node(mroot).checks is None


def test_no_form_is_refused(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    assert _cli(mroot, "checks-record", "Demo_ck", "--campaign", "demo") == 2
    assert _node(mroot).checks is None and "--check-json" in capsys.readouterr().err


def test_the_three_json_form_is_refused_from_k5_3b(tmp_path, capsys):
    """K5-3b (D-K5-1 (a)): the three-JSON form, complete and valid, writes no new record (it was accepted in K5-3a)."""
    from test_missions_checks import _record
    mroot = _cli_campaign(tmp_path)
    assert _record(mroot, _write_jsons(tmp_path)) == 10
    assert _node(mroot).checks is None and "--check-json" in capsys.readouterr().err


def test_a_check_json_that_is_not_json_is_refused(tmp_path):
    mroot = _cli_campaign(tmp_path)
    p = tmp_path / "check.json"
    p.write_text("{not json\n")
    assert _cli(mroot, "checks-record", "Demo_ck", "--campaign", "demo", "--check-json", str(p)) == 2
    assert _node(mroot).checks is None


# ---------------------------------------------------------------- the strict read and n-2, e-3, w-2, w-3
def _refused(tmp_path, capsys, doc_of, why: str):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, doc_of(mroot)) == 2
    assert _node(mroot).checks is None
    assert why in capsys.readouterr().err


@pytest.mark.parametrize("change,why", [
    (lambda d: {**d, "extra": 1}, "unknown key"),
    (lambda d: {k: v for k, v in d.items() if k != "axioms"}, "lacks key"),
    (lambda d: {**d, "isolated": False}, "not isolated"),
    (lambda d: {**d, "schema": "telperion.check/0"}, "schema"),
], ids=["unknown-key", "missing-key", "not-isolated", "schema"])
def test_the_strict_read_refuses(tmp_path, capsys, change, why):
    _refused(tmp_path, capsys, lambda m: change(check_doc(m)), why)


@pytest.mark.parametrize("top,entry,why", [
    (dict(olean_sha256="D" * 64), {}, "64 lowercase hex"),
    (dict(trusted_env_sha256=None), {}, "trusted_env_sha256 is missing"),      # K5-3b (m-2, M6): null = MISSING
    (dict(source_sha256=None), {}, "source_sha256 is missing"),               # K5-3b (m-2, M6): null = MISSING
    ({}, dict(fingerprint="e" * 63), "64 lowercase hex"),
], ids=["olean-upper", "env-null", "source-null", "fingerprint-short"])
def test_a_malformed_digest_is_refused(tmp_path, capsys, top, entry, why):
    _refused(tmp_path, capsys, lambda m: check_doc(m, top=top, **entry), why)


@pytest.mark.parametrize("verdict,passing,probe", [("WITNESSED", False, "WITNESSED"),
                                                   ("PROBE_ONLY", True, "PROBE_ONLY")])
def test_passing_is_recomputed_from_the_verdict(tmp_path, capsys, verdict, passing, probe):
    _refused(tmp_path, capsys, lambda m: check_doc(m, verdict=verdict, passing=passing, probe_verdict=probe),
             "disagrees with verdict")


@pytest.mark.parametrize("probe", ["UNEXAMINED", None])
def test_an_old_verdict_outside_the_five_is_refused(tmp_path, capsys, probe):
    _refused(tmp_path, capsys, lambda m: check_doc(m, probe_verdict=probe), "is not one of")


def test_a_label_kind_outside_the_six_is_refused(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: check_doc(m, label_kind="PASS"), "label_kind 'PASS' is not one of")


def test_a_label_kind_disagreeing_with_the_label_is_refused(tmp_path, capsys):
    """w-2: the kind is recomputed from label_v3; FULL beside an OPEN label is a refusal, not a FULL."""
    _refused(tmp_path, capsys, lambda m: check_doc(m, label_kind="FULL"), "disagrees with label_v3")


@pytest.mark.parametrize("cols", [[], ["V1=NOT_RUN", "V9=UNDECLARED"]], ids=["empty", "two"])
def test_open_columns_disagreeing_with_the_label_are_refused(tmp_path, capsys, cols):
    _refused(tmp_path, capsys, lambda m: check_doc(m, open_columns=cols), "disagree with label_v3")


# ---------------------------------------------------------------- which composite verdicts make a record (Q-a)
@pytest.mark.parametrize("verdict", ["ERROR", "ERROR(INFRA)", "ERROR(binding)", "ERROR(axioms)",
                                     "ERROR(fingerprint)", "REFUSED(no olean)", "AXIOMS_UNCLEAN", "UNEXAMINED"])
def test_a_check_that_did_not_complete_is_refused(tmp_path, capsys, verdict):
    """ERROR(binding) included: probe WITNESSED, the witnessed run not bound, never row 5."""
    _refused(tmp_path, capsys, lambda m: check_doc(m, verdict=verdict, passing=False), f"verdict {verdict}")


def test_a_verdict_disagreeing_with_the_old_verdict_is_refused(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: check_doc(m, verdict="VACUOUS", passing=False), "probe_verdict")


def test_audit_fail_is_recorded_as_closure_fail(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, verdict="AUDIT_FAIL", passing=False)) == 1
    assert _node(mroot).checks.closure_verdict == "FAIL"


# ---------------------------------------------------------------- the join's rules on this path
def test_i1_a_target_that_is_not_the_registered_theorem_is_refused(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot)
    doc["theorems"]["helper"] = doc["theorems"]["lemma_ck"]
    assert rec(mroot, tmp_path, doc, "--target", "helper") == 2
    assert _node(mroot).checks is None and "registered theorem" in capsys.readouterr().err


def test_i1_a_json_without_the_registered_theorem_is_refused(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: {**check_doc(m), "theorems": {"helper": check_doc(m)["theorems"]["lemma_ck"]}},
             "no theorem 'lemma_ck'")


def test_ruling_12_a_source_that_is_not_the_artifact_is_refused(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: check_doc(m, top=dict(source_sha256="a" * 64)), "source_sha256")


def test_task_6_a_fingerprint_that_is_not_the_frozen_one_is_refused(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: check_doc(m, fingerprint="c" * 64), "statement fingerprint mismatch")


def test_task_6_a_fingerprint_under_another_trusted_env_is_refused(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: check_doc(m, top=dict(trusted_env_sha256="8" * 64)), "trusted env")


def test_task_6_no_frozen_fingerprint_is_refused(tmp_path, capsys):
    mroot = tmp_path / "missions"
    _grant_campaign(mroot, created="2026-10-29", campaign="demo")
    assert rec(mroot, tmp_path, check_doc(mroot)) == 2
    assert _node(mroot).checks is None and "statement fingerprint not frozen" in capsys.readouterr().err


@pytest.mark.parametrize("top,entry,why", [
    (dict(axioms=["propext", "TpBad.bad"]), {}, "non-standard axioms"),
    ({}, dict(audit_axioms=["Classical.choice"]), "closure audit's axioms"),
    (dict(axioms=None), {}, "axioms"),
], ids=["unclean", "audit-not-subset", "null"])
def test_i3_the_replay_axioms(tmp_path, capsys, top, entry, why):
    _refused(tmp_path, capsys, lambda m: check_doc(m, top=top, **entry), why)


# ---------------------------------------------------------------- the pass table, row by row
def test_row_1_a_record_without_a_label_fails(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert "row 1" in _problem(mroot, label_v3="", note="signoff: x")
    assert "row 1" in _problem(mroot, examined_full="", note="signoff: x")


@pytest.mark.parametrize("label", ["VACUOUS | V1=VACUOUS[text] | UNDECLARED", "FALSE (refuted) | F: x | UNDECLARED",
                                   "INCONSISTENT | proved False: V8=INCONSISTENT | UNDECLARED",
                                   "ERROR | no vacuity facts | UNDECLARED"],
                         ids=["VACUOUS", "REFUTED", "INCONSISTENT", "ERROR"])
def test_row_2_a_failing_label_kind_fails_even_signed_off(tmp_path, label):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert "row 2" in _problem(mroot, label_v3=label, open_columns=None, note="signoff: x")


def test_row_2_a_vacuous_label_beside_a_witnessed_probe_fails(tmp_path):
    """Real: the declaration in the file is reflexive (V1 VACUOUS[text]); the old probe says WITNESSED."""
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, vac=facts(decl=REFL)), *SIGNOFF) == 1
    assert _node(mroot).checks.label_v3.startswith("VACUOUS")


@pytest.mark.parametrize("probe", ["VACUOUS", "REFUTED", "ERROR"])
def test_row_3_a_failing_old_verdict_fails_even_signed_off(tmp_path, probe):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert "row 3" in _problem(mroot, probe_verdict=probe, note="signoff: x")


@pytest.mark.parametrize("change,why", [(dict(closure_isolated=False), "not isolated"),
                                        (dict(artifact_sha256="a" * 64), "artifact on disk")],
                         ids=["not-isolated", "stale"])
def test_row_4_closure_or_a_stale_artifact_fails(tmp_path, change, why):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert why in _problem(mroot, note="signoff: x", **change)


def test_row_5_then_grant_closes_the_loop(tmp_path):
    """(C): row 5's shape passes only with a signoff (unsigned: tests/test_k5_dk55c.py); then the grant."""
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert _grant(mroot / "demo").status == "proved"


@pytest.mark.parametrize("signed", [False, True], ids=["unsigned", "signed"])
def test_row_6_probe_only_needs_a_signoff(tmp_path, signed):
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY")
    assert rec(mroot, tmp_path, doc, *(SIGNOFF if signed else ())) == (0 if signed else 1)


@pytest.mark.parametrize("signed", [False, True], ids=["unsigned", "signed"])
def test_row_6_another_open_column_needs_a_signoff(tmp_path, signed):
    """Real: no declaration in the text, so V1=NOT_RUN is open beside V9."""
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, vac=facts(decl=None)), *(SIGNOFF if signed else ())) == \
        (0 if signed else 1)


def test_w_1_row_5_reads_examined_full_not_examined(tmp_path):
    """Real: the old probe examined 0 of 2 (UNEXAMINED), the full telescope 2/2: row 5's shape (it passes only signed,
    (C))."""
    v = facts(HANDELMAN)
    assert v["examined"] == "UNEXAMINED(0 of 2)" and v["examined_full"] == "2/2"
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, vac=v), *SIGNOFF) == 0
    assert M().is_row_5(_node(mroot).checks)


def test_w_1_examined_n_of_n_does_not_make_row_5(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert "row 6" in _problem(mroot, examined_full="1/2", note="")


def test_q_c_no_hypotheses_is_row_5n(tmp_path):
    """Real: examined_full N/A(no hypotheses) is not n of n (not row 5); with V9 alone open it has row 5n's shape
    (D-K5-5). (C): it passes only with a signoff, like every check-built record."""
    v = facts(PADIC)
    assert v["examined_full"] == "N/A(no hypotheses)" and v["open_columns"] == ["V9=UNDECLARED"]
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, vac=v)) == 1
    assert M().is_row_5n(_node(mroot).checks)
    signed = _cli_campaign(tmp_path / "signed")
    assert rec(signed, tmp_path / "signed", check_doc(signed, vac=v), *SIGNOFF) == 0


@pytest.mark.parametrize("signed", [False, True], ids=["unsigned", "signed"])
def test_w_3_a_null_open_columns_is_never_row_5(tmp_path, signed):
    """Real: a refutation shape's OPEN label, open_columns null."""
    v = facts(SOSREF)
    assert v["label_kind"] == "OPEN" and v["open_columns"] is None
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, vac=v), *(SIGNOFF if signed else ())) == (0 if signed else 1)


def test_w_3_a_null_list_beside_row_5_text_is_not_row_5(tmp_path):
    """A refutation shape's label can read like row 5's; with a null list it is row 6."""
    mroot = _cli_campaign(tmp_path)
    label = "kernel-checked; open: V9=UNDECLARED | UNDECLARED | shape=refutation(False-form)"
    vac = {**facts(), "label_v3": label, "open_columns": None}
    assert rec(mroot, tmp_path, check_doc(mroot, vac=vac)) == 1
    assert not M().is_row_5(_node(mroot).checks)


def test_a_full_label_is_row_6_with_a_disagreement_line(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    label = "verified, non-vacuous | UNDECLARED | V3=PROBE_ONLY examined 1/1"
    vac = {**facts(), "label_v3": label, "label_kind": "FULL", "open_columns": []}
    assert rec(mroot, tmp_path, check_doc(mroot, vac=vac)) == 1
    assert "label FULL under author None: not expected" in capsys.readouterr().err
    assert rec(mroot, tmp_path, check_doc(mroot, vac=vac), *SIGNOFF) == 0


# ---------------------------------------------------------------- c-2: the record on disk
def test_old_checks_record_bytes_unchanged(tmp_path):
    """A pre-K-5 [checks] table loads, reads as source three-replays (""), and saves byte-identically."""
    mroot = _cli_campaign(tmp_path)
    root = mroot / "demo"
    _with_checks(root, _rec(_art_sha(root, _node(mroot))))           # K5-3b: the record the three-JSON path wrote
    p = mroot / "demo" / "nodes" / "Demo_ck.toml"
    before = p.read_bytes()
    for key in ("source", "label_v3", "examined_full", "open_columns"):
        assert f"{key} =" not in before.decode()
    n = load_node(p)
    assert n.checks.source == ""
    q = tmp_path / "again.toml"
    save_node(n, q)
    assert q.read_bytes() == before


def test_the_new_fields_round_trip_and_are_written_only_when_set(tmp_path):
    from telperion.missions.schema import _doc_to_node, _node_to_doc
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    n = _node(mroot)
    doc = _node_to_doc(n)
    assert {"source", "label_v3", "examined_full", "open_columns"} <= set(doc["checks"])
    assert _doc_to_node(doc, tmp_path / "n.toml").checks == n.checks
    m = dataclasses.replace(n, checks=dataclasses.replace(n.checks, open_columns=None))
    assert "open_columns" not in _node_to_doc(m)["checks"]
    assert _doc_to_node(_node_to_doc(m), tmp_path / "n.toml").checks == m.checks


def test_a_source_other_than_check_built_is_refused():
    with pytest.raises(SchemaError, match="source"):
        ChecksRecord(date="2026-12-08", artifact_sha256="b" * 64, olean_sha256=OLEAN, probe_verdict="WITNESSED",
                     closure_verdict="PASS", statement_fingerprint=FPRINT, source="three-replays")


# ---------------------------------------------------------------- the control (v0.4 section 4)
def test_the_record_equals_the_three_json_record_field_by_field(tmp_path):
    """From the same values, the record from one check JSON equals the record the three-JSON path wrote (K5-3b:
    test_missions_checks._rec, whose values the K5_3b RED console shows equal to that path's output at 73b9ca8),
    every field except the date and the four new ones."""
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0            # (C): signed, on both paths
    rb = dataclasses.asdict(_node(mroot).checks)
    ra = dataclasses.asdict(_rec(_art_sha(mroot / "demo", _node(mroot)), note=SIGNOFF[1]))
    new = ("date", "source", "label_v3", "examined_full", "open_columns", "inner")         # G7-3: inner
    assert {k: v for k, v in ra.items() if k not in new} == {k: v for k, v in rb.items() if k not in new}
    assert [ra[k] for k in new[1:]] == ["", "", "", None, ""] and rb["inner"] == "NOT_MEASURED"


# ---------------------------------------------------------------- bb 6e92b655: Q-c in words, x-2, x-4 (K5-3a2)
@pytest.mark.parametrize("value", ["3/4", "1/1 examined", "0/0", ""], ids=["3of4", "trailing-word", "0of0", "empty"])
def test_x_2_the_strict_read_refuses_an_unregistered_examined_full(tmp_path, capsys, value):
    _refused(tmp_path, capsys, lambda m: check_doc(m, examined_full=value), "examined_full")


@pytest.mark.parametrize("value", ["ERROR", "ERROR(TELE FAILED)"], ids=["bare", "with-why"])
def test_x_2_the_registered_error_forms_pass_the_read_and_are_not_row_5(tmp_path, value):
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot, examined_full=value)) == 1
    assert _node(mroot).checks.examined_full == value


@pytest.mark.parametrize("value", ["ERROR", "3/4", "1/1 examined"], ids=["ERROR", "3of4", "trailing-word"])
def test_x_2_row_5_takes_only_n_of_n(tmp_path, value):
    """On a record (a file a caller can edit too), row 5 takes examined_full only as a whole n/n, n >= 1. (N/A(no
    hypotheses) has row 5n's shape since D-K5-5: tests/test_k5_dk55.py.)"""
    mroot = _cli_campaign(tmp_path)
    assert rec(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    n = _node(mroot)
    assert not M().is_row_5(dataclasses.replace(n.checks, examined_full=value))
    assert "row 6" in _problem(mroot, examined_full=value, note="")


def test_q_c_says_why_in_words(tmp_path, capsys):
    """D-K5-5: an N/A record outside row 5n (here no text key: V1=NOT_RUN open) gets row 6's ordinary words."""
    mroot = _cli_campaign(tmp_path)
    vac = facts(PADIC, decl=None, witnessed=False)
    assert vac["open_columns"] == ["V1=NOT_RUN", "V4=PROBE_ONLY", "V9=UNDECLARED"]
    capsys.readouterr()
    assert rec(mroot, tmp_path, check_doc(mroot, vac=vac, verdict="PROBE_ONLY", passing=False,
                                          probe_verdict="PROBE_ONLY")) == 1
    err = capsys.readouterr().err
    assert "is not row 5 nor row 5n" in err and "examined N/A(no hypotheses)" in err and "row 6" in err, err


@pytest.mark.parametrize("probe,note", [("WITNESSED", SIGNOFF), ("PROBE_ONLY", SIGNOFF)], ids=["witnessed", "signed"])
def test_x_4_the_grant_decision_equals_where_both_paths_can_pass(tmp_path, probe, note):
    """The control's second half: on the rows where both paths can pass (WITNESSED under the old rule against
    row 5; PROBE_ONLY with a signoff against row 6 signed), `proved` is granted on both. K-5 (C): the check-built
    path passes only signed, so both ids carry the signoff."""
    a, b = tmp_path / "a", tmp_path / "b"
    ma, mb = _cli_campaign(a), _cli_campaign(b)
    _with_checks(ma / "demo", _rec(_art_sha(ma / "demo", _node(ma)), probe=probe,     # K5-3b: the old path's record
                                   note=note[1] if note else ""))
    assert rec(mb, b, check_doc(mb, verdict=probe, passing=probe == "WITNESSED", probe_verdict=probe), *note) == 0
    assert (_grant(ma / "demo").status, _grant(mb / "demo").status) == ("proved", "proved")


# ---------------------------------------------------------------- y-1 (bb 63399a9f), K5-3b's first item
@pytest.mark.parametrize("status,verdict", [("FAILED", "WITNESSED"), ("TIMEOUT", "AUDIT_FAIL")],
                         ids=["failed-witnessed", "timeout-audit-fail"])
def test_y_1_a_recorded_verdict_beside_a_replay_that_did_not_end_ok_is_refused(tmp_path, capsys, status, verdict):
    """check_built gives a recordable verdict only when the composite ended OK (pipeline._verdict rows 1-3b)."""
    _refused(tmp_path, capsys, lambda m: check_doc(m, top=dict(replay_status=status), verdict=verdict,
                                                   passing=verdict == "WITNESSED"), "replay_status")


def test_y_1_mirror_a_verdict_of_the_refused_classes_is_still_refused_for_its_verdict(tmp_path, capsys):
    _refused(tmp_path, capsys, lambda m: check_doc(m, top=dict(replay_status="ERROR"), verdict="ERROR(INFRA)",
                                                   passing=False), "verdict ERROR(INFRA)")


def test_y_1_mirror_the_default_object_with_replay_status_ok_records(tmp_path):
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot)
    assert doc["replay_status"] == "OK"
    assert rec(mroot, tmp_path, doc, *SIGNOFF) == 0 and _node(mroot).checks.source == "check-built"
