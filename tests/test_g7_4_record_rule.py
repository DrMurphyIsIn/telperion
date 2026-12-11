"""G7-4 (G7_4_NOTE v0.1 c9508200, FIT to RED in a narrower form by bb 0ef80a83; the v0.2 delta is in the RED
console): rows 5g and 5ng as pure predicates (row 5 or 5n, and the INNER reading measured with nothing inside), used
ONLY to name the shape in row 6's message. No rule changes: (C) stands, and G7_RULE says that the INNER reading is
recorded and shown and is not a pass rule (G7-8g2, bb's ruling (A): G7_RULE says "recorded and shown"; that no pass
rule reads it stays said in schema.py and rows_5_6's docstring). Also: the reader refuses inner ERROR beside a
non-ERROR examined_full."""
from __future__ import annotations

import copy
from dataclasses import replace

import pytest

from k5_check_fixtures import PADIC, SOSREF, check_doc, facts
from k5_check_fixtures import check_record as rec
from telperion.kernel import check_json as CJ
from telperion.missions import check_record as CR
from telperion.missions import provenance
from telperion.missions.schema import ChecksRecord
from test_missions_checks import _cli_campaign, _node

RULE = ("every check-built mission record needs a signoff ('signoff: <who>' in the [checks] note); the INNER reading "
        "is recorded and shown")   # G7-8g2 (bb's ruling (A), 55ece604)
NOTHING = "0/0/0/0/NONE"


def _k(f, verdict, inner=""):
    return ChecksRecord(date="2026-12-09", artifact_sha256="a" * 64, olean_sha256="b" * 64, probe_verdict=verdict,
                        closure_verdict="PASS", statement_fingerprint="c" * 64, source="check-built",
                        label_v3=f["label_v3"], examined_full=f["examined_full"],
                        open_columns=tuple(f["open_columns"]) if f["open_columns"] is not None else None, inner=inner)


ROW5 = (facts(), "WITNESSED")
ROW5N = (facts(PADIC, witnessed=False), "PROBE_ONLY")
REFUT = (facts(SOSREF), "WITNESSED")
OTHER = ["", "NOT_MEASURED", "1/1/0/0/FAILED", "0/0/0/1/NONE", "0/0/1/0/NONE", "FAILED", "TIMEOUT", "ERROR",
         "1/2/0/0/PROVED CLEAN"]


# ---------------------------------------------------------------- the predicates
def test_row_5g_is_row_5_with_nothing_inside():
    assert CR.is_row_5(_k(*ROW5)) and CR.is_row_5g(_k(*ROW5, inner=NOTHING))
    assert not CR.is_row_5ng(_k(*ROW5, inner=NOTHING))


def test_row_5ng_is_row_5n_with_nothing_inside():
    assert CR.is_row_5n(_k(*ROW5N)) and CR.is_row_5ng(_k(*ROW5N, inner=NOTHING))
    assert not CR.is_row_5g(_k(*ROW5N, inner=NOTHING))


@pytest.mark.parametrize("inner", OTHER)
def test_any_other_reading_and_both_spellings_of_not_measured_never_qualify(inner):
    assert not CR.is_row_5g(_k(*ROW5, inner=inner)) and not CR.is_row_5ng(_k(*ROW5N, inner=inner))


def test_a_refutation_shape_never_reaches_5g():                    # bb Q-2
    assert not CR.is_row_5(_k(*REFUT)) and not CR.is_row_5g(_k(*REFUT, inner=NOTHING))
    assert not CR.is_row_5ng(_k(*REFUT, inner=NOTHING))


def test_not_row_5_or_5n_never_qualifies_whatever_the_reading():
    k = replace(_k(*ROW5, inner=NOTHING), probe_verdict="PROBE_ONLY")
    assert not CR.is_row_5(k) and not CR.is_row_5g(k)


# ---------------------------------------------------------------- row 6 names the shape; the rule is true
@pytest.mark.parametrize("which,want", [(ROW5, "row 5g's shape"), (ROW5N, "row 5ng's shape")])
def test_row_6_names_the_g7_shape_and_still_fails_unsigned(which, want):
    msg = CR.rows_5_6(_k(*which, inner=NOTHING))
    assert want in msg and "(row 6)" in msg and msg.count(RULE) == 1
    assert msg.index(RULE) < msg.index(CR.LABEL_LIMIT)


def test_g7_rule_is_bbs_sentence():
    assert CR.G7_RULE == RULE


@pytest.mark.parametrize("inner", ["", "NOT_MEASURED", NOTHING])
def test_a_signed_record_passes_and_an_unsigned_one_does_not_whatever_the_reading(inner):
    k = _k(*ROW5, inner=inner)
    assert CR.rows_5_6(replace(k, note="signoff: bb")) == "" and CR.rows_5_6(k) != ""


def test_the_grant_fails_a_5g_record_unsigned(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    assert rec(mroot, tmp_path, check_doc(mroot, inner="0/0/0/0/NONE")) == 1
    err = " ".join(capsys.readouterr().err.split())
    assert "row 5g's shape" in err and RULE in err
    assert "row 5g's shape" in provenance.checks_problem(mroot / "demo", _node(mroot))


def test_gate_version_is_unchanged():
    assert provenance.GATE_VERSION == "2026-12-08.1"


# ---------------------------------------------------------------- the reader: inner ERROR beside a reading
def test_inner_error_beside_a_non_error_examined_full_is_refused(tmp_path):
    d = check_doc(_cli_campaign(tmp_path))
    bad = copy.deepcopy(d)
    bad["theorems"]["lemma_ck"]["inner"] = "ERROR"
    with pytest.raises(CJ.CheckJsonRefused, match="ERROR"):
        CJ.read_check_json(bad)
    ok = copy.deepcopy(d)
    ok["theorems"]["lemma_ck"].update(inner="ERROR", examined_full="ERROR(TELE FAILED)")
    CJ.read_check_json(ok)
