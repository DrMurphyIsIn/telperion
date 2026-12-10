"""K-5 D-K5-5 (the user's decision of 12-09; K5_DK55_NOTE v0.1 af822459; bb 054d3c2d Q-1, Q-2, k-1): a theorem with
no hypotheses (examined_full N/A(no hypotheses)) passes without a signoff: the island table no longer fails it, and
the missions pass table has row 5n. Row 5n keeps the missions' strictness (Q-1): N/A, label OPEN, open columns only
V4=PROBE_ONLY and V9=UNDECLARED (V9 present), by the list and the text, probe PROBE_ONLY or WITNESSED (Q-2). A record
with no text key (V1=NOT_RUN) or a falsifier column open is row 6 and needs a signoff. No Lean.
K-5 (C) (12-09, tests/test_k5_dk55c.py): no check-built record passes without a signoff until G-7's descent; row
5n's shape is still read here (it names the record in row 6's message), and the island table is unchanged."""
from __future__ import annotations

import dataclasses
import importlib

import pytest

from k5_check_fixtures import PADIC, SIGNOFF, check_doc, facts
from k5_check_fixtures import check_record as rec
from test_missions_checks import _cli_campaign, _grant, _node

NA = "N/A(no hypotheses)"
PROBE_ONLY = dict(verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY")


def M():
    """missions.check_record, imported per test (so each test, not the collection, fails while a name is absent)."""
    return importlib.import_module("telperion.missions.check_record")


def _with_cols(vac: dict, cols: list) -> dict:
    """`vac` with its open list replaced by `cols`, in the list and in the label's text alike."""
    rest = vac["label_v3"].split(" | ", 1)[1]
    return {**vac, "label_v3": "kernel-checked; open: " + ", ".join(cols) + " | " + rest, "open_columns": list(cols)}


def _rec(tmp_path, capsys, vac, *note, **entry):
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    rc = rec(mroot, tmp_path, check_doc(mroot, vac=vac, **entry), *note)
    return mroot, rc, capsys.readouterr().err


def test_5n_probe_only_with_v4_and_v9_open_is_row_5n_s_shape_and_under_c_needs_a_signoff(tmp_path, capsys):
    vac = facts(PADIC, witnessed=False)
    assert (vac["examined_full"], vac["open_columns"]) == (NA, ["V4=PROBE_ONLY", "V9=UNDECLARED"])
    mroot, rc, err = _rec(tmp_path, capsys, vac, **PROBE_ONLY)
    assert rc == 1 and "row 5n's shape" in err, err
    assert M().is_row_5n(_node(mroot).checks) and not M().is_row_5(_node(mroot).checks)
    from telperion.missions.verify import GateError
    with pytest.raises(GateError, match="row 6"):
        _grant(mroot / "demo")


@pytest.mark.parametrize("cols,needle", [
    (["V1=NOT_RUN", "V4=PROBE_ONLY", "V9=UNDECLARED"], "V1=NOT_RUN"),
    (["F=inconclusive(plausible gave up)", "V4=PROBE_ONLY", "V9=UNDECLARED"], "F=inconclusive"),
    (["V4=PROBE_ONLY"], "V4=PROBE_ONLY"),
], ids=["no-text-key", "falsifier-column", "no-V9"])
def test_n_a_outside_5n_is_row_6_in_ordinary_words_and_passes_with_a_signoff(tmp_path, capsys, cols, needle):
    vac = _with_cols(facts(PADIC, witnessed=False), cols)
    _m, rc, err = _rec(tmp_path, capsys, vac, **PROBE_ONLY)
    assert rc == 1 and "is not row 5 nor row 5n" in err and "row 6" in err and needle in err, err
    _m, rc, err = _rec(tmp_path / "signed", capsys, vac, *SIGNOFF, **PROBE_ONLY)
    assert rc == 0, err


def test_n_a_with_a_vacuous_label_is_still_row_2(tmp_path, capsys):
    vac = {**facts(PADIC, witnessed=False), "label_v3": "VACUOUS | V5=VACUOUS[elab] | UNDECLARED",
           "label_kind": "VACUOUS", "open_columns": None}
    _m, rc, err = _rec(tmp_path, capsys, vac, **PROBE_ONLY)
    assert rc == 1 and "row 2" in err, err


@pytest.mark.parametrize("change,want", [
    (dict(), True),
    (dict(probe_verdict="WITNESSED", open_columns=("V9=UNDECLARED",)), True),
    (dict(examined_full="1/1"), False),
    (dict(probe_verdict="VACUOUS"), False),
    (dict(open_columns=None), False),
    (dict(open_columns=("V9=UNDECLARED", "V4=PROBE_ONLY")), False),
], ids=["probe-only", "witnessed-v9", "n-of-n-is-not-5n", "failing-probe", "null-list", "list-and-text-differ"])
def test_is_row_5n_reads_the_list_and_the_text(tmp_path, capsys, change, want):
    mroot, rc, err = _rec(tmp_path, capsys, facts(PADIC, witnessed=False), *SIGNOFF, **PROBE_ONLY)
    assert rc == 0, err
    k = _node(mroot).checks
    if "open_columns" in change and change["open_columns"] == ("V9=UNDECLARED",):
        change = {**change, "label_v3": k.label_v3.replace("open: V4=PROBE_ONLY, V9=UNDECLARED |",
                                                           "open: V9=UNDECLARED |")}
    assert M().is_row_5n(dataclasses.replace(k, **change)) is want


def test_the_island_table_passes_no_hypotheses():
    from k5_check_fixtures import island_entry

    from telperion import islands
    reg = islands.InnerReading(islands.INNER_NOTHING, "test-reader", "a test reading", "2026-12-10", "0" * 64)
    assert islands.island_table_problem(island_entry(vac=facts(PADIC, witnessed=False)), reg) is None   # G7-8f
    assert "examined_full" in islands.island_table_problem(island_entry(vac=facts(PADIC, witnessed=False),
                                                                        examined_full="ERROR(TELE FAILED)"), reg)
