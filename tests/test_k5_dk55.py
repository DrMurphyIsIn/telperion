"""K-5 D-K5-5 (the user's decision of 12-09; K5_DK55_NOTE v0.1 af822459; bb 054d3c2d Q-1, Q-2, k-1): a theorem with
no hypotheses (examined_full N/A(no hypotheses)) passes without a signoff: the island table no longer fails it, and
the missions pass table has row 5n. Row 5n keeps the missions' strictness (Q-1): N/A, label OPEN, open columns only
V4=PROBE_ONLY and V9=UNDECLARED (V9 present), by the list and the text, probe PROBE_ONLY or WITNESSED (Q-2). A record
with no text key (V1=NOT_RUN) or a falsifier column open is row 6 and needs a signoff. No Lean."""
from __future__ import annotations

import dataclasses
import importlib

import pytest

from k5_check_fixtures import PADIC, SIGNOFF, check_doc, facts
from k5_check_fixtures import check_record as rec
from test_missions_checks import _cli_campaign, _grant, _node

NA = "N/A(no hypotheses)"
PROBE_ONLY = dict(verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY")
MEANS = ("N/A(no hypotheses) means the full telescope found no hypothesis after unfolding what Lean unfolds by "
         "default; a hypothesis hidden behind a definition it does not unfold is not counted. The statement's "
         "read-back is the control for that.")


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


def test_5n_probe_only_with_v4_and_v9_open_passes_without_a_signoff_and_is_granted(tmp_path, capsys):
    vac = facts(PADIC, witnessed=False)
    assert (vac["examined_full"], vac["open_columns"]) == (NA, ["V4=PROBE_ONLY", "V9=UNDECLARED"])
    mroot, rc, err = _rec(tmp_path, capsys, vac, **PROBE_ONLY)
    assert rc == 0, err
    assert M().is_row_5n(_node(mroot).checks) and not M().is_row_5(_node(mroot).checks)
    assert _grant(mroot / "demo").status == "proved"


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
    mroot, rc, err = _rec(tmp_path, capsys, facts(PADIC, witnessed=False), **PROBE_ONLY)
    assert rc == 0, err
    k = _node(mroot).checks
    if "open_columns" in change and change["open_columns"] == ("V9=UNDECLARED",):
        change = {**change, "label_v3": k.label_v3.replace("open: V4=PROBE_ONLY, V9=UNDECLARED |",
                                                           "open: V9=UNDECLARED |")}
    assert M().is_row_5n(dataclasses.replace(k, **change)) is want


def test_the_island_table_passes_no_hypotheses():
    from k5_check_fixtures import island_entry

    from telperion import islands
    assert islands.island_table_problem(island_entry(vac=facts(PADIC, witnessed=False))) is None
    assert "examined_full" in islands.island_table_problem(island_entry(vac=facts(PADIC, witnessed=False),
                                                                        examined_full="ERROR(TELE FAILED)"))


def test_k_1_the_meaning_of_no_hypotheses_is_said_where_a_person_reads_it(monkeypatch, capsys):
    from telperion import cli, islands
    assert M().NO_HYPOTHESES_MEANS == MEANS
    assert MEANS in " ".join(islands.island_table_problem.__doc__.split())
    monkeypatch.setenv("COLUMNS", "1000")                # argparse would wrap (and may break at a hyphen)
    with pytest.raises(SystemExit) as ei:
        cli.main(["mission", "checks-record", "--help"])
    assert ei.value.code == 0
    assert MEANS in " ".join(capsys.readouterr().out.split())
