"""K-5 (C) (the user's choice of 12-09; K5_DK55C_NOTE v0.2; bb REVIEW_K5_DK55C_NOTE_v0.1 7305c96e c-1 to c-4, ruling
c53943d7): until the vacuity telescope examines implications inside the conclusion (G-7; the K-5 v5 block's K2b), no
check-built mission record passes without a reviewer's signoff. Row 5's and row 5n's shapes are still read (to name
them) and go to row 6. The island table is unchanged and says its limit. LABEL_LIMIT is written where a person reads
it. No Lean."""
from __future__ import annotations

import importlib

import pytest

from k5_check_fixtures import PADIC, SIGNOFF, check_doc, facts
from k5_check_fixtures import check_record as rec
from test_missions_checks import _cli_campaign, _grant, _node

LIMIT = ("The vacuity label examines the hypotheses it reaches by unfolding the module's own definitions at the head "
         "and opening the statement's binders, and, where the INNER reading was made, inside the conclusion: it opens "
         "implications and for-alls, the fields of a one-constructor structure (a user structure, an and, an iff, an "
         "exists) and library definitions one step at a time, except the relations it reads whole (LE.le, LT.lt, "
         "GE.ge, GT.gt, Eq, HEq, Dvd.dvd, and membership outside a Set), whose arguments it reads in depth. It does "
         "not open, and reports UNREACHED: an or and any other inductive with more than one constructor, a proposition "
         "the module itself declares, unless it is a structure or a definition, a head that is a projection of a "
         "structure term or any other term that is not a constant or a variable, a variable inside the conclusion "
         "whose type Lean cannot show inhabited, a subset of two sets, a predicate or a set passed as an argument, a "
         "proposition or a predicate anywhere inside a relation's arguments (an if's condition: such a statement reads "
         "UNREACHED even when the condition can hold, so UNREACHED is not read as 'suspect'; a decide; a filter's "
         "test) or a constant of the module's own there or in its instance, a proof field that a later field depends "
         "on, more than 16 hypothesis groups, and anything deeper than 64 steps. It reads as nothing inside, and does "
         "not examine: a relation whose meaning comes from a library instance (the order on functions over an empty "
         "index, a finite subset over an empty element type, a limit along the bottom filter), a value that is junk by "
         "convention (division by zero, truncated subtraction), functions, finite sets and sums over an empty index, "
         "and a statement true for a trivial reason. It notes, and does not examine, the outer instance arguments and "
         "types that V5 skips, so an instance argument whose class cannot hold is not seen. A hypothesis group the "
         "tactic does not refute is not shown to be satisfiable, and an iff with an unsatisfiable side reads vacuous. "
         "The read-back is the control.")   # G7-8g; G7-8i (the head item)
G7 = ("every check-built mission record needs a signoff ('signoff: <who>' in the [checks] note); the INNER reading is "
      "recorded and shown")   # G7-8g2 (bb's ruling (A))
ISLAND = ("The island table reads the label as check-built gives it on the registered challenge's statements (the "
          "statements-only object), the INNER reading included. Every registered theorem needs a reading registered by "
          "a named reader, and the replay must equal it; a theorem with no registered reading is refused. The reader's "
          "line is text a person typed, not a check. The table has no signoff.")   # G7-I, G7-8f
PROBE_ONLY = dict(verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY")


def M():
    """missions.check_record, imported per test (so each test, not the collection, fails while a name is absent)."""
    return importlib.import_module("telperion.missions.check_record")


def _flat(s: str) -> str:
    return " ".join(s.split())


def _granted(mroot) -> bool:
    """The grant decision: True when `proved` is granted; False when the gate refuses (it raises GateError)."""
    from telperion.missions.verify import GateError
    try:
        return _grant(mroot / "demo").status == "proved"
    except GateError as exc:
        assert G7 in _flat(str(exc)), exc
        return False


SHAPES = {"row-5": (lambda: None, {}, "row 5's shape"),
          "row-5n": (lambda: facts(PADIC, witnessed=False), PROBE_ONLY, "row 5n's shape")}


@pytest.mark.parametrize("signed", [False, True], ids=["unsigned", "signed"])
@pytest.mark.parametrize("shape", ["row-5", "row-5n"])
def test_c_3_a_row_5_or_5n_record_passes_only_signed_and_the_grant_agrees(tmp_path, capsys, shape, signed):
    vac, entry, words = SHAPES[shape]
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    rc = rec(mroot, tmp_path, check_doc(mroot, vac=vac(), **entry), *(SIGNOFF if signed else ()))
    err = capsys.readouterr().err
    k = _node(mroot).checks
    assert (M().is_row_5(k), M().is_row_5n(k)) == ((True, False) if shape == "row-5" else (False, True))
    if signed:
        assert rc == 0, err
    else:
        assert rc == 1 and words in err and G7 in _flat(err) and "(row 6)" in err, err
    assert _granted(mroot) is signed


def test_c_1_the_row_6_message_says_the_rule_once_then_label_limit_from_the_constant(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    assert rec(mroot, tmp_path, check_doc(mroot)) == 1
    err = _flat(capsys.readouterr().err)
    assert err.count(G7) == 1 and G7 + ". " + LIMIT in err, err      # G7-4: the rule (no "G-7" in it) once


def test_label_limit_is_bb_s_sentence():
    assert M().LABEL_LIMIT == LIMIT
    assert not hasattr(M(), "NO_HYPOTHESES_MEANS")


def _help(monkeypatch, capsys, *argv) -> str:
    from telperion import cli
    monkeypatch.setenv("COLUMNS", "100000")   # argparse would wrap (and may break at a hyphen); G7-2b: 1000 < help
    with pytest.raises(SystemExit) as ei:
        cli.main([*argv, "--help"])
    assert ei.value.code == 0
    return _flat(capsys.readouterr().out)


@pytest.mark.parametrize("argv", [("mission", "checks-record"), ("check-built",), ("probe-negation",)],
                         ids=["checks-record", "check-built", "probe-negation"])
def test_label_limit_is_in_the_help(monkeypatch, capsys, argv):
    assert LIMIT in _help(monkeypatch, capsys, *argv)


def test_the_note_help_says_a_check_built_record_needs_a_signoff(monkeypatch, capsys):
    assert "a check-built record passes only with 'signoff: <who>' here (G-7)" in \
        _help(monkeypatch, capsys, "mission", "checks-record")


def test_c_4_the_island_side_says_its_limit(monkeypatch, capsys):
    from telperion import islands
    doc = _flat(islands.island_table_problem.__doc__)
    assert LIMIT in doc and ISLAND in doc
    out = _help(monkeypatch, capsys, "island", "record-replay")
    assert LIMIT in out and ISLAND in out
    assert islands.ISLAND_LIMIT == ISLAND


@pytest.mark.parametrize("where", ["label_v3", "label_v3_parts"])
def test_label_limit_is_in_label_v3_s_documentation(where):
    from telperion import vacuity_battery as vb
    assert LIMIT in _flat(getattr(vb, where).__doc__)


def test_c_2_door_b_vacuity_says_what_its_count_reaches():
    from telperion import door_b_vacuity as dbv
    doc = _flat(dbv.__doc__)
    assert "every hypothesis that the full telescope reaches" in doc and LIMIT in doc
    assert "every hypothesis of the full telescope" not in doc
