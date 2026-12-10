"""G7-2b (G7_2b_NOTE v0.1 384d260f, FIT to RED by bb 3834703f): i-1, a bound on the INNER walk's breadth
(INNER_MAX_GROUPS, checked before FALSE runs; past it one UNOPENED and the walk stops everywhere); i-3, ISLAND_LIMIT
says what the island table reads at this commit. No Lean: the text is read as text."""
from __future__ import annotations

import re

from telperion import cli, islands
from telperion.kernel import telescope as T
from telperion.missions import check_record

SRC = T.render_tele_section("TpK.t", "Tele_1")
ISLAND = ("The island table reads the label as check-built gives it on the registered challenge's statements (the "
          "statements-only object), the INNER reading included. A theorem passes unread only when nothing is inside "
          "its conclusion; any other reading passes only when a named reader registered it, and the replay must equal "
          "it. The reader's line is text a person typed, not a check. The table has no signoff.")   # G7-I


def _flat(s: str) -> str:
    return " ".join(s.split())


def _def(name: str) -> str:
    b = SRC.split("namespace TelperionInner", 1)[1].split("end TelperionInner", 1)[0]
    m = re.search(rf"(?m)^(?:partial )?def {re.escape(name)}\b", b)
    assert m, name
    return b[m.start():].split("\n\n", 1)[0]


# ---------------------------------------------------------------- i-1: INNER_MAX_GROUPS
def test_the_group_bound_is_one_number_in_python_the_lean_text_and_label_limit():
    assert T.INNER_MAX_GROUPS == 16
    assert re.search(r"(?m)^def maxGroups : Nat := (\d+)$", SRC).group(1) == str(T.INNER_MAX_GROUPS)
    for text in (check_record.LABEL_LIMIT, cli._LABEL_LIMIT):
        assert f"more than {T.INNER_MAX_GROUPS} hypothesis groups" in text


def test_acc_carries_the_stopped_flag():
    assert "stopped : Bool := false" in SRC.split("structure Acc where", 1)[1].split("\n\n", 1)[0]


def test_walk_returns_at_once_once_stopped():
    w = _def("walk")
    body = w.split(":= do\n", 1)[1]
    assert body.lstrip().startswith("if (← acc.get).stopped then return")


def test_the_cap_is_checked_before_false_runs():
    w = _def("walk")
    cap = w.index("if (← acc.get).g ≥ maxGroups then")
    stop = w[cap:cap + 160]
    assert "acc.modify fun a => { a with u := a.u + 1, stopped := true }" in stop and "return" in stop
    assert w.index("if grp > 0 then") < cap < w.index("falseStatus lps chain ctr")
    assert w.count("falseStatus") == 1


# ---------------------------------------------------------------- i-3: ISLAND_LIMIT
def test_island_limit_is_bbs_sentence_in_both_copies():
    assert islands.ISLAND_LIMIT == ISLAND and cli._ISLAND_LIMIT == ISLAND


def test_the_island_docstring_says_what_holds_now():
    doc = _flat(islands.island_table_problem.__doc__)
    assert ISLAND in doc
    assert "does not look inside a conclusion" not in doc and "passes this table" not in doc
