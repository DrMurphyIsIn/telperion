"""G7-8f1 (bb u-1 in REVIEW_G7_8f_22143d0_bb.md, 123993f7): the island table's own lock between the INNER reading and
examined_full. Right after the equality test the table calls the strict read's own rule,
kernel.check_json.inner_problem, on the entry: one source, not a copy. The table's one caller reads the object
strictly first, so no pair refused here comes through that door; the lock holds for any other caller. Each
inconsistent pair is refused by the table called directly, in the strict read's own sentence; each consistent
neighbour passes; an ERROR examined_full still meets the table's own refusal (inner_problem does not judge an ERROR
form)."""
from __future__ import annotations

import pytest

from k5_check_fixtures import island_entry
from telperion import islands
from telperion.kernel import check_json

#: (inner, examined_full, V3FULL or None for island_entry's own): pairs the strict read refuses (test_g7_3_inner_json's
#: CASES), each with a reading the table reaches the lock with
REFUSED = [
    ("0/0/0/0/NONE", "UNREACHED(1 heads not opened)", None),                     # bb's pair: u = 0 forbids UNREACHED
    ("0/0/0/0/NONE", "UNREACHED(inner reading did not finish: TIMEOUT)", None),  # bb's pair: the reading finished
    ("0/0/1/0/NONE", "2/2", None),                                               # u > 0 needs UNREACHED
    ("1/3/0/0/FAILED", "2/2", None),                                             # q inner hypotheses: m/m, m >= q
    ("1/1/0/0/FAILED", "N/A(no hypotheses)", None),                              # q > 0 is never N/A
    ("1/2/0/0/PROVED CLEAN", "2/2", "UNEXAMINED"),                               # a refuted group needs VACUOUS
]
#: each refusal's passing neighbour (as the strict read's CASES pair them)
PASSES = [
    ("0/0/1/0/NONE", "UNREACHED(1 heads not opened)", None),
    ("0/0/0/0/NONE", "1/1", None),
    ("1/3/0/0/FAILED", "3/3", None),
    ("1/1/0/0/FAILED", "1/1", None),
    ("0/0/0/1/NONE", "N/A(no hypotheses)", None),
]


def _entry(inner: str, ex: str, v3: str | None) -> dict:
    e = island_entry(inner=inner, examined_full=ex)
    if v3 is not None:
        e["V3FULL"] = v3
    return e


def _reg(reading: str) -> islands.InnerReading:
    return islands.InnerReading(reading, "test-reader", "a test reading", "2026-12-10", "0" * 64)


@pytest.mark.parametrize("inner,ex,v3", REFUSED)
def test_each_inconsistent_pair_is_refused_by_the_table_called_directly(inner, ex, v3):
    e = _entry(inner, ex, v3)
    why = check_json.inner_problem(e)
    assert why is not None                                              # the strict read refuses it
    assert islands.island_table_problem(e, _reg(inner)) == why          # and so does the table, in its words
    assert islands.island_table_problem(e) == islands.NO_READING        # unregistered: the uniform rule first


@pytest.mark.parametrize("inner,ex,v3", PASSES)
def test_each_consistent_neighbour_passes(inner, ex, v3):
    e = _entry(inner, ex, v3)
    assert check_json.inner_problem(e) is None
    assert islands.island_table_problem(e, _reg(inner)) is None


def test_the_lock_is_the_strict_reads_own_function(monkeypatch):
    e = island_entry()
    monkeypatch.setattr(check_json, "inner_problem", lambda entry: f"the strict read's rule on {entry['inner']}")
    assert islands.island_table_problem(e, _reg(e["inner"])) == "the strict read's rule on 0/0/0/0/NONE"


def test_an_error_examined_full_still_meets_the_tables_own_refusal():
    e = island_entry(examined_full="ERROR(TELE FAILED)")
    assert check_json.inner_problem(e) is None
    assert islands.island_table_problem(e, _reg(e["inner"])) == "examined_full 'ERROR(TELE FAILED)' is an ERROR form"


def test_the_docstrings_first_paragraph_says_the_lock():
    first = " ".join(islands.island_table_problem.__doc__.split("\n\n", 1)[0].split())
    assert "examined_full agreeing with that reading by the strict read's own rule" in first
    assert "kernel.check_json.inner_problem, called, not copied" in first
