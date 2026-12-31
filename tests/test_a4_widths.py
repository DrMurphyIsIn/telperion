"""a-4 c6, the W-rows (R2_1A_A4_NOTE v0.2, 4a2bb56b, section 3.7; bb's answer to Q-A and bb's n-3,
REVIEW_R2_1A_A4_NOTE_v0.2 37c88bcd): the width table of sie_log's boxes, computed by a function of the new module
telperion.interval_widths, kept as a committed JSON fixture, and recomputed here.

- W-1: the table recomputed equals the committed fixture (tests/fixtures/a4_width_table_generic.json), in bounded time.
- W-2: the argument list is generic only (bb n-3): the primes up to 1000, the round numbers 10**1 to 10**12, 6*10**11
  and 30000, and pi, 2pi, 4pi from sie_pi's box. A budget's own list gives a separate record, outside the repository.
- W-3: each row's least scale follows the rule: the least of the scales at which every atom of the row has half-width
  (B - A) / (2 S) within the row's delta, or none.
- W-4 (bb n-1 on c5): the mirrors of RI.lowerOK and RI.upperOK say what their Bool means only for q > 0."""
from __future__ import annotations

import importlib
import json
import time
from fractions import Fraction
from pathlib import Path

from telperion import interval_ops_v2 as ops

FIXTURE = Path(__file__).resolve().parent / "fixtures" / "a4_width_table_generic.json"


def _widths():
    """The new module, imported when called, so that the other rows run while it does not exist (RED)."""
    return importlib.import_module("telperion.interval_widths")


def test_W1_the_table_recomputed_equals_the_committed_fixture():
    W = _widths()
    t = time.perf_counter()
    table = W.log_width_table()
    assert time.perf_counter() - t < 60.0
    assert table == json.loads(FIXTURE.read_text(encoding="utf-8"))


def test_W2_the_arguments_are_generic_only():
    W = _widths()
    primes = [p for p in range(2, 1001) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    expected = primes + [10 ** k for k in range(1, 13)] + [6 * 10 ** 11, 30000] + ["pi", "2pi", "4pi"]
    assert [v for _, v in W.GENERIC_ARGUMENTS] == expected
    fixture = json.loads(FIXTURE.read_text(encoding="utf-8"))
    assert fixture["arguments"] == [n for n, _ in W.GENERIC_ARGUMENTS]


def test_W3_each_rows_least_scale_follows_the_rule():
    """Recomputed here from the fixture's widths, independently of the module's own rule."""
    table = json.loads(FIXTURE.read_text(encoding="utf-8"))
    assert table["rows"]
    for row in table["rows"]:
        delta = Fraction(row["delta"])
        ok = [S for S in table["scales"]
              if all(Fraction(table["boxes"][a][str(S)]["width_ulps"], 2 * S) <= delta for a in row["atoms"])]
        assert row["least_scale"] == (min(ok) if ok else None), row["name"]


def test_W4_lower_and_upper_ok_say_for_q_positive():
    for fn in (ops.sie_lower_ok, ops.sie_upper_ok):
        assert "for q > 0" in " ".join((fn.__doc__ or "").split()), fn.__name__
