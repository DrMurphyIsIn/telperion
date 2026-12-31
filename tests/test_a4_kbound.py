"""a-4 c4b (bb's ruling, REVIEW_A4_C4_AND_S5_FIT_bb.md 0ecef8a9, item 4): the k bound of sie_log_ok, and _check's words.

- sie_log_ok refuses ka (and kb) above the least k for its side's argument (the k sie_exp itself chooses) plus a stated
  slack, LOG_OK_K_SLACK, chosen from a measurement (c4b's GREEN console). Each further squaring doubles the box's
  relative width and never tightens it, so at a k far above the least the integers grow past any size.
- The k = 64 rows run only on code that has the bound, with a wall-time assertion: where interval_ops_v2 has no
  LOG_OK_K_SLACK they are skipped, since there they would not finish.
- _check's refusals name sizes and types, not the values of S or the box: the 4096-bit cap could be raised later, and
  then a value put in a string would meet the interpreter's 4300-digit limit (PL-6's reason).
The same bound goes into c7's generator of b-1's texts: no emitted certificate uses a k above it."""
from __future__ import annotations

import re
import time
from pathlib import Path

import pytest

from telperion import interval_ops_v2 as ops
from telperion.emit_scaled_interval_eval import sie_exp
from telperion.interval_ops_v2 import sie_inv, sie_log, sie_pi, sie_sqrt

from test_a4_rows import stringify_problems

FORM = "scaled_interval_eval REFUSED: "
SLACK = getattr(ops, "LOG_OK_K_SLACK", 2)     # the slack the bound states; 2 before the bound exists (RED)


def _certified(S, x):
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, (x * S, x * S))
    return (x * S, x * S), A, B, ka, na, kb, nb, ra, rb


def _call(*args):
    try:
        return {"value": ops.sie_log_ok(*args)}
    except Exception as exc:                            # noqa: BLE001 -- the type is what the row measures
        return {"raised": type(exc).__name__, "msg": str(exc)[:200]}


# ---------------------------------------------------------------- K-1: a k above the least k plus the slack is refused
@pytest.mark.parametrize("side", ["ka", "kb"])
def test_K1_k_above_the_least_plus_the_slack_is_refused(side):
    """At S = 10**6, x = 7 the least k is 1 on each side; one above the bound still finishes today (the bit length does
    not grow below k = 13)."""
    S = 10 ** 6
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, 7)
    if side == "ka":
        m = _call(S, a, A, B, ka + SLACK + 1, na, kb, nb, ra, rb)
    else:
        m = _call(S, a, A, B, ka, na, kb + SLACK + 1, nb, ra, rb)
    assert m.get("raised") == "ValueError" and m["msg"].startswith(FORM) and "least k" in m["msg"], m


@pytest.mark.parametrize("side", ["ka", "kb"])
def test_K1_control_the_least_plus_the_slack_is_decided(side):
    S = 10 ** 6
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, 7)
    if side == "ka":
        args = (S, a, A, B, ka + SLACK, na, kb, nb, ra, rb)
    else:
        args = (S, a, A, B, ka, na, kb + SLACK, nb, ra, rb)
    assert _call(*args).get("value") in (True, False)


@pytest.mark.parametrize("S", [10 ** 6, 10 ** 9, 10 ** 12])
@pytest.mark.parametrize("x", [2, 7, 97, 10 ** 6, 6 * 10 ** 11])
def test_K1b_the_least_k_is_sie_exps_own_choice(x, S):
    (A, B), _ = sie_log(S, (x * S, x * S))
    least = getattr(ops, "_least_k")
    assert least(S, A) == sie_exp(S, (A, A))[1][0] and least(S, B) == sie_exp(S, (B, B))[1][0]


# ---------------------------------------------------------------- K-2: k = 64, only on code with the bound
@pytest.mark.parametrize("side", ["ka", "kb"])
def test_K2_k_64_is_refused_at_once(side):
    if not hasattr(ops, "LOG_OK_K_SLACK"):
        pytest.skip("not run on code without the k bound: there it would not finish")
    S = 10 ** 6
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, 7)
    args = (S, a, A, B, 64, na, kb, nb, ra, rb) if side == "ka" else (S, a, A, B, ka, na, 64, nb, ra, rb)
    t = time.perf_counter()
    m = _call(*args)
    assert time.perf_counter() - t < 2.0 and m.get("raised") == "ValueError" and "least k" in m["msg"], m


# ---------------------------------------------------------------- K-3: _check names sizes and types, not values
@pytest.mark.parametrize("fname", ["_check", "_exact_int"])
def test_K3_the_guard_puts_no_value_in_a_string(fname):
    problems = stringify_problems(Path(ops.__file__).read_text(encoding="utf-8"), fname)
    assert problems == [], problems


BIG = 10 ** 1000
REFUSALS = {"a negative scale": (sie_pi, (-BIG,)), "a zero scale": (sie_inv, (0, (1, 1))),
            "a malformed box": (sie_sqrt, (10, (BIG + 5, BIG + 3)))}


@pytest.mark.parametrize("case", list(REFUSALS))
def test_K3_the_refusal_names_no_value(case):
    fn, args = REFUSALS[case]
    with pytest.raises(ValueError) as e:
        fn(*args)
    msg = str(e.value)
    assert msg.startswith(FORM) and "S = " not in msg and not re.search(r"[0-9]{5,}", msg), msg
