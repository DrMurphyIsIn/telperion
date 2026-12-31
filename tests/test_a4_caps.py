"""a-4 c4c (bb's ruling, REVIEW_A4_C4B_AND_C4C_RULING_bb.md 8604e809): the A/S bound and the r cap of sie_log_ok, the
`least is None` case pinned, a corner at every cap together, and sie_inv's and sie_sqrt's words.

- At the least k sie_exp_r's result is about S*exp(A/S), so its size grows with A/S itself. Every box the guard admits
  has ends in [1, 2**4096) at a scale in [1, 2**4096), so |log x| < 4096 ln 2 < 2840; sie_log_ok refuses |A| or |B|
  above S * LOG_OK_A_OVER_S_MAX before any expR (the value and its derivation are in interval_ops_v2).
- ra and rb are capped at LOG_OK_R_MAX, chosen from a measurement of sie_log's own outputs (c4c's GREEN console).
- With no k <= 64 small enough (`least` None), expSmallOK is False at every admitted k, and the chain stops before expR.
- The corner rows run only on code that has the caps, with a wall-time assertion: where interval_ops_v2 has no
  LOG_OK_R_MAX they are skipped.
- sie_inv's and sie_sqrt's refusals name sizes, not the box (PL-6's reason).
The same caps go into c7's generator of b-1's texts."""
from __future__ import annotations

import re
import time
from math import factorial
from pathlib import Path

import pytest

from telperion import interval_ops_v2 as ops
from telperion.emit_scaled_interval_eval import sie_exp, sie_exp_rem_ok, sie_exp_small_ok
from telperion.interval_ops_v2 import sie_inv, sie_log, sie_sqrt

from test_a4_rows import stringify_problems

FORM = "scaled_interval_eval REFUSED: "
L = getattr(ops, "LOG_OK_A_OVER_S_MAX", 2 ** 12)     # the bound the code states; 2**12 before it exists (RED)
R = getattr(ops, "LOG_OK_R_MAX", 2 ** 12)            # the r cap the code states; 2**12 before it exists (RED)


def _call(*args):
    try:
        return {"value": ops.sie_log_ok(*args)}
    except Exception as exc:                            # noqa: BLE001 -- the type is what the row measures
        return {"raised": type(exc).__name__, "msg": str(exc)[:200]}


def _refused(m) -> bool:
    return m.get("raised") == "ValueError" and m["msg"].startswith(FORM)


def _least(S, A) -> int:
    return sie_exp(S, (A, A))[1][0]


def _base(S=10 ** 6, x=7):
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, (x * S, x * S))
    return S, (x * S, x * S), A, B, ka, na, kb, nb, ra, rb


# ---------------------------------------------------------------- C-1: |A| or |B| above S * L is refused
@pytest.mark.parametrize("case", ["A above", "B above", "A below"])
def test_C1_A_or_B_beyond_S_times_L_is_refused(case):
    """At A/S = 2 * L (2**13 today), which finishes today: sie_exp's box is about 11839 bits at S = 10**6."""
    S, a, A, B, ka, na, kb, nb, ra, rb = _base()
    big = 2 * L * S
    if case == "A above":
        A, ka = big, _least(S, big)
    elif case == "B above":
        B, kb = big, _least(S, big)
    else:
        A, ka = -big, _least(S, -big)
    m = _call(S, a, A, B, ka, na, kb, nb, ra, rb)
    assert _refused(m) and "S *" in m["msg"], m


def test_C1_control_A_and_B_at_S_times_L_are_decided():
    S, a, A, B, ka, na, kb, nb, ra, rb = _base()
    A, B = -L * S, L * S
    assert _call(S, a, A, B, _least(S, A), na, _least(S, B), nb, ra, rb).get("value") in (True, False)


# ---------------------------------------------------------------- C-2: ra and rb are capped
@pytest.mark.parametrize("side", ["ra", "rb"])
def test_C2_r_above_the_cap_is_refused(side):
    S, a, A, B, ka, na, kb, nb, ra, rb = _base()
    if side == "ra":
        ra = R + 1
    else:
        rb = R + 1
    m = _call(S, a, A, B, ka, na, kb, nb, ra, rb)
    assert _refused(m) and side in m["msg"], m


def test_C2_control_r_at_the_cap_is_decided():
    S, a, A, B, ka, na, kb, nb, ra, rb = _base()
    assert _call(S, a, A, B, ka, na, kb, nb, R, R).get("value") in (True, False)


# ---------------------------------------------------------------- C-3: least None, the chain stops before expR
def test_C3_no_k_up_to_64_is_small_enough():
    S, A = 1, 2 ** 70
    assert not any(sie_exp_small_ok(S, (A, A), k) for k in range(65))


def test_C3_with_least_none_no_expR_is_computed(monkeypatch):
    def no_expR(*a, **kw):
        raise AssertionError("sie_exp_r was called")

    monkeypatch.setattr(ops, "sie_exp_r", no_expR)
    S, a = 1, (7, 7)
    m = _call(S, a, 2 ** 70, 2, 0, 9, _least(S, 2), 9, 1, 1)
    assert m.get("value") is False or _refused(m), m


# ---------------------------------------------------------------- C-4: every cap together, only on code with the caps
#: S_REM: the largest scale at which expRemOK can hold with n and r at their caps (400 and R):
#: S * 402 <= R * 401! * 401.
#: Above it the chain stops at expRemOK, before expR; at it, expR is reached with A/S at L. About 2907 bits.
S_REM = R * factorial(401) * 401 // 402
CORNERS = {"S=1, A=B=L": (1, L, True), "S=S_REM, A=B=S_REM*L": (S_REM, S_REM * L, True),
           "S=2**4084, A=B=2**4096-1": (2 ** 4084, 2 ** 4096 - 1, False)}


@pytest.mark.parametrize("case", list(CORNERS))
def test_C4_every_cap_together_is_decided_in_time(case):
    if not hasattr(ops, "LOG_OK_R_MAX"):
        pytest.skip("not run on code without the caps: there the work is not bounded")
    S, A, reaches_expR = CORNERS[case]
    assert sie_exp_rem_ok(S, 400, R) is reaches_expR    # the corner is the one it says (expR reached, or not)
    k = ops._least_k(S, A) + ops.LOG_OK_K_SLACK
    t = time.perf_counter()
    m = _call(S, (S, S), A, A, k, 400, k, 400, R, R)
    assert time.perf_counter() - t < 2.0 and m.get("value") in (True, False), m


# ---------------------------------------------------------------- C-5: sie_inv's and sie_sqrt's words
@pytest.mark.parametrize("fname", ["sie_inv", "sie_sqrt"])
def test_C5_the_op_puts_no_value_in_a_string(fname):
    problems = stringify_problems(Path(ops.__file__).read_text(encoding="utf-8"), fname)
    assert problems == [], problems


BIG = 10 ** 1000


@pytest.mark.parametrize("case", ["inv", "sqrt"])
def test_C5_the_refusal_names_no_value(case):
    with pytest.raises(ValueError) as e:
        sie_inv(10, (0, BIG)) if case == "inv" else sie_sqrt(10, (-BIG, 5))
    msg = str(e.value)
    assert msg.startswith(FORM) and "box (" not in msg and not re.search(r"[0-9]{5,}", msg), msg
