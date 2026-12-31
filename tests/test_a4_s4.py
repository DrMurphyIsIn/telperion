"""a-4 c5 (R2_1A_A4_NOTE v0.2, 4a2bb56b: its table's c5 line, sections 3.1 and 3.6; v0.1's S-4 rows, 52f6a076): S-4's
Python side, b0's row, and bb's n-1 row (REVIEW_A4_C4C_STAGED_459b9f71_bb.md 35efa9e5).

- S4-1 to S4-8: per op and per side, the forgery F (the op's own box moved one unit inward at one side, at an input
  where S*f(x) is not an integer, so F is FALSE) and its twin T (the op's own box). The mirror of RI.subset says
  op(input) is in T and not in F (for log, the mirror of RI.logOK says it); a reference at a pinned precision shows F
  excludes S*f(x) and T contains it.
- S4-9 to S4-12: one refusal per op, with its twin, in Python. For S4-11 also the Python twin of b-1's decide that
  must fail: RI.logOK on <0, 5*10**6> with the proposal sie_log makes for <10**6, 5*10**6> is False, and on the twin
  box True. S4-13 to S4-18 are not a-4's (they go with C-1 to C-4); S4-19 is a measurement at b-1; S3-13 is c4's.
- B0-1: b0 = log(4 pi)/2 - 1 by the mirrors at S = 10**6 (pi, 4 pi as pi + pi + pi + pi, log, divNat 2, minus ofFrac
  1), its box pinned, and b0 >= 1/4 and b0 <= 7/24 decided by the mirrors of RI.lowerOK and RI.upperOK. Its control:
  at S = 10**12 the box contains b0 at a pinned precision and the two comparisons decide the same.
- n-1: sie_log's own output on the guard's extreme boxes, lo = hi = 1 and lo = hi = 2**4096 - 1, passes every cap of
  sie_log_ok and returns True, with |A|/S and |B|/S below LOG_OK_A_OVER_S_MAX. At S = 1 sie_log emits nothing there.
Generic numbers only (bb n-3)."""
from __future__ import annotations

import time

import mpmath as mp
import pytest

from telperion import interval_ops_v2 as ops
from telperion.emit_scaled_interval_eval import sie_add, sie_divnat, sie_exp, sie_of_frac, sie_sub
from telperion.interval_ops_v2 import sie_inv, sie_log, sie_log_ok, sie_pi, sie_sqrt

from a4_ref import reference

FORM = "scaled_interval_eval REFUSED: "


def _mirror(name):
    """A new mirror of interval_ops_v2, read when called, so that the other rows run while it does not exist (RED)."""
    return getattr(ops, name)


# ---------------------------------------------------------------- S4-1 to S4-6: inv, sqrt, pi
S4 = {  # row: (op, S, input, T, F, the reference value S*f(x) as a function of mpmath)
    "S4-1 inv lo": ("inv", 10, (3, 3), (33, 34), (34, 34), lambda: mp.mpf(100) / 3),
    "S4-2 inv hi": ("inv", 10, (3, 3), (33, 34), (33, 33), lambda: mp.mpf(100) / 3),
    "S4-3 sqrt lo": ("sqrt", 100, (5, 5), (22, 23), (23, 23), lambda: mp.sqrt(500)),
    "S4-4 sqrt hi": ("sqrt", 100, (5, 5), (22, 23), (22, 22), lambda: mp.sqrt(500)),
    "S4-5 pi lo": ("pi", 10 ** 5, None, (314159, 314160), (314160, 314160), lambda: mp.pi * 10 ** 5),
    "S4-6 pi hi": ("pi", 10 ** 5, None, (314159, 314160), (314159, 314159), lambda: mp.pi * 10 ** 5),
}


@pytest.mark.parametrize("row", list(S4))
def test_S4_forgery_fails_and_twin_holds(row):
    op, S, a, T, F, ref = S4[row]
    box = {"inv": lambda: sie_inv(S, a), "sqrt": lambda: sie_sqrt(S, a), "pi": lambda: sie_pi(S)}[op]()
    subset = _mirror("sie_subset")
    assert box == T
    assert subset(box, T) is True and subset(box, F) is False
    with reference(S, *T, *F):
        v = ref()
        assert T[0] <= v <= T[1] and not (F[0] <= v <= F[1])


@pytest.mark.parametrize("side", ["S4-7 log lo", "S4-8 log hi"])
def test_S4_log_forgery_fails_and_twin_holds(side):
    S, a = 10 ** 6, (7 * 10 ** 6, 7 * 10 ** 6)
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, a)
    assert sie_log_ok(S, a, A, B, ka, na, kb, nb, ra, rb) is True
    with reference(S, *a, A, B):
        v = mp.log(7) * S
        fl, ce = int(mp.floor(v)), int(mp.ceil(v))
        assert A <= v <= B
    if side.endswith("lo"):
        F = (fl + 1, B)
        kf, nf, rf = sie_exp(S, (F[0], F[0]))[1]            # sie_exp's parameters for the forged end
        assert sie_log_ok(S, a, F[0], B, kf, nf, kb, nb, rf, rb) is False
        with reference(S, *a, *F):
            assert F[0] > mp.log(7) * S
    else:
        F = (A, ce - 1)
        kf, nf, rf = sie_exp(S, (F[1], F[1]))[1]
        assert sie_log_ok(S, a, A, F[1], ka, na, kf, nf, ra, rf) is False
        with reference(S, *a, *F):
            assert F[1] < mp.log(7) * S


# ---------------------------------------------------------------- S4-9 to S4-12: one refusal per op, with its twin
def _refused(fn, *args) -> bool:
    try:
        fn(*args)
    except ValueError as exc:
        return str(exc).startswith(FORM)
    return False


def test_S4_9_inv_refuses_lo_zero_and_below():
    assert _refused(sie_inv, 10, (0, 5)) and _refused(sie_inv, 10, (-3, 7))
    assert sie_inv(10, (1, 5)) == (20, 101)


def test_S4_10_sqrt_refuses_lo_below_zero():
    assert _refused(sie_sqrt, 10, (-1, 5))
    assert sie_sqrt(10, (0, 5)) == (0, 8)


def test_S4_11_log_refuses_lo_zero_and_log_ok_is_false_there():
    S = 10 ** 6
    assert _refused(sie_log, S, (0, 5 * S))
    twin = (S, 5 * S)
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, twin)                # the proposal for the twin box
    assert sie_log_ok(S, twin, A, B, ka, na, kb, nb, ra, rb) is True
    assert sie_log_ok(S, (0, 5 * S), A, B, ka, na, kb, nb, ra, rb) is False   # b-1's decide that must fail


@pytest.mark.parametrize("op", ["inv", "sqrt", "log", "pi"])
def test_S4_12_every_op_refuses_a_scale_at_most_zero(op):
    fn = {"inv": lambda s: sie_inv(s, (5, 7)), "sqrt": lambda s: sie_sqrt(s, (5, 7)),
          "log": lambda s: sie_log(s, (5, 7)), "pi": lambda s: sie_pi(s)}[op]
    assert _refused(fn, 0) and _refused(fn, -1)
    fn(10 ** 6)                     # the twin, a positive scale, is accepted (at S = 1 sie_log's search is too coarse)


# ---------------------------------------------------------------- the new mirrors: RI.subset, RI.lowerOK, RI.upperOK
def test_mirrors_of_subset_lowerOK_upperOK_exactly():
    subset, lower, upper = _mirror("sie_subset"), _mirror("sie_lower_ok"), _mirror("sie_upper_ok")
    assert subset((2, 3), (2, 3)) is True and subset((2, 3), (1, 4)) is True
    assert subset((2, 3), (3, 3)) is False and subset((2, 3), (2, 2)) is False
    assert lower(4, (1, 3), 1, 4) is True and lower(4, (0, 3), 1, 4) is False      # S*p <= lo*q: 4 <= 4, 4 <= 0
    assert upper(4, (1, 3), 1, 1) is True and upper(4, (1, 5), 1, 1) is False      # hi*q <= S*p: 3 <= 4, 5 <= 4


@pytest.mark.parametrize("case", ["subset, a float box", "lower_ok, q negative", "upper_ok, a box not a pair"])
def test_mirrors_are_behind_the_guard(case):
    call = {"subset, a float box": lambda: _mirror("sie_subset")((2.0, 3.0), (1, 4)),
            "lower_ok, q negative": lambda: _mirror("sie_lower_ok")(4, (1, 3), 1, -4),
            "upper_ok, a box not a pair": lambda: _mirror("sie_upper_ok")(4, (1, 2, 3), 1, 1)}[case]
    with pytest.raises(ValueError) as e:
        call()
    assert type(e.value) is ValueError and str(e.value).startswith(FORM), e.value


# ---------------------------------------------------------------- B0-1: b0 = log(4 pi)/2 - 1 by the mirrors
def _b0(S):
    P = sie_pi(S)
    P4 = sie_add(sie_add(P, P), sie_add(P, P))
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, P4)
    assert sie_log_ok(S, P4, A, B, ka, na, kb, nb, ra, rb) is True
    return sie_sub(sie_divnat((A, B), 2), sie_of_frac(S, 1, 1))


#: measured at c4c (68c3f45c) in c5's RED console and pinned here
B0_BOX_AT_1E6 = (265495, 265517)


def test_B0_1_b0_by_the_mirrors_and_its_two_comparisons():
    S = 10 ** 6
    box = _b0(S)
    assert box == B0_BOX_AT_1E6
    assert _mirror("sie_lower_ok")(S, box, 1, 4) is True        # b0 >= 1/4
    assert _mirror("sie_upper_ok")(S, box, 7, 24) is True       # b0 <= 7/24


def test_B0_1_control_a_larger_scale():
    S = 10 ** 12
    box = _b0(S)
    with reference(S, *box):
        assert box[0] <= (mp.log(4 * mp.pi) / 2 - 1) * S <= box[1]
    assert _mirror("sie_lower_ok")(S, box, 1, 4) is True and _mirror("sie_upper_ok")(S, box, 7, 24) is True


# ---------------------------------------------------------------- n-1: sie_log's own output on the extreme boxes
END = 2 ** 4096 - 1


@pytest.mark.parametrize("e", [16, 64, 1024], ids=["S=2**16", "S=2**64", "S=2**1024"])
def test_n1_sie_logs_output_on_the_extreme_boxes_passes_every_cap(e):
    S = 2 ** e
    t = time.perf_counter()
    for box in ((1, 1), (END, END)):
        (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, box)
        assert max(abs(A), abs(B)) <= S * ops.LOG_OK_A_OVER_S_MAX, (e, box)
        assert sie_log_ok(S, box, A, B, ka, na, kb, nb, ra, rb) is True, (e, box)
    assert time.perf_counter() - t < 5.0


def test_n1_at_scale_one_sie_log_emits_nothing_on_the_extreme_boxes():
    assert _refused(sie_log, 1, (1, 1)) and _refused(sie_log, 1, (END, END))
