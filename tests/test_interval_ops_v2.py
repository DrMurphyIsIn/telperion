"""W1a: new ScaledInterval operations (inv, sqrt, log, pi), Python mirrors.

Each mirror must return a box that CONTAINS S*f(x) for every x in the input box (checked against
mpmath on random boxes, at a precision pinned per check), and must REFUSE outside its domain.  The draft
Lean prelude states the same integer operations with mem lemmas (not yet compiled); these tests pin the Python side.
"""
from __future__ import annotations

import random

import mpmath as mp
import pytest

from telperion.emit_scaled_interval_eval import sie_exp
from telperion.interval_ops_v2 import sie_inv, sie_log, sie_pi, sie_sqrt

from a4_ref import reference

#: a-4 c4 (w-3): no global precision. Inputs are made at the precision they were always made at, so they are unchanged;
#: each reference check runs at its own precision, ref_dps (tests/a4_ref.py), the digits of its largest value plus 20.
INPUT_DPS = 60
S = 10 ** 30
rng = random.Random(20261202)


def _boxes(lo_min, lo_max, n=200):
    """Random boxes (lo, hi) at scale S whose real interval lies in [lo_min, lo_max]."""
    out = []
    for _ in range(n):
        a = rng.uniform(lo_min, lo_max)
        w = rng.uniform(0, (lo_max - lo_min) * 1e-3)
        with mp.workdps(INPUT_DPS):
            lo = int(mp.floor(mp.mpf(a) * S))
            hi = int(mp.ceil(mp.mpf(a + w) * S))
        out.append((lo, hi))
    return out


def _contains(box, lo_real, hi_real, scale=S):
    """box encloses scale*[lo_real, hi_real] (mp numbers)."""
    return box[0] <= lo_real * scale and hi_real * scale <= box[1]


# ---------------------------------------------------------------- inv

@pytest.mark.parametrize("box", _boxes(1e-3, 1e3))
def test_inv_contains(box):
    out = sie_inv(S, box)
    with reference(S, *out, *box):
        x_lo, x_hi = mp.mpf(box[0]) / S, mp.mpf(box[1]) / S
        assert _contains(out, 1 / x_hi, 1 / x_lo)


@pytest.mark.parametrize("box", [(0, 5), (-3, 7), (-9, -2)])
def test_inv_refuses_nonpositive(box):
    with pytest.raises(ValueError, match="REFUSED"):
        sie_inv(S, box)


# ---------------------------------------------------------------- sqrt

@pytest.mark.parametrize("box", _boxes(0, 1e4))
def test_sqrt_contains(box):
    out = sie_sqrt(S, box)
    with reference(S, *out, *box):
        x_lo, x_hi = mp.mpf(box[0]) / S, mp.mpf(box[1]) / S
        assert _contains(out, mp.sqrt(x_lo), mp.sqrt(x_hi))


def test_sqrt_refuses_negative():
    with pytest.raises(ValueError, match="REFUSED"):
        sie_sqrt(S, (-1, 5))


# ---------------------------------------------------------------- log (by exp bracketing)

@pytest.mark.parametrize("box", _boxes(1e-2, 1e3, n=60))
def test_log_contains_and_certifies_via_exp(box):
    out, (a_params, b_params) = sie_log(S, box)
    with reference(S, *out, *box):
        x_lo, x_hi = mp.mpf(box[0]) / S, mp.mpf(box[1]) / S
        assert _contains(out, mp.log(x_lo), mp.log(x_hi))
    # the certificate's two exp checks, exactly as the kernel will decide them
    ea, _ = sie_exp(S, (out[0], out[0]))
    eb, _ = sie_exp(S, (out[1], out[1]))
    assert ea[1] <= box[0] and box[1] <= eb[0]


@pytest.mark.parametrize("box", [(0, 5), (-4, 9)])
def test_log_refuses_nonpositive(box):
    with pytest.raises(ValueError, match="REFUSED"):
        sie_log(S, box)


def test_log_box_is_tight():
    """At S = 1e30 the log box of a point should be narrow (a few ulps times exp's slack)."""
    p = 7 * S
    out, _ = sie_log(S, (p, p))
    assert out[1] - out[0] < 10 ** 6


# ---------------------------------------------------------------- pi

def test_pi_contains():
    out = sie_pi(S)
    with reference(S, *out):
        assert _contains(out, mp.pi, mp.pi)
    assert out[1] - out[0] < S // 10 ** 19  # 20 proved digits at most


def test_pi_box_width_is_bounded_by_the_proved_digits():
    big = 10 ** 40
    out = sie_pi(big)
    with reference(big, *out):
        assert _contains(out, mp.pi, mp.pi, big)
    assert out[1] - out[0] >= big // 10 ** 20  # cannot be tighter than the proved digits


# ---------------------------------------------------------------- exact-mirror edges (bb S-3)
# Lean's Int `/` is Euclidean division; for the POSITIVE divisors used here it equals Python's floor
# division `//`, and Int.sqrt of a nonnegative n is Nat.sqrt n = math.isqrt(n).  These cases pin the
# integer outputs exactly, so the Lean `decide` of the same literals must agree.

def test_inv_exact_small():
    assert sie_inv(10, (5, 20)) == (100 // 20, 100 // 5 + 1) == (5, 21)
    assert sie_inv(10, (3, 3)) == (33, 34)          # floor(100/3) = 33, floor + 1 above


def test_sqrt_exact_perfect_squares_and_zero():
    assert sie_sqrt(100, (0, 0)) == (0, 1)
    assert sie_sqrt(100, (4, 9)) == (20, 31)         # isqrt(400) = 20, isqrt(900) + 1 = 31
    assert sie_sqrt(100, (5, 5)) == (22, 23)         # isqrt(500) = 22


def test_pi_exact_at_small_scale():
    assert sie_pi(10 ** 5) == (314159, 314160)


# ---------------------------------------------------------------- bb G-1..G-4

@pytest.mark.parametrize("fn", [lambda s: sie_inv(s, (5, 7)), lambda s: sie_sqrt(s, (5, 7)),
                                lambda s: sie_log(s, (5, 7)), lambda s: sie_pi(s)])
@pytest.mark.parametrize("bad_s", [0, -10])
def test_G1_nonpositive_scale_refused(fn, bad_s):
    with pytest.raises(ValueError, match="REFUSED"):
        fn(bad_s)


@pytest.mark.parametrize("fn", [sie_inv, sie_sqrt, sie_log])
def test_G2_malformed_box_refused(fn):
    with pytest.raises(ValueError, match="REFUSED"):
        fn(S, (9, 5))  # lo > hi


@pytest.mark.parametrize("x", [mp.mpf("6.0e10"), mp.mpf("1.2e11"), mp.mpf(2), mp.mpf(3), mp.mpf(5),
                               mp.mpf(97), mp.mpf(101)])
@pytest.mark.parametrize("scale", [10 ** 30, 10 ** 12, 10 ** 4])
def test_G3_log_on_E8_arguments_and_other_scales(x, scale):
    with mp.workdps(INPUT_DPS):
        lo = int(mp.floor(x * scale)); hi = int(mp.ceil(x * scale))
    out, _ = sie_log(scale, (lo, hi))
    with reference(scale, *out, lo, hi):
        assert _contains(out, mp.log(mp.mpf(lo) / scale), mp.log(mp.mpf(hi) / scale), scale)


def test_G3_log_tiny_scale_terminates_certifying_or_refusing():
    """At a very small scale the exp boxes are coarse; sie_log must either certify or REFUSE, never loop."""
    for x in (2, 7, 1000):
        try:
            out, _ = sie_log(10, (10 * x, 10 * x))
            with reference(10, *out, 10 * x):
                assert _contains(out, mp.log(x), mp.log(x), 10)
        except ValueError as e:
            assert "REFUSED" in str(e)


@pytest.mark.parametrize("x", [mp.mpf(2), mp.mpf("6.0e10")])
def test_G4_returned_params_reproduce_the_accepted_boxes(x):
    from telperion.emit_scaled_interval_eval import sie_exp_r, sie_exp_small_ok, sie_exp_rem_ok
    with mp.workdps(INPUT_DPS):
        lo = int(mp.floor(x * S)); hi = int(mp.ceil(x * S))
    (A, B), (pa, pb) = sie_log(S, (lo, hi))
    ka, na, ra = pa; kb, nb, rb = pb
    assert sie_exp_small_ok(S, (A, A), ka) and sie_exp_rem_ok(S, na, ra)
    assert sie_exp_small_ok(S, (B, B), kb) and sie_exp_rem_ok(S, nb, rb)
    assert sie_exp_r(S, (A, A), ka, na, ra)[1] <= lo
    assert hi <= sie_exp_r(S, (B, B), kb, nb, rb)[0]
