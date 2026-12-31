"""interval_ops_v2 -- W1a: new ScaledInterval operations (inv, sqrt, log by exp bracketing, pi).

A NEW module (bb S-2): emit_scaled_interval_eval.py and its prelude stay byte-identical, since the
emitter source feeds the input hash and the prelude is spliced into frozen examples.  Each function
mirrors a Lean RI operation of the v2 prelude whose `mem_*` lemma is stated once in the draft prelude
(not yet compiled); the box contains S*f(x) for every x in the input box.  Refusals raise
ValueError("... REFUSED ...").
"""
from __future__ import annotations

from math import isqrt

from .emit_scaled_interval_eval import (MAX_EXP_K, MAX_EXP_N, sie_exp, sie_exp_r, sie_exp_rem_ok,
                                        sie_exp_small_ok)

# Mathlib's twenty-digit decimal bounds on pi (`Real.pi_gt_d20`, `Real.pi_lt_d20`):
PI_D20_LO = 314159265358979323846   # pi > PI_D20_LO / 10^20
PI_D20_HI = 314159265358979323847   # pi < PI_D20_HI / 10^20

#: IV-25: the largest scale or endpoint, in bits (about 1233 decimal digits). Far above the scales and endpoints the
#: a-4 note names (the largest, 10**80, has 266 bits) and far below the interpreter's 4300-digit int-to-string limit.
MAX_BITS = 4096
_FORM = "scaled_interval_eval REFUSED: "
_NO_BOX = object()                      # sie_pi's call: a scale and no box


def _digits_est(n: int) -> int:
    """An upper estimate of len(str(n)) for n >= 1, from the bit length (0.30103 > log10(2)), never by converting n."""
    return n.bit_length() * 30103 // 100000 + 1


def _exact_int(v, name: str, what: str) -> None:
    if type(v) is not int:                              # IV-10, IV-11: a float, a bool, another library's integer
        raise ValueError(f"{_FORM}{what} needs {name} to be an exact int, not {type(v).__name__}")
    if v.bit_length() > MAX_BITS:                       # IV-25: by bit length, before any work
        raise ValueError(f"{_FORM}{what} got {name} of {v.bit_length()} bits, more than {MAX_BITS} bits")


def _check(S, a=_NO_BOX, what: str = "op") -> None:
    """The guard every public operation calls first, before any import or other work (a-4 c3; IV-9 to IV-13, IV-25):
    the scale and each endpoint are exact ints (`type(v) is int`) of at most MAX_BITS bits; the scale is positive; the
    box is a tuple or list of exactly two, with lo <= hi. Every refusal is ValueError("scaled_interval_eval REFUSED:
    ..."), the one form."""
    _exact_int(S, "the scale", what)
    if S <= 0:                                          # c4b: sizes and types in the words, never a value (PL-6)
        got = "zero" if S == 0 else f"a negative scale of {S.bit_length()} bits"
        raise ValueError(f"{_FORM}{what} needs a positive scale, got {got}")
    if a is _NO_BOX:
        return
    if type(a) not in (tuple, list) or len(a) != 2:     # IV-13
        raise ValueError(f"{_FORM}{what} needs a box that is a pair (lo, hi), not {type(a).__name__}"
                         + (f" of length {len(a)}" if type(a) in (tuple, list) else ""))
    _exact_int(a[0], "the box's lo", what)
    _exact_int(a[1], "the box's hi", what)
    if a[0] > a[1]:
        raise ValueError(f"{_FORM}{what} got a malformed box, lo > hi (ends of {a[0].bit_length()} and "
                         f"{a[1].bit_length()} bits)")


def sie_inv(S: int, a):
    """``RI.inv S a = ⟨S*S / hi, S*S / lo + 1⟩`` for a box with ``lo > 0`` (1/x is decreasing)."""
    _check(S, a, "inv")
    lo, hi = a
    if lo <= 0:
        raise ValueError(f"{_FORM}inv needs a box with lo > 0 (got ends of {lo.bit_length()} and {hi.bit_length()} "
                         f"bits)")                      # c4c: sizes, not the box (PL-6's reason)
    return (S * S // hi, S * S // lo + 1)


def sie_sqrt(S: int, a):
    """``RI.sqrt S a = ⟨isqrt(S*lo), isqrt(S*hi) + 1⟩`` for ``lo >= 0``: S*sqrt(x) = sqrt(S*(S*x))."""
    _check(S, a, "sqrt")
    lo, hi = a
    if lo < 0:
        raise ValueError(f"{_FORM}sqrt needs a box with lo >= 0 (got ends of {lo.bit_length()} and "
                         f"{hi.bit_length()} bits)")    # c4c: sizes, not the box (PL-6's reason)
    return (isqrt(S * lo), isqrt(S * hi) + 1)


def sie_pi(S: int):
    """``RI.pi S``: the box of pi from Mathlib's twenty-digit bounds (floor below, +1 above)."""
    _check(S, what="pi")
    d = 10 ** 20
    return (S * PI_D20_LO // d, S * PI_D20_HI // d + 1)


def sie_log(S: int, a):
    """The log box ``(A, B)`` of a box with ``lo > 0``, certified by exp bracketing: the kernel
    checks ``(expR (A,A)).hi <= lo`` and ``hi <= (expR (B,B)).lo``, i.e. exp(A/S) <= x <= exp(B/S),
    so ``A <= S*log x <= B``.  Returns ``((A, B), (paramsA, paramsB))`` with exp's (k, n, r)."""
    _check(S, a, "log")
    lo, hi = a
    if lo <= 0:
        raise ValueError(f"{_FORM}log needs a box with lo > 0")       # c4, PL-6: no value in the text
    import mpmath as _mp                                # IV-26: after the guard and the domain refusal
    digits = _digits_est(S) + _digits_est(hi) + 20      # IV-25: by bit length, never by converting to a string
    with _mp.workdps(digits):
        A = int(_mp.floor(_mp.log(_mp.mpf(lo) / S) * S)) - 2
        B = int(_mp.ceil(_mp.log(_mp.mpf(hi) / S) * S)) + 2
    step = 2
    while True:
        ea, pa = sie_exp(S, (A, A))
        if ea[1] <= lo:
            break
        A -= step
        step *= 2
        if step > S:
            raise ValueError(f"{_FORM}log found no certifiable lower bound for this box")
    step = 2
    while True:
        eb, pb = sie_exp(S, (B, B))
        if hi <= eb[0]:
            break
        B += step
        step *= 2
        if step > S:
            raise ValueError(f"{_FORM}log found no certifiable upper bound for this box")
    return (A, B), (pa, pb)


#: c4b (bb's ruling on c4): sie_log_ok refuses ka or kb above the least k for its side (sie_exp's own choice) plus this
#: slack. Each further squaring doubles the box's relative width and never tightens it. Measured for the W-rows' kind of
#: arguments (c4b's GREEN console): at S = 10**6 to 10**12 the bit length at the least k plus 0 to 8 grows by at most
#: 1 bit, the growth first passes 2 bits at the least k plus 12 (S = 10**6) to 32 (S = 10**12), and RI.logOK's chain
#: holds only at the least k itself. The same bound goes into c7's generator of b-1's texts.
LOG_OK_K_SLACK = 2

#: c4c (bb's ruling on c4b): at the least k sie_exp_r's result is about S*exp(A/S), so its size grows with A/S itself,
#: and sie_log_ok refuses |A| or |B| above S * LOG_OK_A_OVER_S_MAX before any expR. The derivation: every box the guard
#: admits has ends in [1, 2**4096) at a scale in [1, 2**4096), so x is in (2**-4096, 2**4096) and |log x| < 4096 ln 2 =
#: 2839.13. sie_log's own search can step past S*log x by up to about 2*S + 2 on each side (its steps double until one
#: exceeds S), so its outputs can reach about 2842*S at the extremes (measured in c5's n-1 row: at most 2828.29*S on
#: the guard's extreme boxes), and 2840 would refuse them. 2**12 covers that with margin and is the simple choice.
#: Measured (c4c's GREEN console): over the W-rows' kind of arguments the largest |A|/S
#: of sie_log's output is 27.6; at A/S = 2**12 and the least k the result has 5930 bits at S = 10**6 and 19258 at S = 1.
LOG_OK_A_OVER_S_MAX = 2 ** 12
#: c4c: the cap on ra and rb, the widening before the squarings. Measured (c4c's GREEN console): sie_log's own outputs
#: use r = 1 on both sides in all 210 cases; at the least k + 2, r up to 2**12 grows the result by at most 1 bit (2**16
#: by 10, 2**24 by 509, 2**32 by 1521). 2**12 keeps that and stays far above r = 1. The same caps go into c7's
#: generator.
LOG_OK_R_MAX = 2 ** 12


def _least_k(S: int, A: int):
    """The k sie_exp chooses for the point box <A, A>: the least k <= MAX_EXP_K with expSmallOK, or None."""
    for k in range(MAX_EXP_K + 1):
        if sie_exp_small_ok(S, (A, A), k):
            return k
    return None


def _exact_nat(v, name: str, cap: int, what: str) -> None:
    """An exact int (not a bool or a subclass) in 0..cap: the exp parameters k and n, which are Lean naturals."""
    if type(v) is not int:
        raise ValueError(f"{_FORM}{what} needs {name} to be an exact int, not {type(v).__name__}")
    if not 0 <= v <= cap:
        raise ValueError(f"{_FORM}{what} needs {name} in 0..{cap}")


def sie_log_ok(S: int, a, A, B, ka, na, kb, nb, ra, rb) -> bool:
    """``RI.logOK S a A B ka na kb nb ra rb`` (prelude), a pure mirror decided as the kernel decides it:
    ``expSmallOK S <A, A> ka && expRemOK S na ra && expSmallOK S <B, B> kb && expRemOK S nb rb &&
    (expR S <A, A> ka na ra).hi <= a.lo && a.hi <= (expR S <B, B> kb nb rb).lo`` (S3-16). Behind the guard: A, B,
    ra and rb are exact ints of at most MAX_BITS bits; ka and kb are in 0..MAX_EXP_K, na and nb in 0..MAX_EXP_N, the
    base's own caps, so that no 2**k or factorial is asked for an unbounded k or n. And (c4b) ka and kb are at most
    the least k for their side plus LOG_OK_K_SLACK, since each further squaring widens the box. And (c4c) |A| and |B|
    are at most S * LOG_OK_A_OVER_S_MAX and ra and rb at most LOG_OK_R_MAX, so that the result's size is bounded."""
    _check(S, a, "log_ok")
    for v, name in ((A, "A"), (B, "B"), (ra, "ra"), (rb, "rb")):
        _exact_int(v, name, "log_ok")
    for v, name, cap in ((ka, "ka", MAX_EXP_K), (kb, "kb", MAX_EXP_K), (na, "na", MAX_EXP_N), (nb, "nb", MAX_EXP_N)):
        _exact_nat(v, name, cap, "log_ok")
    for v, name in ((A, "A"), (B, "B")):              # c4c: the A/S bound, before any expR is computed
        if abs(v) > S * LOG_OK_A_OVER_S_MAX:
            raise ValueError(f"{_FORM}log_ok refuses {name} of {v.bit_length()} bits: |{name}| is above "
                             f"S * {LOG_OK_A_OVER_S_MAX}, past any log of a box the guard admits")
    for v, name in ((ra, "ra"), (rb, "rb")):          # c4c: the r cap
        if v > LOG_OK_R_MAX:
            raise ValueError(f"{_FORM}log_ok refuses {name} of {v.bit_length()} bits: above the cap {LOG_OK_R_MAX}")
    for k, name, arg in ((ka, "ka", A), (kb, "kb", B)):  # c4b: the k bound, before any expR is computed
        least = _least_k(S, arg)
        if least is not None and k > least + LOG_OK_K_SLACK:
            raise ValueError(f"{_FORM}log_ok refuses {name} = {k}, above the least k for its side ({least}) plus the "
                             f"slack {LOG_OK_K_SLACK}: each further squaring widens the box, and the work grows past "
                             f"any size")
    lo, hi = a
    return bool(sie_exp_small_ok(S, (A, A), ka) and sie_exp_rem_ok(S, na, ra)
                and sie_exp_small_ok(S, (B, B), kb) and sie_exp_rem_ok(S, nb, rb)
                and sie_exp_r(S, (A, A), ka, na, ra)[1] <= lo
                and hi <= sie_exp_r(S, (B, B), kb, nb, rb)[0])




def sie_subset(a, b) -> bool:
    """``RI.subset a b = decide (b.lo <= a.lo) && decide (a.hi <= b.hi)`` (the base prelude), a pure mirror (a-4 c5,
    S-4): the box a lies in the box b. It takes no scale: the guard checks both boxes, the scale 1 standing for none."""
    _check(1, a, "subset")
    _check(1, b, "subset")
    return b[0] <= a[0] and a[1] <= b[1]


def _exact_q(q, what: str) -> None:
    """A natural denominator q of RI.lowerOK and RI.upperOK: an exact int of at most MAX_BITS bits, not negative."""
    _exact_int(q, "q", what)
    if q < 0:
        raise ValueError(f"{_FORM}{what} needs q >= 0 (q is a natural number), got a negative q of "
                         f"{q.bit_length()} bits")


def sie_lower_ok(S: int, a, p, q) -> bool:
    """``RI.lowerOK S a p q = decide (S * p <= a.lo * q)`` (the base prelude), a pure mirror (a-4 c5, B0-1): for q > 0,
    the box's lower end, at scale S, is at least p/q. At q = 0 the Bool decides S*p <= 0 and says nothing about the box
    (RI.le_of_mem takes 0 < q); c7's generator never emits q = 0."""
    _check(S, a, "lower_ok")
    _exact_int(p, "p", "lower_ok")
    _exact_q(q, "lower_ok")
    return S * p <= a[0] * q


def sie_upper_ok(S: int, a, p, q) -> bool:
    """``RI.upperOK S a p q = decide (a.hi * q <= S * p)`` (the base prelude), a pure mirror (a-4 c5, B0-1): for q > 0,
    the box's upper end, at scale S, is at most p/q. At q = 0 the Bool decides 0 <= S*p and says nothing about the box
    (RI.ge_of_mem takes 0 < q); c7's generator never emits q = 0."""
    _check(S, a, "upper_ok")
    _exact_int(p, "p", "upper_ok")
    _exact_q(q, "upper_ok")
    return a[1] * q <= S * p


def sie_pos_ok(a) -> bool:
    """``RI.posOK a = decide (0 < a.lo)`` (the v2 prelude), a pure mirror (a-4 c7): the domain check of inv and log. It
    takes no scale: the guard checks the box, the scale 1 standing for none."""
    _check(1, a, "pos_ok")
    return a[0] > 0


def sie_nonneg_ok(a) -> bool:
    """``RI.nonnegOK a = decide (0 <= a.lo)`` (the v2 prelude), a pure mirror (a-4 c7): the domain check of sqrt."""
    _check(1, a, "nonneg_ok")
    return a[0] >= 0
