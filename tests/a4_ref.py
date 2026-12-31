"""a-4 (w-3; R2_1A_A4_NOTE v0.2, 4a2bb56b, section 3.5): the reference precision, pinned per check and following the
scale. A test helper, not a test file.

ref_dps(S, *values) is est(max(S, |v| for v in values)) + 20, where est(n) = n.bit_length() * 30103 // 100000 + 1 is
never below len(str(n)) for n >= 1 (0.30103 > log10 2): at least the digits of the largest value compared plus 20.
Every reference check runs inside `with reference(S, *values):`, which sets mpmath's working precision to ref_dps for
the check and restores it after; asking for a lower precision is refused, not used (W3-1). So the verdicts do not
depend on mpmath's global precision (W3-2)."""
from __future__ import annotations

from contextlib import contextmanager

import mpmath as mp


def est_digits(n: int) -> int:
    """An upper estimate of the decimal digit count of |n| (at least 1), from the bit length."""
    return abs(int(n)).bit_length() * 30103 // 100000 + 1


def ref_dps(S: int, *values) -> int:
    """The working precision of a reference check at scale S that compares the given integer values."""
    return est_digits(max([abs(int(S))] + [abs(int(v)) for v in values])) + 20


@contextmanager
def reference(S: int, *values, dps: int | None = None):
    """Run a reference check at ref_dps(S, *values), or at `dps` if given and not lower; a lower `dps` is refused."""
    need = ref_dps(S, *values)
    if dps is None:
        dps = need
    if dps < need:
        raise ValueError(f"reference precision {dps} is below ref_dps {need} for this check")
    with mp.workdps(dps):
        yield dps
