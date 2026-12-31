"""interval_widths -- a-4 c6, the W-rows: the width table of sie_log's boxes (the a-4 note's section 3.7, Q-A).

log_width_table(arguments, scales, rows) computes, for each argument at each scale, sie_log's box (A, B): its width
B - A in ulps and in absolute terms ((B - A) / S, an exact fraction), and k and n on each side. Then, for each row (a
name, its atoms and its shared delta), the least scale at which every atom of the row has half-width (B - A) / (2 S)
within delta, or None. The result is JSON-native, so a committed fixture of it can be compared by equality.

The repository's table is computed from GENERIC_ARGUMENTS and GENERIC_ROWS only: generic numbers of the same sizes as a
budget's (the primes up to 1000, the round numbers 10**1 to 10**12, 6*10**11 and 30000, and pi, 2pi, 4pi from sie_pi's
box), with a ladder of deltas. A budget's own arguments give a separate record made by the same function, kept outside
the repository. The widths inform the choice of S at b-1 and b-4; this module chooses nothing."""
from __future__ import annotations

from fractions import Fraction

from .emit_scaled_interval_eval import sie_add
from .interval_ops_v2 import sie_log, sie_pi

#: the W-rows' scales (the note's 3.7)
SCALES = (10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9, 10 ** 12)


def _primes_to(n: int) -> list[int]:
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


#: (name, value): an int x is the point box <x*S, x*S>; "pi", "2pi" and "4pi" are sie_pi's box, it plus itself, and
#: that plus itself. Generic only (bb n-3).
GENERIC_ARGUMENTS: tuple = tuple(
    [(f"x={p}", p) for p in _primes_to(1000)]
    + [(f"x=10**{k}", 10 ** k) for k in range(1, 13)]
    + [("x=6*10**11", 6 * 10 ** 11), ("x=30000", 30000)]
    + [("pi", "pi"), ("2pi", "2pi"), ("4pi", "4pi")])

_ALL = [name for name, _ in GENERIC_ARGUMENTS]
_PRIMES_TO_100 = [f"x={p}" for p in _primes_to(100)]
_ROUND = [f"x=10**{k}" for k in range(1, 13)] + ["x=6*10**11", "x=30000"]

#: (name, atoms, delta as "1/10**k"): a ladder over all atoms, and three generic sub-rows
GENERIC_ROWS: tuple = tuple(
    [(f"all atoms, delta 1/10**{k}", _ALL, f"1/{10 ** k}") for k in range(2, 8)]
    + [("primes up to 100, delta 1/10**5", _PRIMES_TO_100, f"1/{10 ** 5}"),
       ("round numbers, delta 1/10**6", _ROUND, f"1/{10 ** 6}"),
       ("pi, 2pi, 4pi, delta 1/10**5", ["pi", "2pi", "4pi"], f"1/{10 ** 5}")])


def _box(S: int, value):
    if isinstance(value, int):
        return (value * S, value * S)
    P = sie_pi(S)
    if value == "pi":
        return P
    P2 = sie_add(P, P)
    if value == "2pi":
        return P2
    if value == "4pi":
        return sie_add(P2, P2)
    raise ValueError(f"interval_widths: an argument is an int or one of pi, 2pi, 4pi, not {value!r}")


def log_width_table(arguments=GENERIC_ARGUMENTS, scales=SCALES, rows=GENERIC_ROWS) -> dict:
    """The width table, JSON-native (lists, str keys, ints, and exact fractions as strings)."""
    boxes = {}
    for name, value in arguments:
        per_scale = {}
        for S in scales:
            (A, B), ((ka, na, _ra), (kb, nb, _rb)) = sie_log(S, _box(S, value))
            per_scale[str(S)] = {"A": A, "B": B, "width_ulps": B - A, "width_abs": str(Fraction(B - A, S)),
                                 "k": [ka, kb], "n": [na, nb]}
        boxes[name] = per_scale
    out_rows = []
    for row_name, atoms, delta in rows:
        d = Fraction(delta)
        ok = [S for S in scales if all(Fraction(boxes[a][str(S)]["width_ulps"], 2 * S) <= d for a in atoms)]
        out_rows.append({"name": row_name, "atoms": list(atoms), "delta": delta,
                         "least_scale": min(ok) if ok else None})
    return {"scales": list(scales), "arguments": [name for name, _ in arguments],
            "values": {name: (value if isinstance(value, str) else str(value)) for name, value in arguments},
            "boxes": boxes, "rows": out_rows}
