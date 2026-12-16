"""Routing: the one table of the routes `prove_goal` tries, in order (KERNEL_BRIDGE_ARCH v0.3, O6; R1C C-2).

A route turns one scalar goal ``0 <= target`` (symbols assumed ``>= 0``) into a (family, emitter) pair for one
certificate shape, or does not apply. The ladder is tried in order; the first route whose family certifies AND emits
wins (prove._rung_attempts). This table replaces prove's literal ladder (``prove._DEFAULT_RUNGS``, now built from it)
and tactic's literal set of all-reals emitters (``tactic._OVER_ALL_REALS_EMITTERS``, now derived from the domains).

Layer (the ARCH's "side": sympy -> Lean text, never L1 or L2): this module imports nothing from telperion at module
level. Each route takes its family builder's names lazily (telperion.family, emit_sos, emit_rational_sos) and its
emitter class by name, resolved at build time, so emit_sos and emit_rational_sos stay unimported until a route needs
them, as they were in prove. It imports no certify (C-2b starts from no certify <-> routing edge), and no kernel
module imports it: the tie tactic texts stay in kernel/tie_tactics.py, keyed by emitter class name, and a route's
`tie_tactics` names its key there."""
from __future__ import annotations

import importlib
from dataclasses import dataclass
from typing import Callable


@dataclass(frozen=True)
class Route:
    """One route.

    - ``kind``: the route's name ("direct_polya", "sos", "rational_sos"); its rung is named ``_<kind>_rung``. It is
      not the emitter's ``.kind`` (SOSEmitter's is "sos_sdp").
    - ``applies(target, syms) -> bool``: False means the route does not apply to this goal: no event, as a rung that
      returned None. For rational_sos this ``applies`` is not a pure shape test: it is true whenever there are no
      symbols, so that the route reaches ``build_family``, which refuses no symbols with a ValueError FIRST, before
      the polynomial test, as the rung did (O-14c, bb Q-7; R1C C-2 Q-4).
    - ``build_family(target, syms, name)``: the family, or None (the route does not apply after all: rational_sos
      when the finder finds no certificate). It raises exactly where the rung raised; ``rung`` calls ``applies``
      and ``build_family`` in ONE call, so prove._rung_attempts classifies a raise in either as stage "family".
    - ``emitter_cls``: (module, class name), resolved lazily; the class name is the rung's label (K4-5f).
    - ``domain``: "nonneg" (the emitted theorem binds ``0 <= x`` for each symbol: the goal's own domain) or "reals"
      (``forall x : R``: stronger than the goal, so it soundly discharges it).
    - ``tie_tactics``: the key of the route's tie tactic text in kernel/tie_tactics.TIE_TACTICS."""
    kind: str
    applies: Callable
    build_family: Callable
    emitter_cls: tuple
    domain: str
    tie_tactics: str


def _always(target, syms) -> bool:
    return True


def _is_polynomial(target, syms) -> bool:
    return target.is_polynomial(*syms)


def _no_symbols_or_polynomial(target, syms) -> bool:
    return (not syms) or target.is_polynomial(*syms)


# Moved from prove.py (R1C C-2): the bodies verbatim; the rungs' None-tests became `applies`.
# A rung builds the (family, emitter) pair for one certificate shape, or
# returns None when the shape does not apply to this target. The ladder is tried in order; the first rung that
# certifies AND emits wins. This is the Phase-0.1 kind-router: v1.1 covers the rational-inequality workhorse (Polya)
# plus a polynomial-nonnegativity fallback (exact SOS, which reaches the interior ties Polya cannot). Putinar /
# Handelman / WZ / CG rungs slot in here next.
def _base_family(target, syms: tuple, name: str):
    from .family import GridSpec, InequalityFamily

    return InequalityFamily(
        name=name,
        symbols=syms,
        grid=GridSpec([("_", [0])]),
        lean_name=lambda pt: name.lower(),
        target=lambda pt: target,
    )


def _sos_family(target, syms: tuple, name: str):
    # SOS proves `0 <= p` over ALL reals for a polynomial p (an exact rational
    # PSD-Gram decomposition) — a strictly stronger claim than the nonneg-orthant
    # goal, so it soundly discharges it, and it reaches perfect-square interior
    # ties Pólya refuses.  Non-polynomial targets fall through untouched (applies); a
    # polynomial that is not globally SOS makes certify refuse, so no false claim.
    from .emit_sos import sos_family
    from .family import GridSpec

    return sos_family(
        name=name,
        symbols=syms,
        grid=GridSpec([("_", [0])]),
        lean_name=lambda pt: name.lower(),
        target=lambda pt: target,
    )


def _rational_sos_family(target, syms: tuple, name: str):
    # Artin/Positivstellensatz: `0 <= p` over ALL reals for a polynomial p that
    # is nonnegative but NOT a sum of squares (e.g. Motzkin), via a strictly
    # positive multiplier q with `q·p = Σ dᵢℓᵢ²`.  Strictly more general than the
    # plain SOS rung, so it sits after it.  Needs the SDP finder (cvxpy); absent
    # it, find_rational_sos returns None and this rung is skipped.
    # O-14c (bb Q-7): no symbols is refused before sympy, as the SOS builder refuses it (a ValueError, so the rung
    # refuses by the certify rule); sympy's GeneratorsNeeded made it a gate error at family before.
    if not syms:
        raise ValueError("rational-SOS families require at least one symbol")
    from .emit_rational_sos import find_rational_sos, rational_sos_family
    from .family import GridSpec

    found = find_rational_sos(target, syms)
    if found is None:
        return None
    q, sos = found
    return rational_sos_family(
        name=name,
        symbols=syms,
        grid=GridSpec([("_", [0])]),
        lean_name=lambda pt: name.lower(),
        spec=lambda pt: (target, q, sos),
    )


ROUTES: tuple[Route, ...] = (
    Route(kind="direct_polya", applies=_always, build_family=_base_family,
          emitter_cls=("telperion.emit", "DirectPolyaEmitter"), domain="nonneg", tie_tactics="DirectPolyaEmitter"),
    Route(kind="sos", applies=_is_polynomial, build_family=_sos_family,
          emitter_cls=("telperion.emit_sos", "SOSEmitter"), domain="reals", tie_tactics="SOSEmitter"),
    Route(kind="rational_sos", applies=_no_symbols_or_polynomial, build_family=_rational_sos_family,
          emitter_cls=("telperion.emit_rational_sos", "RationalSOSEmitter"), domain="reals",
          tie_tactics="RationalSOSEmitter"),
)


def rung(route: Route):
    """The rung callable prove's ladder runs for `route`: ``(target, syms, name) -> (family, emitter) | None``.
    It is named ``_<kind>_rung``, labelled with the emitter's class name (K4-5f: the event field when the builder
    raises before any emitter exists), and carries its route as ``.route``."""
    module, cls = route.emitter_cls

    def _rung(target, syms, name):
        if not route.applies(target, syms):
            return None
        fam = route.build_family(target, syms, name)
        if fam is None:
            return None
        return fam, getattr(importlib.import_module(module), cls)()

    _rung.__name__ = _rung.__qualname__ = f"_{route.kind}_rung"
    _rung.label = cls
    _rung.route = route
    return _rung


def over_all_reals(emitter) -> bool:
    """True when `emitter` (a class name, or None for no emitter) is a route's emitter whose domain is "reals": its
    lemma is ``forall x : R, ...``; false for the nonneg-orthant route, for None, and for a name no route has."""
    return any(r.emitter_cls[1] == emitter and r.domain == "reals" for r in ROUTES)
