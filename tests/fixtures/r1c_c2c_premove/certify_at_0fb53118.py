"""Symbolic certification: the gate between a family definition and emission.

certify() proves, in sympy over exact rationals, that every instance of the
family carries a Polya certificate (all-nonnegative-coefficient numerator over
a factored positive denominator), and — for bilinear families — that the
declared before/after difference IS the bilinear form of its four corner
certificates.  Nothing can be emitted without the CertifiedFamily witness this
function returns; a failure raises CertificationError naming every failing
(grid point, corner).

Trust note: none of this is trusted.  The Lean kernel re-proves every emitted
claim from scratch; these checks exist to catch errors before a CI round-trip,
not to establish truth.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

import sympy as sp

from . import routing as _routing
from .family import BoxAxis, GridPoint, InequalityFamily
from .parsing import strict_expression, strict_symbols


class CertificationError(Exception):
    """One or more instances failed certification; .failures lists them all."""

    def __init__(self, failures: list[tuple[dict, str]]):
        self.failures = failures
        lines = "\n".join(f"  {pt}: {msg}" for pt, msg in failures)
        super().__init__(f"{len(failures)} instance(s) failed certification:\n{lines}")


#: k-4 (bb's review of bdba69c0): how many times this process has raised CertifierInconsistencyError (or received one
#: from a fork worker through the pool). The suite's frame (tests/conftest.py) reads it from the loaded module and
#: fails any test during which it rose undeclared. A standing count: a tool fault is never only an entry in a list.
_FAULT_COUNT = 0


class CertifierInconsistencyError(RuntimeError):
    """A FAULT OF THE TOOL (bb's k-1): polya_certify's fresh answer failed its own acceptance check
    (polya_pair_certifies). Not a ValueError and not a sympy PolynomialError, so no caller that takes those for "this
    claim has no such form" can mistake it for a refusal: it reaches the top as an error by name."""


@dataclass(frozen=True)
class PolyaCertificate:
    """num/den for one nonnegativity claim: num has all-nonnegative integer
    coefficients; den factors positively (sign pre-normalized)."""

    expr: sp.Expr           # the certified expression (0 <= expr)
    numerator: sp.Expr      # expanded, all-nonneg coefficients
    denominator: sp.Expr    # positive by factored structure
    lift_n: int = 0         # Polya lift exponent (0 = direct certificate)


@dataclass(frozen=True)
class BilinearDecomposition:
    """after - before = c1 + c2*q + c3*r + c4*(q*r) with q, r the box symbols."""

    c1: sp.Expr
    c2: sp.Expr
    c3: sp.Expr
    c4: sp.Expr
    q_axis: BoxAxis
    r_axis: BoxAxis


@dataclass(frozen=True)
class CertifiedInstance:
    point: dict
    lean_name: str
    corners: tuple[PolyaCertificate, ...]          # direct: 1; bilinear: 4 (00,01,10,11)
    decomposition: BilinearDecomposition | None = None
    den_atoms: tuple[sp.Expr, ...] = ()
    equation: tuple[sp.Expr, sp.Expr] | None = None   # identity claims: (lhs, rhs)
    witness: str | None = None                        # winning candidate label
    # Tier-1 first-class-emitter payloads (2026-08-18).  Typed as object to keep
    # certify.py free of arm-module import cycles; the arm's emitter reads them.
    sos: object | None = None            # SOSCertificate (kind="sos")
    tight: tuple = ()                    # tight-variety square bases (SDP dual)
    bracket: object | None = None        # BracketSpec + certified rational heart
    valuation: object | None = None      # tuple[ValuationFact, ...] (kind="valuation")
    payload: object | None = None        # generic first-class-emitter certificate
                                         # (BG-derived shapes via family.special)


@dataclass(frozen=True)
class CertifiedFamily:
    """The witness that certification ran green.  Only certify() constructs this."""

    family: InequalityFamily
    instances: tuple[CertifiedInstance, ...]
    checks_passed: int
    subdivisions: tuple = ()   # subdivision trees (see certify's bilinear path)
    timings: tuple = ()        # (lean_name, seconds) when profiled

    def __post_init__(self):
        if not getattr(_construction_guard, "open", False):
            raise RuntimeError(
                "CertifiedFamily may only be constructed by certify()"
            )

    def witness_table(self) -> dict[str, str]:
        """lean_name -> winning witness label (the deloading_winner_table
        pattern), for export beside the frozen output."""
        return {
            i.lean_name: i.witness for i in self.instances if i.witness is not None
        }


class _Guard:
    open = False


_construction_guard = _Guard()


_ACTIVE_CACHE = None


# R1C C-2b (O6's second half): the dispatch tables live in routing.py, moved verbatim under the same names;
# these are the SAME objects (c2b-1), so certify's gate below and routing's resolver read one table. certify
# reaches no emit_* module itself: routing.certify_arm resolves each kind's arm.
_SPECIAL_KINDS = _routing._SPECIAL_KINDS
_SPECIAL_DISPATCH = _routing._SPECIAL_DISPATCH


def _certify_special_point(family, pt, name):
    """Dispatch a first-class-emitter kind to its arm; (instance, checks). R1C C-2b: routing.certify_arm
    names the arm (the bespoke three first, then _SPECIAL_DISPATCH; an unknown kind is the same ValueError)."""
    return _routing.certify_arm(family.kind)(family, pt, name)


#: R1C C-2b: emitter_for lives in routing (moved verbatim); this is the same function.
emitter_for = _routing.emitter_for


def _polya_normal_form(expr: sp.Expr, syms: Sequence[sp.Symbol]) -> tuple[sp.Expr, sp.Expr]:
    """polya_certify's normal form of 0 <= expr, before any lift: together -> fraction -> expand, with its sign rule
    (with symbols: both negated when every denominator coefficient is negative; without: when the denominator is)."""
    num, den = sp.fraction(sp.together(expr))
    num, den = sp.expand(num), sp.expand(den)
    if syms:
        if all(c < 0 for c in sp.Poly(den, *syms).coeffs()):
            num, den = sp.expand(-num), sp.expand(-den)
    elif den < 0:
        num, den = -num, -den
    return num, den


def _is_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def polya_pair_certifies(expr: sp.Expr, syms: Sequence[sp.Symbol], num: sp.Expr, den: sp.Expr, *, lift_n: int,
                         lift_max: int) -> bool:
    """R1C certification-cache item (bb's c-1): THE acceptance check of a Polya pair and its lift exponent for the
    claim 0 <= expr over these nonnegative syms at this lift_max, used by both of polya_certify's paths: a fresh
    answer before it is returned, and a stored one before it is accepted, so a planted entry meets exactly the test a
    fresh answer meets. True only if:
    - lift_n is an int (not a bool) with 0 <= lift_n <= lift_max (an int), and 0 without symbols;
    - the pair IS this call's normal form (_polya_normal_form) times (1 + sum of syms)^lift_n, numerator and
      denominator each, so lift_n is the exact lift of the pair, never a field taken on trust;
    - leastness, as lift.polya_lift gives it: lift_n is 0, or the normal form's numerator lifted one power lower has
      a coefficient that is negative or not an integer, so a true pair lifted further than the fresh one is refused
      and a hit equals the fresh answer in every field;
    - every free symbol of the pair is in `syms`; the numerator has nonnegative INTEGER coefficients in `syms` and the
      denominator a positive constant and all-positive factors (without symbols: num >= 0 and den > 0);
    - and num/den equals expr by exact arithmetic.
    The pair is compared with the normal form BEFORE any polynomial is built from it. Anything that cannot be decided
    is False."""
    try:
        if not (_is_int(lift_n) and _is_int(lift_max) and 0 <= lift_n <= max(lift_max, 0) and (syms or lift_n == 0)):
            return False
        n_base, d_base = _polya_normal_form(expr, syms)
        n0, d0 = n_base, d_base
        if lift_n:
            lifter = sp.expand((1 + sp.Add(*syms)) ** lift_n)
            n0, d0 = sp.expand(n_base * lifter), sp.expand(d_base * lifter)
        if not (sp.expand(num - n0) == 0 and sp.expand(den - d0) == 0):
            return False
        if lift_n:                                   # leastness: lift.polya_lift returns the LEAST exponent
            lower = sp.Poly(sp.expand(n_base * (1 + sp.Add(*syms)) ** (lift_n - 1)), *syms)
            if all(c >= 0 and sp.Integer(c) == c for c in lower.coeffs()):
                return False
        allowed = set(syms)
        if not (num.free_symbols <= allowed and den.free_symbols <= allowed):
            return False
        if syms:
            if any(c < 0 or sp.Integer(c) != c for c in sp.Poly(num, *syms).coeffs()):
                return False
            const, factors = sp.factor_list(den)
            if not const > 0:
                return False
            for base, _ in factors:
                if not all(c > 0 for c in sp.Poly(base, *syms).coeffs()):
                    return False
        elif not (bool(den > 0) and bool(num >= 0)):
            return False
        n_expr, d_expr = sp.fraction(sp.together(expr))
        return sp.expand(num * d_expr - den * n_expr) == 0
    except Exception:  # noqa: BLE001 - undecidable is not accepted
        return False


def _stored_answer(cache, key: str, inputs: dict, expr, syms, lift_max: int):
    """What a stored entry may contribute to this call: a PolyaCertificate that polya_pair_certifies accepts, a
    refusal's text recorded for exactly these inputs, or None (a miss). NOTHING raised while reading, decoding or
    checking an entry leaves this function: a hostile or malformed entry is a miss, never a refusal (a ValueError out
    of polya_certify would be one), and every entry refused here is COUNTED (cache.rejected). The entry is read only
    up to cache.MAX_ENTRY_BYTES and only if it is a regular file owned by this process's user (DiskCache.get). A term
    of a stored pair may not exceed the total degree of the call's own normal form plus lift_max (a genuine pair IS
    that form times (1 + sum of syms)^lift_n, lift_n <= lift_max), so no polynomial past that degree is built from a
    stored file."""
    from .cache import MAX_ENTRY_BYTES, decode_poly

    got = None
    try:
        got = cache.get(key, max_bytes=MAX_ENTRY_BYTES)
        if got is None:
            return None
        answer = None
        if got.get("inputs") == inputs:
            if got.get("ok") is False and isinstance(got.get("reason"), str):
                answer = got["reason"]
            elif got.get("ok") is True:
                lift_n = got.get("lift_n")
                n0, d0 = _polya_normal_form(expr, syms)
                bound = ((max(sp.Poly(n0, *syms).total_degree(), sp.Poly(d0, *syms).total_degree()) + lift_max)
                         if syms else 0)
                num, den = decode_poly(got.get("num"), syms, bound), decode_poly(got.get("den"), syms, bound)
                if (num is not None and den is not None
                        and polya_pair_certifies(expr, syms, num, den, lift_n=lift_n, lift_max=lift_max)):
                    answer = PolyaCertificate(expr=expr, numerator=num, denominator=den, lift_n=lift_n)
        if answer is None:
            cache.reject()
        return answer
    except Exception:  # noqa: BLE001 - a stored entry never raises into the caller
        if got is not None:
            cache.reject()
        else:                                        # the read itself raised: still not silent
            cache.rejected += 1
        return None


def polya_certify(
    expr: sp.Expr, syms: Sequence[sp.Symbol], lift_max: int = 0
) -> PolyaCertificate:
    """Certify 0 <= expr for nonnegative syms via nonneg-num / positive-den form.

    With lift_max > 0, a numerator refusal triggers Pólya lifting: multiply
    num AND den by (1 + Σsyms)^N (N ≤ lift_max) — the lifted pair is again a
    Polya certificate.  Lifting certifies strict positivity only; claims
    touching an equality case never lift (see lift.py).

    Raises ValueError (with a reason) if the expression has no such form —
    that is a refusal, not a soundness event.

    With the certification cache on (inside a certify(cache_dir=...) call only), a stored entry is a PROPOSAL: it is
    used only if every input it records equals this call's (cache.cert_inputs); a stored pair and its lift_n are then
    accepted only if polya_pair_certifies passes them for THIS expression, THESE symbols and this lift_max, and a
    stored refusal is replayed only for that identical call. Anything else, a malformed or hostile entry included, is
    a miss, and the answer is computed afresh.

    R1C C-5: the first statement is the strict converter (parsing.strict_expression, strict_symbols), before the
    cache's lines and before any library call or operator: a target that is not a sympy expression, or symbols that
    are not a tuple or list of sympy Symbols, raise parsing.NotAnExpressionError (a TypeError, never read as a
    refusal of the claim).
    """
    expr, syms = strict_expression(expr), strict_symbols(syms)
    cache = _ACTIVE_CACHE
    key = inputs = None
    if cache is not None:
        from .cache import cert_inputs, cert_key

        inputs = cert_inputs(expr, syms, lift_max, _certifier_digest())
        key = cert_key(inputs)
        stored = _stored_answer(cache, key, inputs, expr, syms, lift_max)
        if isinstance(stored, str):
            raise ValueError(stored)
        if stored is not None:
            return stored
    # exactly the origin generator's normal form: together -> fraction -> expand
    # (no simplify() — it can re-split the fraction and wreck the sign structure)
    num, den = sp.fraction(sp.together(expr))
    num, den = sp.expand(num), sp.expand(den)
    if syms:
        pd = sp.Poly(den, *syms)
        if all(c < 0 for c in pd.coeffs()):
            num, den = sp.expand(-num), sp.expand(-den)
        pn = sp.Poly(num, *syms)
        bad = [
            (m, c)
            for m, c in zip(pn.monoms(), pn.coeffs())
            if c < 0 or sp.Integer(c) != c
        ]
        lift_n = 0
        if bad and lift_max > 0:
            from .lift import polya_lift

            lifted = polya_lift(num, syms, lift_max)
            if lifted is not None:
                lift_n, num = lifted
                lifter = sp.expand((1 + sp.Add(*syms)) ** lift_n)
                den = sp.expand(den * lifter)
                bad = []
        if bad:
            reason = f"numerator not all-nonneg-integer: {bad[:3]}"
            if cache is not None:
                cache.put(key, {"format": inputs["format"], "inputs": inputs, "ok": False, "reason": reason})
            raise ValueError(reason)
        const, factors = sp.factor_list(den)
        if const <= 0:
            raise ValueError(f"denominator constant {const} <= 0")
        for base, _ in factors:
            pb = sp.Poly(base, *syms)
            if not all(c > 0 for c in pb.coeffs()):
                raise ValueError(f"denominator factor {base} not all-positive")
    else:
        lift_n = 0
        if den < 0:
            num, den = -num, -den
        if num < 0:
            raise ValueError(f"negative constant {num}/{den}")
    if not polya_pair_certifies(expr, syms, num, den, lift_n=lift_n, lift_max=lift_max):
        global _FAULT_COUNT
        _FAULT_COUNT += 1
        raise CertifierInconsistencyError(
            f"polya_certify's own answer for 0 <= {expr} over {tuple(syms)} (lift_n {lift_n}) failed its acceptance "
            "check (polya_pair_certifies): a fault of the tool, nothing stored")
    if cache is not None:
        from .cache import encode_poly

        enc_num, enc_den = encode_poly(num, syms), encode_poly(den, syms)
        if enc_num is not None and enc_den is not None:
            cache.put(key, {"format": inputs["format"], "inputs": inputs, "ok": True, "num": enc_num,
                            "den": enc_den, "lift_n": lift_n})
    return PolyaCertificate(expr=expr, numerator=num, denominator=den, lift_n=lift_n)


_SOURCE_DIGEST: str | None = None


def _certifier_digest() -> str:
    """The identity of the code that makes or accepts a cache entry (bb's Q-2, as amended in its ruling ecb9a37d): a
    digest of the source of the certifier, its normal form, its acceptance check, the reader of stored entries and the
    lifting function, taken at the cache's FIRST USE in this process and remembered. Importing certify imports neither
    the cache module nor the lifting module; a caller who never turns the cache on pays nothing."""
    global _SOURCE_DIGEST
    if _SOURCE_DIGEST is None:
        from .cache import source_digest
        from .lift import polya_lift

        _SOURCE_DIGEST = source_digest(_polya_normal_form, polya_pair_certifies, _stored_answer, polya_certify,
                                       polya_lift)
    return _SOURCE_DIGEST


def _dual_engine_check(family, pt, trials: int = 3) -> int:
    """Cross-check the sympy target against the family's independent
    (pure-Fraction) implementation at seeded exact points."""
    import random
    from fractions import Fraction

    if family.independent_target is None or family.target is None:
        return 0
    rng = random.Random(hash(str(sorted(pt.items()))) & 0xFFFF)
    target = family.target(pt)
    for _ in range(trials):
        point = {
            str(s): Fraction(rng.randint(0, 60), rng.randint(1, 6))
            for s in family.symbols
        }
        sym_val = target.subs({s: sp.Rational(point[str(s)]) for s in family.symbols})
        ind_val = family.independent_target(pt, point)
        if sym_val != sp.Rational(ind_val):
            raise ValueError(
                f"DUAL-ENGINE DISAGREEMENT at {point}: sympy={sym_val}, "
                f"independent={ind_val} — one implementation is wrong"
            )
    return trials


def _pin_checks(family, pt, cert) -> int:
    """The honesty declarations, enforced.  Returns the number of checks run;
    raises ValueError on a wrong tie declaration, an OVERCLAIMING certificate
    (positive slack at a declared tie), or an anchor mismatch."""
    checks = 0
    target = family.target(pt) if family.target is not None else None
    if family.ties is not None and target is not None:
        for tie in family.ties(pt):
            tval = sp.simplify(target.subs(tie))
            if tval != 0:
                raise ValueError(
                    f"declared tie {tie} is not tight: target = {tval}"
                )
            nval = sp.simplify(cert.numerator.subs(tie))
            if nval != 0:
                raise ValueError(
                    f"OVERCLAIM: certificate has slack {nval} at declared tie "
                    f"{tie} — the certificate does not achieve the tie"
                )
            checks += 2
    if family.anchors is not None and target is not None:
        for subs, val in family.anchors(pt):
            got = sp.simplify(target.subs(subs) - val)
            if got != 0:
                raise ValueError(
                    f"anchor mismatch at {subs}: off by {got} from declared {val}"
                )
            checks += 1
    return checks


def profile_report(cf: CertifiedFamily, top: int = 10) -> str:
    """The cost ledger: total, mean, and the hottest cells."""
    if not cf.timings:
        return "no timings recorded (certify with profile=True)"
    total = sum(dt for _, dt in cf.timings)
    hot = sorted(cf.timings, key=lambda x: -x[1])[:top]
    lines = [
        f"certified {len(cf.timings)} instance(s) in {total:.1f}s "
        f"(mean {total / len(cf.timings):.2f}s); hottest:"
    ]
    lines += [f"  {n}: {dt:.2f}s" for n, dt in hot]
    return "\n".join(lines)


def restrict_instances(cf: CertifiedFamily, indices) -> CertifiedFamily:
    """A CertifiedFamily view holding a subset of instances (for per-unit
    rendering and sharding).  Internal: preserves the construction guard."""
    _construction_guard.open = True
    try:
        return CertifiedFamily(
            family=cf.family,
            instances=tuple(cf.instances[i] for i in indices),
            checks_passed=cf.checks_passed,
        )
    finally:
        _construction_guard.open = False


def _certify_box(family, pt, name, qa, ra, checks_box, depth, force_depth):
    """Certify one (possibly subdivided) box.  Returns (instances, tree, checks).

    tree: {"name", "q_axis", "r_axis"} for a leaf, plus {"axis", "mid",
    "children"} for an internal split node."""
    from .family import BoxAxis

    q, r = qa.symbol, ra.symbol
    diff = sp.expand(sp.together(family.after(pt) - family.before(pt)))
    pdiff = sp.Poly(diff, q, r)
    if pdiff.total_degree() > 2 or any(m[0] > 1 or m[1] > 1 for m in pdiff.monoms()):
        raise ValueError("difference is not bilinear in the box symbols")
    c1 = pdiff.coeff_monomial(1)
    c2 = pdiff.coeff_monomial(q)
    c3 = pdiff.coeff_monomial(r)
    c4 = pdiff.coeff_monomial(q * r)
    if sp.simplify(diff - (c1 + c2 * q + c3 * r + c4 * q * r)) != 0:
        raise ValueError("bilinear decomposition self-check failed")
    checks = 1
    corner_vals = [(qa.lo, ra.lo), (qa.lo, ra.hi), (qa.hi, ra.lo), (qa.hi, ra.hi)]
    certs, failed = [], []
    for idx, (qv, rv) in enumerate(corner_vals):
        try:
            certs.append(
                polya_certify(
                    c1 + c2 * qv + c3 * rv + c4 * qv * rv,
                    family.symbols,
                    lift_max=family.auto_lift,
                )
            )
            checks += 1
        except ValueError as e:
            failed.append((idx, str(e)))
    must_split = force_depth > 0
    if failed and depth <= 0 and not must_split:
        raise ValueError(f"corner {failed[0][0]:02b}: {failed[0][1]}")
    if failed or must_split:
        # split axis: prefer the axis whose hi-corner failed; alternate under force
        if failed:
            axis = "q" if any(idx >= 2 for idx, _ in failed) else "r"
        else:
            axis = "q" if force_depth % 2 == 1 else "r"
        if axis == "q":
            mid = (qa.lo + qa.hi) / 2
            subs = [
                (f"{name}_qL", BoxAxis(q, qa.lo, mid, qa.lo_is_floor), ra),
                (f"{name}_qR", BoxAxis(q, mid, qa.hi, True), ra),
            ]
        else:
            mid = (ra.lo + ra.hi) / 2
            subs = [
                (f"{name}_rL", qa, BoxAxis(r, ra.lo, mid, ra.lo_is_floor)),
                (f"{name}_rR", qa, BoxAxis(r, mid, ra.hi, True)),
            ]
        instances, children = [], []
        for sub_name, sqa, sra in subs:
            sub_inst, sub_tree, sub_checks = _certify_box(
                family, pt, sub_name, sqa, sra, checks_box,
                depth - 1, max(force_depth - 1, 0),
            )
            instances.extend(sub_inst)
            children.append(sub_tree)
            checks += sub_checks
        tree = {
            "name": name, "point": dict(pt), "q_axis": qa, "r_axis": ra,
            "axis": axis, "mid": mid, "children": children,
        }
        return instances, tree, checks
    decomp = BilinearDecomposition(c1, c2, c3, c4, qa, ra)
    atoms = tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
    inst = CertifiedInstance(
        point=dict(pt), lean_name=name, corners=tuple(certs),
        decomposition=decomp, den_atoms=atoms,
    )
    return [inst], {"name": name, "point": dict(pt), "q_axis": qa, "r_axis": ra}, checks


_FORK_STATE: dict = {}


def _certify_point(args):
    """Per-point worker (fork-inherited family via _FORK_STATE in parallel mode)."""
    pt, force_subdivide = args
    family = _FORK_STATE["family"]
    name = family.lean_name(pt)
    try:
        if family.kind in _SPECIAL_KINDS:
            inst, n = _certify_special_point(family, pt, name)
            return ("ok", [inst], None, n)
        if family.kind == "equation":
            lhs, rhs = family.equation(pt)
            if sp.simplify(sp.together(lhs - rhs)) != 0:
                raise ValueError("identity self-check failed: lhs - rhs != 0")
            atoms = tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
            inst = CertifiedInstance(
                point=dict(pt), lean_name=name, corners=(),
                decomposition=None, den_atoms=atoms, equation=(lhs, rhs),
            )
            return ("ok", [inst], None, 1)
        if family.kind == "witness":
            cands = list(family.witnesses(pt))
            cert, win, reasons = None, None, []
            for label, cand in cands:
                try:
                    cert = polya_certify(cand, family.symbols, lift_max=family.auto_lift)
                    win = label
                    break
                except ValueError as we:
                    reasons.append(f"{label}: {we}")
            if cert is None:
                tag = (
                    "PROVEN IMPOSSIBLE: the declared-COMPLETE candidate "
                    "space is exhausted"
                    if family.witnesses_complete
                    else "no certifiable witness"
                )
                raise ValueError(
                    f"{tag} among {len(cands)} candidate(s); "
                    + " | ".join(reasons[:3])
                )
            atoms = tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
            inst = CertifiedInstance(
                point=dict(pt), lean_name=name, corners=(cert,),
                decomposition=None, den_atoms=atoms, witness=win,
            )
            return ("ok", [inst], None, 1)
        if family.kind == "direct":
            cert = polya_certify(
                family.target(pt), family.symbols, lift_max=family.auto_lift
            )
            n_pin = _pin_checks(family, pt, cert) + _dual_engine_check(family, pt)
            atoms = tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
            inst = CertifiedInstance(
                point=dict(pt), lean_name=name, corners=(cert,),
                decomposition=None, den_atoms=atoms,
            )
            return ("ok", [inst], None, 1 + n_pin)
        qa, ra = family.box(pt)
        sub_inst, tree, box_checks = _certify_box(
            family, pt, name, qa, ra, 0, family.auto_subdivide, force_subdivide
        )
        return ("ok", sub_inst, tree if "children" in tree else None, box_checks)
    except (ValueError, sp.PolynomialError) as e:
        return ("fail", dict(pt), str(e), 0)


def certify(
    family: InequalityFamily,
    progress=None,
    force_subdivide: int = 0,
    workers: int = 1,
    cache_dir=None,
    profile: bool = False,
    budget_seconds: float | None = None,
) -> CertifiedFamily:
    """Run every self-check for every grid point; return the emission witness.

    progress: optional callable (i, total, point) invoked before each instance
    — long certifications (the R47 table runs ~6 min) should not be silent.

    workers > 1 certifies grid points in parallel via fork-context
    multiprocessing (fork inherits the family's closures; unavailable on
    platforms without fork — falls back to serial).

    cache_dir enables the persistent certification cache for THIS call only
    (a performance layer that proposes; polya_certify re-checks every stored
    answer against the calling claim). The cache is set when this call starts
    and put back when it ends, by a return or a raise; without cache_dir this
    call runs with it off, and no call outside certify() ever reads it.

    profile records per-instance wall time on the result (`timings`; see
    profile_report).  budget_seconds aborts a serial run that exceeds the
    budget, reporting progress and the hottest cells so far — the R7 972-cell
    lesson: never grind blind."""
    global _ACTIVE_CACHE
    previous = _ACTIVE_CACHE
    if cache_dir is not None:
        from .cache import DiskCache

        _ACTIVE_CACHE = DiskCache(cache_dir)
    else:
        _ACTIVE_CACHE = None
    try:
        return _certify_run(family, progress, force_subdivide, workers, profile, budget_seconds)
    finally:
        _ACTIVE_CACHE = previous


def _certify_run(family, progress, force_subdivide, workers, profile, budget_seconds) -> CertifiedFamily:
    """certify()'s body, run with the certification cache already set (or off) for this one call."""
    if workers > 1:
        import multiprocessing as mp

        try:
            ctx = mp.get_context("fork")
        except ValueError:
            ctx = None
        if ctx is not None:
            pts = list(family.grid.points())
            names = [family.lean_name(pt) for pt in pts]
            dupes = {n for n in names if names.count(n) > 1}
            if dupes:
                raise CertificationError(
                    [({}, f"duplicate lean_name {n!r}") for n in sorted(dupes)]
                )
            _FORK_STATE["family"] = family
            try:
                with ctx.Pool(workers) as pool:
                    results = pool.map(
                        _certify_point, [(pt, force_subdivide) for pt in pts]
                    )
            except CertifierInconsistencyError:
                global _FAULT_COUNT
                _FAULT_COUNT += 1                    # a worker's count is not this process's: count it where it crosses
                raise
            finally:
                _FORK_STATE.pop("family", None)
            instances, failures, trees, checks = [], [], [], 0
            for status, a, b, c in results:
                if status == "ok":
                    instances.extend(a)
                    if b is not None:
                        trees.append(b)
                    checks += c
                else:
                    failures.append((a, b))
            if failures:
                raise CertificationError(failures)
            _construction_guard.open = True
            try:
                return CertifiedFamily(
                    family=family,
                    instances=tuple(instances),
                    checks_passed=checks,
                    subdivisions=tuple(trees),
                )
            finally:
                _construction_guard.open = False
    instances: list[CertifiedInstance] = []
    failures: list[tuple[dict, str]] = []
    subdivision_trees: list[dict] = []
    checks = 0
    seen_names: set[str] = set()
    total = family.grid.size()

    import time as _time

    timings: list = []
    t_start = _time.monotonic()
    for i, pt in enumerate(family.grid.points(), 1):
        if progress is not None:
            progress(i, total, dict(pt))
        if budget_seconds is not None and _time.monotonic() - t_start > budget_seconds:
            hot = sorted(timings, key=lambda x: -x[1])[:5]
            raise CertificationError(
                [({}, f"BUDGET EXCEEDED after {i - 1}/{total} instances "
                      f"({_time.monotonic() - t_start:.0f}s); hottest: "
                      + ", ".join(f"{n}={dt:.1f}s" for n, dt in hot))]
            )
        _t0 = _time.monotonic() if profile else 0.0
        name = family.lean_name(pt)
        if name in seen_names:
            failures.append((dict(pt), f"duplicate lean_name {name!r}"))
            continue
        seen_names.add(name)
        try:
            if family.kind in _SPECIAL_KINDS:
                inst, n = _certify_special_point(family, pt, name)
                instances.append(inst)
                checks += n
            elif family.kind == "equation":
                lhs, rhs = family.equation(pt)
                if sp.simplify(sp.together(lhs - rhs)) != 0:
                    raise ValueError("identity self-check failed: lhs - rhs != 0")
                checks += 1
                atoms = (
                    tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
                )
                instances.append(
                    CertifiedInstance(
                        point=dict(pt), lean_name=name, corners=(),
                        decomposition=None, den_atoms=atoms, equation=(lhs, rhs),
                    )
                )
            elif family.kind == "witness":
                cands = list(family.witnesses(pt))
                cert = None
                reasons = []
                for label, cand in cands:
                    try:
                        cert = polya_certify(
                            cand, family.symbols, lift_max=family.auto_lift
                        )
                        win = label
                        break
                    except ValueError as we:
                        reasons.append(f"{label}: {we}")
                if cert is None:
                    tag = (
                        "PROVEN IMPOSSIBLE: the declared-COMPLETE candidate "
                        "space is exhausted"
                        if family.witnesses_complete
                        else "no certifiable witness"
                    )
                    raise ValueError(
                        f"{tag} among {len(cands)} candidate(s); "
                        + " | ".join(reasons[:3])
                    )
                checks += 1
                atoms = (
                    tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
                )
                instances.append(
                    CertifiedInstance(
                        point=dict(pt), lean_name=name, corners=(cert,),
                        decomposition=None, den_atoms=atoms, witness=win,
                    )
                )
            elif family.kind == "direct":
                cert = polya_certify(
                    family.target(pt), family.symbols, lift_max=family.auto_lift
                )
                checks += 1 + _pin_checks(family, pt, cert) + _dual_engine_check(family, pt)
                atoms = (
                    tuple(family.den_atoms(pt)) if family.den_atoms is not None else ()
                )
                instances.append(
                    CertifiedInstance(
                        point=dict(pt), lean_name=name, corners=(cert,),
                        decomposition=None, den_atoms=atoms,
                    )
                )
            else:
                qa, ra = family.box(pt)
                sub_inst, tree, box_checks = _certify_box(
                    family, pt, name, qa, ra, 0,
                    family.auto_subdivide, force_subdivide,
                )
                checks += box_checks
                instances.extend(sub_inst)
                if "children" in tree:
                    subdivision_trees.append(tree)
        except (ValueError, sp.PolynomialError) as e:
            failures.append((dict(pt), str(e)))
        if profile:
            timings.append((name, _time.monotonic() - _t0))

    if failures:
        raise CertificationError(failures)

    _construction_guard.open = True
    try:
        return CertifiedFamily(
            family=family,
            instances=tuple(instances),
            checks_passed=checks,
            subdivisions=tuple(subdivision_trees),
            timings=tuple(timings),
        )
    finally:
        _construction_guard.open = False
