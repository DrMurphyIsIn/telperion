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
from . import certificates as _cert
from .certificates import (  # noqa: F401 -- R1C C-2c: the moved names, the SAME objects (bb's ruling e889bd47)
    BilinearDecomposition, CertificationError, CertifiedFamily, CertifiedInstance, CertifierInconsistencyError,
    PolyaCertificate, _Guard, _certifier_digest, _construction_guard, _dual_engine_check,
    _is_int, _polya_normal_form, _stored_answer, polya_certify, polya_pair_certifies,
)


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
    previous = _cert._ACTIVE_CACHE                     # R1C C-2c: the cache global lives in certificates only
    if cache_dir is not None:
        from .cache import DiskCache

        _cert._ACTIVE_CACHE = DiskCache(cache_dir)
    else:
        _cert._ACTIVE_CACHE = None
    try:
        return _certify_run(family, progress, force_subdivide, workers, profile, budget_seconds)
    finally:
        _cert._ACTIVE_CACHE = previous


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
                _cert._FAULT_COUNT += 1              # a worker's count is not this process's: count it where it crosses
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
