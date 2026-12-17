"""The atomic single-goal backend operation.

`prove_goal(target, symbols)` is the primitive an external prover loop, a
benchmark harness, or an autoformalization front-door calls: one scalar
inequality goal ``0 <= target`` (symbols assumed ``>= 0``) in, a self-contained
Lean theorem out as emitted Lean, which the Lean kernel checks when you build it — or, on refusal, the same FALSE /
NOT_POLYA / CERTIFIABLE triage `diagnose` gives, so the caller learns *why* and
(for FALSE) gets an exact rational counterexample.

The trust model is unchanged: `prove_goal` only runs the enforced
certify -> validate -> emit workflow on a one-instance family; a wrong
certificate is still a Lean compile error, never a false theorem.  This module
adds no new trusted surface — it is a thin, deterministic front door onto the
existing pipeline plus emitter auto-selection.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence

import sympy as sp

from .certify import CertificationError, certify
from .diagnose import diagnose_expr
from .emit import DirectPolyaEmitter
from .family import GridSpec, InequalityFamily
from .lean import LeanProfile
from .workflow import ValidationReport, emit


@dataclass(frozen=True)
class ProofResult:
    """Outcome of a single-goal proof attempt.

    ``verdict`` is one of PROVED (a certificate emitted as Lean in ``lean``, emitter named; the Lean kernel checks it
    when you build it, nothing here compiles it), FALSE
    (rational ``counterexample``), NOT_POLYA_IN_THIS_FORM (remedy ``hints``),
    or CERTIFIABLE (the goal is true and in-shape but no wired emitter closed
    it — a coverage gap, not a soundness event), or GATE_ERROR (no rung closed
    and at least one failed inside Telperion's own certify or emit step: a
    Telperion bug, not a verdict on the goal; K-0b C9).

    ``refusals`` lists each rung certify refused, as (rung, exception type);
    ``gate_errors`` each rung that hit a gate error, as (rung, stage, exception
    type, message), stage "certify" or "emit". A rung is named by its emitter.
    """

    proved: bool
    verdict: str
    lean: str | None = None
    emitter: str | None = None
    detail: str = ""
    counterexample: dict | None = None
    hints: tuple[str, ...] = ()
    refusals: tuple[tuple[str, str], ...] = ()
    gate_errors: tuple[tuple[str, str, str, str], ...] = ()

    def render(self) -> str:
        if self.proved:
            return f"PROVED via {self.emitter}"
        out = [f"{self.verdict}: {self.detail}"]
        if self.counterexample:
            wit = ", ".join(f"{k} = {v}" for k, v in self.counterexample.items())
            out.append(f"  witness: {wit}")
        out.extend(f"  hint: {h}" for h in self.hints)
        return "\n".join(out)


def door_a_status(res: ProofResult, *, json_hint: bool) -> str:
    """B-2 (PE-3; bb c774cc76 g-4): Door A's words for an emitted certificate, built once for both doors: the
    CERTIFICATE_EMITTED status line of trust.claims, and, when an earlier rung hit a gate error, how many. The CLI
    passes json_hint=True (it has --json, so the words point to its gate_errors); the MCP tool passes json_hint=False."""
    from .trust.claims import Status, status_line

    line = status_line(Status.CERTIFICATE_EMITTED, emitter=res.emitter)
    if res.gate_errors:
        line += f" (earlier rung(s) hit GATE_ERROR: {len(res.gate_errors)}"
        line += "; see --json gate_errors)" if json_hint else ")"
    return line


# A rung builds the (family, emitter) pair for one certificate shape, or returns
# None when the shape does not apply to this target.  The ladder is tried in
# order; the first rung that certifies AND emits wins.  This is the Phase-0.1
# kind-router: v1.1 covers the rational-inequality workhorse (Pólya) plus a
# polynomial-nonnegativity fallback (exact SOS, which reaches the interior ties
# Pólya cannot).  Putinar / Handelman / WZ / CG rungs slot in here next.
def _base_family(target: sp.Expr, syms: tuple, name: str) -> InequalityFamily:
    return InequalityFamily(
        name=name,
        symbols=syms,
        grid=GridSpec([("_", [0])]),
        lean_name=lambda pt: name.lower(),
        target=lambda pt: target,
    )


def _direct_polya_rung(target: sp.Expr, syms: tuple, name: str):
    return _base_family(target, syms, name), DirectPolyaEmitter()


def _sos_rung(target: sp.Expr, syms: tuple, name: str):
    # SOS proves `0 <= p` over ALL reals for a polynomial p (an exact rational
    # PSD-Gram decomposition) — a strictly stronger claim than the nonneg-orthant
    # goal, so it soundly discharges it, and it reaches perfect-square interior
    # ties Pólya refuses.  Non-polynomial targets fall through untouched; a
    # polynomial that is not globally SOS makes certify refuse, so no false claim.
    if not target.is_polynomial(*syms):
        return None
    from .emit_sos import SOSEmitter, sos_family

    fam = sos_family(
        name=name,
        symbols=syms,
        grid=GridSpec([("_", [0])]),
        lean_name=lambda pt: name.lower(),
        target=lambda pt: target,
    )
    return fam, SOSEmitter()


def _rational_sos_rung(target: sp.Expr, syms: tuple, name: str):
    # Artin/Positivstellensatz: `0 <= p` over ALL reals for a polynomial p that
    # is nonnegative but NOT a sum of squares (e.g. Motzkin), via a strictly
    # positive multiplier q with `q·p = Σ dᵢℓᵢ²`.  Strictly more general than the
    # plain SOS rung, so it sits after it.  Needs the SDP finder (cvxpy); absent
    # it, find_rational_sos returns None and this rung is skipped.
    # O-14c (bb Q-7): no symbols is refused before sympy, as the SOS builder refuses it (a ValueError, so the rung
    # refuses by the certify rule); sympy's GeneratorsNeeded made it a gate error at family before.
    if not syms:
        raise ValueError("rational-SOS families require at least one symbol")
    if not target.is_polynomial(*syms):
        return None
    from .emit_rational_sos import (
        RationalSOSEmitter, find_rational_sos, rational_sos_family,
    )

    found = find_rational_sos(target, syms)
    if found is None:
        return None
    q, sos = found
    fam = rational_sos_family(
        name=name,
        symbols=syms,
        grid=GridSpec([("_", [0])]),
        lean_name=lambda pt: name.lower(),
        spec=lambda pt: (target, q, sos),
    )
    return fam, RationalSOSEmitter()


#: K4-5f: each rung's fixed label, the class name of the emitter it builds, so a rung whose builder raises (no emitter
#: exists yet) still has the event field the others have.
_direct_polya_rung.label = "DirectPolyaEmitter"
_sos_rung.label = "SOSEmitter"
_rational_sos_rung.label = "RationalSOSEmitter"

_DEFAULT_RUNGS = (_direct_polya_rung, _sos_rung, _rational_sos_rung)


def prove_goal(
    target: sp.Expr,
    symbols: Sequence[sp.Symbol],
    *,
    name: str = "Goal",
    namespace: tuple[str, ...] | None = None,
    emitters: Sequence[object] | None = None,
    trials: int = 400,
) -> ProofResult:
    """Certify and emit ``0 <= target`` as one Lean theorem, or triage the refusal.

    ``symbols`` are the free variables (assumed nonnegative).  On success the
    returned ``lean`` is a complete, stamped, self-contained theorem; on failure
    the caller gets the triage so it can branch (retry lifted, hand off, give up).

    Without ``emitters`` the kind-router ladder is used (Pólya, then SOS).
    Passing ``emitters`` overrides it with those emitters over the base family
    (back-compat / explicit control).
    """
    syms = tuple(symbols)
    profile = LeanProfile(namespace=namespace or (name,))
    refusals: list[tuple[str, str]] = []
    gate_errors: list[tuple[str, str, str, str]] = []
    for ev in _rung_attempts(target, syms, name, profile, _select_rungs(emitters)):
        if ev[0] == "refused":
            refusals.append(ev[1:])
        elif ev[0] == "gate":
            gate_errors.append(ev[1:])
        else:
            rname, lean = ev[1], ev[2]
            return ProofResult(
                proved=True,
                verdict="PROVED",
                lean=lean,
                emitter=rname,
                detail=f"certified and emitted via {rname}",
                refusals=tuple(refusals),
                gate_errors=tuple(gate_errors),
            )
    return _triage(target, syms, trials, refusals, gate_errors)


def _select_rungs(emitters):
    if emitters is not None:
        out = []
        for e in emitters:
            def rung(t, s, n, e=e):
                return _base_family(t, s, n), e
            rung.label = type(e).__name__                      # K4-5f
            out.append(rung)
        return out
    return _DEFAULT_RUNGS


def _rung_attempts(target, syms: tuple, name: str, profile: LeanProfile, rungs):
    """Each rung in order, lazily: ("refused", rung, exception type), ("gate", rung, stage, exception type, message)
    or ("emitted", rung, lean). prove_goal stops at the first emitted; kernel_rungs hands each to the kernel."""
    # a one-instance family has no family validation to run; the record says so (K-0b C9)
    green = ValidationReport(checks=(("single-goal: no family validation", True),))

    # Classified by STAGE, not by type (K-0b C9, bb J-1): inside certify a
    # CertificationError or ValueError is the rung refusing; any other type there,
    # and any exception inside emit (LintError etc. are ValueErrors too), is a
    # gate error. Either way the next rung is tried.
    # K4-5f (bb c-1): the family builder is a stage too, by the certify rule: a CertificationError or ValueError
    # while building the family is the rung refusing, any other exception a gate error at stage "family"; the event
    # carries the rung's fixed label (its emitter's class name), since no emitter exists yet.
    for rung in rungs:
        label = getattr(rung, "label", getattr(rung, "__name__", "rung"))
        try:
            built = rung(target, syms, name)
        except (CertificationError, ValueError) as exc:
            yield ("refused", label, type(exc).__name__)
            continue
        except Exception as exc:
            yield ("gate", label, "family", type(exc).__name__, str(exc))
            continue
        if built is None:
            continue
        fam, emitter = built
        rname = type(emitter).__name__
        try:
            certified = certify(fam)
        except (CertificationError, ValueError) as exc:
            yield ("refused", rname, type(exc).__name__)
            continue
        except Exception as exc:
            yield ("gate", rname, "certify", type(exc).__name__, str(exc))
            continue
        try:
            result = emit(certified, profile, [emitter], green)
        except Exception as exc:
            yield ("gate", rname, "emit", type(exc).__name__, str(exc))
            continue
        yield ("emitted", rname, next(iter(result.files.values())))


def kernel_rungs(target: sp.Expr, symbols: Sequence[sp.Symbol], *, name: str = "Goal",
                 emitters: Sequence[object] | None = None):
    """The rung source `prove --kernel` hands kernel/pipeline (K-2 K2-9): called with the namespace the pipeline
    forces (("TelperionK.<name>",)), it yields one kernel.pipeline.RungEvent per rung, lazily, so a rung is
    certified and emitted only when the pipeline asks for it. The emitter's theorem is `name.lower()`, as every rung's
    family names it."""
    syms = tuple(symbols)

    def source(namespace: tuple[str, ...]):
        from .kernel.pipeline import RungEvent
        profile = LeanProfile(namespace=tuple(namespace))
        for ev in _rung_attempts(target, syms, name, profile, _select_rungs(emitters)):
            if ev[0] == "refused":
                yield RungEvent(emitter=ev[1], refused=ev[2])
            elif ev[0] == "gate":
                yield RungEvent(emitter=ev[1], stage_error=tuple(ev[2:]))
            else:
                yield RungEvent(emitter=ev[1], lean=ev[2], theorem=name.lower())
    return source


def _triage(target, syms: tuple, trials: int, refusals, gate_errors=()) -> ProofResult:
    """No rung emitted: GATE_ERROR when one failed inside Telperion, else diagnose's FALSE / NOT_POLYA / CERTIFIABLE."""
    refusals, gate_errors = list(refusals), list(gate_errors)
    if gate_errors:
        return ProofResult(
            proved=False,
            verdict="GATE_ERROR",
            detail="; ".join(f"{r} {st} step raised {ty}: {msg}" for r, st, ty, msg in gate_errors),
            refusals=tuple(refusals),
            gate_errors=tuple(gate_errors),
        )
    diag = diagnose_expr(target, syms, trials=trials)
    return ProofResult(
        proved=False,
        verdict=diag.verdict,
        detail=diag.detail,
        counterexample=diag.counterexample,
        hints=diag.hints,
        refusals=tuple(refusals),
    )
