"""Round One C-7 (ROUND2_PLAN R2-0, the user's D-3 "Yes, add the job"): CI kernel-checks emitter output.

The workflow .github/workflows/emitter-kernel.yml runs this file in the pinned env (Lean v4.35.0, Mathlib v4.35.0 at
MATHLIB_REV). Each sample goal goes through the kernel pipeline exactly as `telperion prove --kernel` does: the rungs of
prove.kernel_rungs, then the three builds, one composite replay and kernel/verdict.judge.

- E-1: the 17 PROVED goals of tests/fixtures/k0b_c9_ma_corpus.json (the corpus K-2's Lean block checked) are each
  KERNEL_CHECKED, by the expected route (EXPECTED: DirectPolya 12, SOS 4, rational SOS 1), attributed, with clean
  axioms. A different winning route is a finding to read (bb's Q-4), so the route is asserted.
- E-2 and E-3: two must-fail plants on the first DirectPolya goal's emitted text, applied between the emitter and the
  pipeline. P-a, a wrong numerator: the Cert does not build, so KERNEL_REJECTED (verdict row 5). P-b, a weakened
  certificate with an extra hypothesis: the Cert builds and the Tie does not, so NOT_TIED (row 6). These are K-2's
  L5 and L22 shapes.
- E-4 (R1C backlog row 90, bb R-607, R-623): the constant goal `0 ≤ 1/2`, outside the corpus, is KERNEL_CHECKED by the
  first route, DirectPolyaEmitter, at the first attempt, attributed, with clean axioms. A local Lean block in the
  pinned environment measured that route on 2026-12-24; this row holds it in CI.

Without TELPERION_LEAN_ENV (and under tests/conftest.py's no-lake guard), the lean-marked rows skip; the one other
row pins the corpus file. tests/test_c7_emitter_kernel_workflow.py checks this file's markers and the workflow's
shape, with no Lean.
"""
from __future__ import annotations

import dataclasses
import hashlib
import json
import os
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "tests" / "fixtures" / "k0b_c9_ma_corpus.json"
CORPUS_MD5 = "f6adee29166dfa8bc3e7540647152305"
LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
needs_env = pytest.mark.skipif(not LEAN_ENV, reason="TELPERION_LEAN_ENV not set (built Mathlib project)")
CLEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

#: The winning route of each PROVED corpus goal, in the corpus's order. K-2's Lean block measured 12, 4 and 1;
#: test_c7_emitter_kernel_workflow's W-4 holds this list equal to the corpus's own refusals, read in prove's rung order.
EXPECTED = (
    "DirectPolyaEmitter",  # goal 00
    "SOSEmitter",  # goal 01
    "RationalSOSEmitter",  # goal 02
    "SOSEmitter",  # goal 03
    "DirectPolyaEmitter",  # goal 04
    "DirectPolyaEmitter",  # goal 05
    "DirectPolyaEmitter",  # goal 06
    "DirectPolyaEmitter",  # goal 07
    "DirectPolyaEmitter",  # goal 08
    "DirectPolyaEmitter",  # goal 09
    "DirectPolyaEmitter",  # goal 10
    "DirectPolyaEmitter",  # goal 11
    "SOSEmitter",  # goal 12
    "SOSEmitter",  # goal 13
    "DirectPolyaEmitter",  # goal 14
    "DirectPolyaEmitter",  # goal 15
    "DirectPolyaEmitter",  # goal 16
)


def proved_rows() -> list[dict]:
    return [r for r in json.loads(CORPUS.read_text(encoding="utf-8"))["rows"] if r["verdict"] == "PROVED"]


def plant_wrong_numerator(lean: str) -> str:
    """P-a: the first integer literal on the right-hand side of the certificate's `hkey` identity, plus one."""
    m = re.search(r"\n(\s+)= \((\d+)", lean)
    if m is None:
        raise ValueError("no `= (<integer>` line to plant in")
    n = int(m.group(2))
    return lean[:m.start(2)] + str(n + 1) + lean[m.end(2):]


def plant_weakened(lean: str) -> str:
    """P-b: the certificate theorem gains a hypothesis `(hextra : v ≤ 0)` after its first `(hv : 0 ≤ v)`: a weaker
    statement whose proof still builds, which no longer ties to the asked one."""
    m = re.search(r"\(h(\w+) : 0 ≤ \1\)", lean)
    if m is None:
        raise ValueError("no `(hv : 0 ≤ v)` binder to plant after")
    return lean[:m.end()] + f" (hextra : {m.group(1)} ≤ 0)" + lean[m.end():]


def goal(i: int):
    import sympy as sp
    row = proved_rows()[i]
    return sp.sympify(row["goal"]), tuple(sp.sympify(s) for s in row["symbols"])


def unit(i: int, plant=None, seen: list | None = None):
    """The ProveUnit `telperion prove --kernel` builds for corpus goal i (cli._cmd_prove_kernel, with the parsed
    expression given directly). With `plant`, the FIRST rung that emitted text has its text planted and the ladder
    stops there, so the verdict is that rung's. With `seen` (bb R-301 c-2), each emitted text's (emitter, md5) is
    appended to it as the ladder yields it."""
    from telperion.kernel.pipeline import ProveUnit
    from telperion.prove import kernel_rungs
    expr, syms = goal(i)
    source = kernel_rungs(expr, syms, name="Goal")
    rungs = source
    if seen is not None and plant is None:
        def rungs(namespace):
            for e in source(namespace):
                if e.lean is not None:
                    seen.append((e.emitter, hashlib.md5(e.lean.encode("utf-8")).hexdigest()))
                yield e
    if plant is not None:
        def rungs(namespace):
            for e in source(namespace):
                if e.lean is not None:
                    yield dataclasses.replace(e, lean=plant(e.lean))
                    return
                yield e
    return ProveUnit(name="Goal", expression=str(expr), expr=expr, symbols=syms, namespace=None, rungs=rungs)


def const_unit():
    """E-4: the ProveUnit `telperion prove --kernel` builds for the constant goal 0 ≤ 1/2 (symbols u), as unit()
    does."""
    import sympy as sp
    from telperion.kernel.pipeline import ProveUnit
    from telperion.prove import kernel_rungs
    expr, syms = sp.Rational(1, 2), (sp.Symbol("u", nonnegative=True),)
    return ProveUnit(name="Goal", expression=str(expr), expr=expr, symbols=syms, namespace=None,
                     rungs=kernel_rungs(expr, syms, name="Goal"))


def first_direct_polya() -> int:
    return EXPECTED.index("DirectPolyaEmitter")


def test_the_corpus_fixture_is_the_k2_corpus():
    assert hashlib.md5(CORPUS.read_bytes()).hexdigest() == CORPUS_MD5
    assert len(proved_rows()) == len(EXPECTED) == 17


@pytest.fixture(scope="module")
def manifest():
    from lean_env import session_trusted_manifest
    return session_trusted_manifest(LEAN_ENV)


@pytest.fixture
def kernel(manifest, monkeypatch, tmp_path):
    """The pipeline as the CLI calls it, with the ledger in a temp folder and the build cache off."""
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path))
    monkeypatch.delenv("TELPERION_KERNEL_CACHE", raising=False)
    from telperion.kernel.pipeline import KernelPipeline
    from telperion.kernel_vacuity import vacuity_outcome

    def run(u):
        return KernelPipeline.prove(u, vacuity=vacuity_outcome, strict_vacuity=False)
    return run


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("i", range(17), ids=[f"goal{i:02d}-{e}" for i, e in enumerate(EXPECTED)])
def test_E1_each_sample_goal_is_kernel_checked_by_its_route(kernel, i):
    seen: list = []
    v = kernel(unit(i, seen=seen)).final
    print(f"C-7 GOAL {i:02d} emitted {seen} | {v.status.value if v else None} | emitter {v and v.emitter} | row "
          f"{v and v.row}", flush=True)                       # bb R-301 c-2: each emitted md5 by its outcome
    assert v is not None and v.status.value == "KERNEL_CHECKED", (i, v and (v.row, v.stage, v.detail[:800]))
    assert v.emitter == EXPECTED[i], (i, v.emitter)
    assert v.attributed is True and set(v.axioms or ()) <= CLEAN_AXIOMS, (i, v.attributed, v.axioms)


@pytest.mark.lean
@needs_env
def test_E2_a_wrong_numerator_is_kernel_rejected_at_the_cert_build(kernel):
    v = kernel(unit(first_direct_polya(), plant_wrong_numerator)).final
    assert (v.status.value, v.row, v.emitter) == ("KERNEL_REJECTED", "5", "DirectPolyaEmitter"), (v.row, v.detail[:800])


@pytest.mark.lean
@needs_env
def test_E3_a_weakened_certificate_builds_and_is_not_tied(kernel):
    v = kernel(unit(first_direct_polya(), plant_weakened)).final
    assert (v.status.value, v.row, v.emitter) == ("NOT_TIED", "6", "DirectPolyaEmitter"), (v.row, v.detail[:800])


@pytest.mark.lean
@needs_env
def test_E4_the_constant_goal_one_half_is_kernel_checked_by_the_first_route(kernel):
    out = kernel(const_unit())
    v = out.final
    assert v is not None and v.status.value == "KERNEL_CHECKED", (v and (v.row, v.stage, v.detail[:800]))
    assert (v.emitter, len(out.attempts)) == ("DirectPolyaEmitter", 1), [(a.emitter, a.row) for a in out.attempts]
    assert v.attributed is True and set(v.axioms or ()) <= CLEAN_AXIOMS, (v.attributed, v.axioms)
