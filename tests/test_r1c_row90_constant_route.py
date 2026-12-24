"""R1C backlog row 90 (bb R-607): the kernel door's route for the constant goal `0 ≤ 1/2`, without Lean.

A local Lean block in the pinned environment (2026-12-24) measured `prove --kernel` on `0 ≤ 1/2`: at the untyped
statements' tip it reached KERNEL_CHECKED by the first route, DirectPolyaEmitter. These rows pin the two facts that
result rests on, on the REAL ladder (prove.kernel_rungs: sympy certification and emission, no pipeline, no Lean):
- R90-a: the ladder tries DirectPolyaEmitter first for this goal;
- R90-b: DirectPolyaEmitter's text for it states the constant's type, `((1) / (2) : ℝ)`, closed by norm_num.
They do NOT show that Lean accepts the text; only a Lean run does.
"""
from __future__ import annotations

import sympy as sp

from telperion import prove

U = sp.Symbol("u", nonnegative=True)


def _events():
    return list(prove.kernel_rungs(sp.Rational(1, 2), (U,), name="goal")(("TelperionK.goal",)))


def test_the_first_rung_for_one_half_is_direct_polya():
    events = _events()
    assert events and events[0].emitter == "DirectPolyaEmitter", [e.emitter for e in events]


def test_direct_polyas_text_for_one_half_states_the_constants_type():
    dp = [e for e in _events() if e.emitter == "DirectPolyaEmitter"]
    assert len(dp) == 1 and dp[0].refused is None and dp[0].stage_error is None, dp
    assert "((1) / (2) : ℝ)" in dp[0].lean and "norm_num" in dp[0].lean, dp[0].lean
