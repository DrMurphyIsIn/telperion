"""G7-5c (bb REVIEW_G7_6_RUN_RECORD 7fffaf5b m-1): by the registered rule the composite bound is 4, not 8: the G7-6 run
measured zeta-zeros-v2's statements at 6.874e9 with 8 theorems and 6.633e9 with 4. The run bound stays 32 (eight
composites). No Lean."""
from __future__ import annotations

from pathlib import Path

from telperion import cli
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import KernelPipeline
from telperion.trust import policy

import test_k5_1_check_built as K1
from test_k5_4a_islands import _cv, _split


def test_the_bounds_are_4_and_32():
    assert (policy.CHECK_COMPOSITE_MAX, policy.CHECK_RUN_MAX) == (4, 32)
    assert (cli.CHECK_MAX_THEOREMS, cli.CHECK_MAX_RUN) == (P.COMPOSITE_MAX, P.RUN_MAX) == (4, 32)


def test_twelve_split_into_three_fours_and_32_into_eight():
    assert [len(c) for c in P.composites([f"T.t{i}" for i in range(12)])] == [4, 4, 4]
    assert [len(c) for c in P.composites([f"T.t{i}" for i in range(32)])] == [4] * 8


def test_a_twelve_theorem_island_is_one_object_from_three_composites(monkeypatch):
    calls = _split(monkeypatch, lambda i, ts: _cv(ts))
    names = [f"TpK.t{i}" for i in range(12)]
    cv = KernelPipeline.check_built("TpK", names, project=Path("/p"), statements_only=True)
    assert [len(c) for c in calls] == [4, 4, 4] and list(cv.theorems) == names


def test_the_help_and_the_comment_say_4():
    assert "at most 32, checked in composites of at most 4" in " ".join(K1.cli_help("check-built").split())
    src = Path(policy.__file__).read_text()
    assert "6.874e9" in src and "CHECK_COMPOSITE_MAX = 4" in src
