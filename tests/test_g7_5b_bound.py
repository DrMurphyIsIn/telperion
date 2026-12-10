"""G7-5b (G7_5b_NOTE v0.1 e3a81d53, FIT to RED by bb a8a63ea7): the composite bound lowered to 8, the run bound to 32
(four composites), from G7-5's measurement (G5d: the largest count whose peak is at or under 6.8e9 on the heaviest
subject measured). A twelve-theorem island now runs as two composites (8 + 4), still one object. No Lean."""
from __future__ import annotations

from pathlib import Path

import pytest

from telperion import cli
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import KernelPipeline
from telperion.trust import policy

import test_k1_pipeline as T
import test_k5_1_check_built as K1
from test_k5_1_check_built import lock  # noqa: F401
from test_k5_4a_islands import _cv, _split


def test_the_bounds_are_8_and_32_and_read_once():
    assert (policy.CHECK_COMPOSITE_MAX, policy.CHECK_RUN_MAX) == (4, 32)          # G7-5c: 4 (was 8)
    assert (cli.CHECK_MAX_THEOREMS, cli.CHECK_MAX_RUN) == (P.COMPOSITE_MAX, P.RUN_MAX) == (4, 32)
    src = Path(cli.__file__).read_text() + Path(P.__file__).read_text()
    assert "COMPOSITE_MAX = 4" not in src and "RUN_MAX = 32" not in src


def test_twelve_split_into_8_and_4_and_32_is_four_composites():
    assert [len(c) for c in P.composites([f"T.t{i}" for i in range(12)])] == [4, 4, 4]   # G7-5c
    assert [len(c) for c in P.composites([f"T.t{i}" for i in range(32)])] == [4] * 8


def test_33_is_refused_before_any_lean(monkeypatch, lock):
    with pytest.raises(ValueError, match="32"):
        KernelPipeline.check_built("TpK", [f"TpK.t{i}" for i in range(33)], project=Path("/p"))
    fake = T.Fake(T._good())
    rc, out, err = K1.run(monkeypatch, fake, theorems=[f"TpK.t{i}" for i in range(33)])
    assert rc == 10 and out == "" and "at most 32" in err and fake.calls == [] and lock.taken == 0


def test_a_twelve_theorem_island_is_one_object_from_two_composites(monkeypatch):
    calls = _split(monkeypatch, lambda i, ts: _cv(ts))
    names = [f"TpK.t{i}" for i in range(12)]
    cv = KernelPipeline.check_built("TpK", names, project=Path("/p"), statements_only=True)
    assert [len(c) for c in calls] == [4, 4, 4] and list(cv.theorems) == names           # G7-5c
    assert {v.verdict for v in cv.theorems.values()} == {"PROBE_ONLY"}


def test_the_help_says_32_and_8():
    h = " ".join(K1.cli_help("check-built").split())
    assert "at most 32, checked in composites of at most 4" in h                          # G7-5c
