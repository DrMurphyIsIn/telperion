"""K-5 M-2 (bb 95c398bd), after main 57b61c1 (the privacy merge) came into telperion/k5: K-5's doors and the
TELPERION_LEAN_WRAPPER setting. w-4: a bad setting is INFRA 9 at check-built, before the lock, through the privacy
step's prefix helper (cli._wrapper_arg); probe-negation's second replay resolves the prefix by the same helper and,
on a bad setting, is not run (no traceback, the line says why). The unset line (lean_replay.default_wrapper, once per
process) sits beside K5-5's one line. s-1: the "not the pinned toolchain" phrase is one constant, written by the
replay's set-up and read by full_reading. No Lean."""
from __future__ import annotations

from pathlib import Path
from types import SimpleNamespace

import pytest

from telperion import cli
from telperion.checks import lean_replay
from telperion.checks import negation_probe as np_
from telperion.checks.negation_probe import ProbeResult
from telperion.kernel.pipeline import KernelPipeline
from telperion.trust import policy

import test_k1_pipeline as T
import test_k5_1_check_built as K1
import test_k5_5_probe_fields as K55
from test_k5_1_check_built import lock  # noqa: F401  (the kernel-lock stand-in)

VAR = "TELPERION_LEAN_WRAPPER"


@pytest.fixture
def bad(monkeypatch, tmp_path):
    monkeypatch.setenv(VAR, f"env SLOTS_FOR_TEST=1 {tmp_path / 'absent-wrapper.sh'}")
    monkeypatch.setattr(lean_replay, "_WARNED", [False])
    return monkeypatch


def _never(*a, **k):
    raise AssertionError("a Lean step was reached")


def test_w4_check_built_with_a_bad_setting_is_infra_9_before_the_lock(bad, lock):
    rc, out, err = K1.run(bad, _never)
    assert rc == 9 and out == "" and VAR in err and "INFRA" in err and "Traceback" not in err
    assert lock.taken == 0


def test_w4_probe_negations_second_replay_with_a_bad_setting_is_not_run(bad):
    bad.setattr(lean_replay, "run_replay", _never)
    args = SimpleNamespace(wrapper=None, island=None, file=None, module="TpK", witness=None, project="/p",
                           timeout=60, trusted_env=None, trusted_manifest=None, olean_dirs=None, memory_mb=None)
    res = ProbeResult("PROBE_ONLY", "no counterexample", T.OLEAN, list(T.CLOSURE), ["propext"])
    fields, line = cli._probe_full_reading(args, "TpK.t", res)
    assert fields == {"examined": None, "label_v3": None, "inner": None}          # G7-3: inner
    assert "full-telescope reading was not run" in line and VAR in line


def test_the_unset_line_sits_beside_k5_5s_one_line(monkeypatch):
    monkeypatch.delenv(VAR, raising=False)
    monkeypatch.setattr(lean_replay, "_WARNED", [False])
    rc, out, err, _calls = K55.run(monkeypatch)
    lines = err.splitlines()
    assert rc == 0
    assert len([ln for ln in lines if "no Lean lock wrapper is set" in ln]) == 1
    assert len([ln for ln in lines if ln.startswith("probe-negation TpK.t:")]) == 1


def test_s1_the_not_pinned_phrase_is_one_constant_written_and_read(monkeypatch):
    env = lean_replay.PinnedEnv(root="/env", toolchain="leanprover/lean4:v4.36.0", lean="/env/bin/lean",
                                libdir="/env/lib/lean", entries=())
    monkeypatch.setattr(lean_replay, "pinned_env", lambda *a, **k: env)
    monkeypatch.setattr(lean_replay, "run_lean", _never)
    r = lean_replay.run_replay("TpK", "cb", trusted_env=Path("/env"), wrapper=[],
                               pinned_toolchain=policy.PINNED_TOOLCHAIN)
    assert r.status == "ERROR" and lean_replay.NOT_PINNED_PHRASE in r.detail
    status, facts, why = KernelPipeline.full_reading(
        "TpK", "TpK.t", vacuity=lambda **k: {}, bind=(T.OLEAN, list(T.CLOSURE)), trusted_env=Path("/env"),
        wrapper=[], pinned_toolchain=policy.PINNED_TOOLCHAIN)
    assert (status, facts) == ("not-run", None) and lean_replay.NOT_PINNED_PHRASE in why
