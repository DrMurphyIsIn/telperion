"""K-2 K2-9d: bb's review of K2-9b/9c and the runner v0.1 (REVIEW_K2_9bc_AND_RUNNER_v0.1_bb, d78bcad9), X-1 and X-4.

- X-1: the default wrapper, leanlock.sh, ends `"$@"; exit $?`, so a Lean killed by signal N arrives as 128 + N, not as
  a negative rc. INFRA (row 3b) is now rc < 0 OR rc >= 128, for the three builds and for the replay's
  "lean exited N" (both forms are seen: CI showed `lean exited -6`). A plain rc 1 is still the build's own failure.
- X-4: an exception in reassemble after KERNEL_CHECKED gives GATE_ERROR at stage "reassemble" (checked, but it cannot
  be shown): never a traceback, never exit 0 without the text."""
from __future__ import annotations

from pathlib import Path

import pytest

from telperion.checks.build import BuildResult
from telperion.checks.lean_replay import ReplayResult
from telperion.kernel.verdict import judge
from telperion.trust.claims import Status, status_line

from test_k2_verdict import builds, good


@pytest.mark.parametrize("rc", [-9, -6, 128, 134, 137, 143, 255])
@pytest.mark.parametrize("stage", ["stmt", "cert", "tie"])
def test_x1_a_signalled_build_is_infra(rc, stage):
    v = judge(good(builds=builds(**{stage: BuildResult(False, rc, Path("/x"), "")})))
    assert (v.row, v.status, v.stage) == ("3b", Status.INFRA, f"build_{stage}")


@pytest.mark.parametrize("rc,row,status", [(1, "5", Status.KERNEL_REJECTED), (2, "5", Status.KERNEL_REJECTED),
                                           (127, "5", Status.KERNEL_REJECTED)])
def test_x1_an_ordinary_exit_is_the_builds_own_failure(rc, row, status):
    v = judge(good(builds=builds(cert=BuildResult(False, rc, Path("/x"), ""))))
    assert (v.row, v.status) == (row, status)


def test_x1_the_detail_names_the_signal():
    v = judge(good(builds=builds(cert=BuildResult(False, 137, Path("/x"), ""))))
    assert "signal 9" in v.detail and "137" in v.detail
    assert "signal 9" in judge(good(builds=builds(cert=BuildResult(False, -9, Path("/x"), "")))).detail


@pytest.mark.parametrize("detail", ["lean exited 134: 'Abort'", "lean exited 137: ''", "list run: lean exited 143: ''",
                                    "lean exited -6: 'x'", "list run: lean exited -9: ''", "lean exited 255: ''"])
def test_x1_a_signalled_replay_is_infra(detail):
    v = judge(good(replay=ReplayResult("ERROR", detail)))
    assert (v.row, v.status, v.stage) == ("3b", Status.INFRA, "replay")


@pytest.mark.parametrize("detail", ["lean exited 1: 'x'", "lean exited 127: ''", "lean exited 12: ''",
                                    "lean exited 1280: ''"])
def test_x1_an_ordinary_replay_exit_is_not_infra(detail):
    assert judge(good(replay=ReplayResult("ERROR", detail))).row == "9"


# ---------------------------------------------------------------- X-4
def test_x4_a_reassembly_error_is_gate_error_not_a_crash(monkeypatch, tmp_path):
    from telperion.kernel import assemble as A
    from test_k2_pipeline_prove import World, ev, run

    def boom(m, *, olean_sha256):
        raise ValueError("planted reassembly failure")
    monkeypatch.setattr(A, "reassemble", boom)
    w = World(monkeypatch, tmp_path)
    out = run(w, [ev()])
    v = out.final
    assert (v.status, v.stage, v.row, v.exit_code) == (Status.GATE_ERROR, "reassemble", "14r", 11)
    assert "planted reassembly failure" in v.detail and out.reassembly is None


def test_x4_through_the_cli(capsys, monkeypatch, tmp_path):
    from telperion.cli import main
    from telperion.kernel import assemble as A
    from telperion.kernel import pipeline as P
    from k3_world import VacuityWorld
    from test_k2_pipeline_prove import ev
    # K3-5b (bb): through the real door WITH the real vacuity function: VacuityWorld's fake composite carries the S3
    # and TELE slices and answers the witnessed replay, so the real kernel_vacuity.vacuity_outcome gives FULL, row
    # 14, then the planted re-assembly failure gives 14r. Nothing is patched away; the first stderr line below
    # (stage reassemble, not vacuity) already shows the label reached FULL (s-1).
    w = VacuityWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(A, "reassemble", lambda m, *, olean_sha256: (_ for _ in ()).throw(KeyError("x")))
    monkeypatch.setattr("telperion.prove.kernel_rungs", lambda *a, **k: w.source([ev()]))
    rc = main(["prove", "1 + u", "--kernel", "--name", "goal"])
    out, err = capsys.readouterr()
    assert (rc, out) == (11, "")
    assert err.splitlines()[0] == status_line(Status.GATE_ERROR, stage="reassemble")
    assert "Traceback" not in err
    assert len(w.replays) == 2 and "⟨0, le_rfl, trivial⟩" in w.replays[1]["src"]       # the witnessed replay ran


def test_x4_the_stage_line():
    assert status_line(Status.GATE_ERROR, stage="reassemble").endswith("step (a Telperion bug, please report it); "
                                                                       "no Lean shown")
