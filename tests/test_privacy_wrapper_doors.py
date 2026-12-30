"""A bad TELPERION_LEAN_WRAPPER is a set-up failure at every door that runs Lean (bb's review of privacy commit 1,
r-1), and island replay shows the whole wrapper as one token (r-2).

r-1: a setting whose program is missing makes default_wrapper() raise ValueError. No door may end in a traceback:
- the kernel path (prove --kernel, --goals, the API): INFRA (exit 9), row 3b, before any build or replay;
- island replay: IslandError, before anything is run (the CLI: exit 1, its one-line message);
- probe-negation, fingerprint, audit-closure: their own error exit (2), before their Lean step;
- mission freeze --fingerprints: ValueError before any fingerprint, which its caller turns into exit 1.
r-2: the replay log and REPLAY.md show the setting's words (env, assignments, options, paths) as `<wrapper>`.
"""
from __future__ import annotations

import json
import lzma
import stat
from pathlib import Path
from types import SimpleNamespace

import pytest

from k4_world import BatchWorld, gev
from telperion import cli, islands
from telperion import prove as prove_mod
from telperion.checks import fingerprint as fingerprint_mod
from telperion.checks import lean_replay
from telperion.checks import negation_probe as np_mod
from telperion import closure_audit
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel_vacuity import vacuity_outcome
import sympy as sp

VAR = "TELPERION_LEAN_WRAPPER"
U = sp.Symbol("u", nonnegative=True)


@pytest.fixture
def bad(monkeypatch, tmp_path):
    monkeypatch.setenv(VAR, f"env SLOTS_FOR_TEST=1 {tmp_path / 'absent-wrapper.sh'}")
    monkeypatch.setattr(lean_replay, "_WARNED", [False])
    return monkeypatch


@pytest.fixture
def world(bad, tmp_path):
    bad.setenv("TELPERION_KERNEL_LEDGER", "off")
    w = BatchWorld(bad, tmp_path)
    bad.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


def _never(*a, **k):
    raise AssertionError("a Lean step was reached")


# ---------------------------------------------------------------- the kernel path: INFRA 9 before any build
def test_R1_kernel_api_is_infra_before_any_build(world):
    o = KernelPipeline.prove(ProveUnit(name="ga", expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                                       rungs=prove_mod.kernel_rungs(1 + U, (U,), name="ga")), trusted_env="/env",
                             vacuity=vacuity_outcome)
    assert (o.final.status.value, o.final.row, o.final.exit_code) == ("INFRA", "3b", 9)
    assert VAR in o.final.detail
    assert world.builds == [] and world.replays == []


def test_R1_kernel_cli_is_infra(world, capsys):
    rc = cli.main(["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"])
    out = capsys.readouterr()
    j = json.loads(out.out)
    assert rc == 9 and j["verdict"] == "INFRA" and VAR in j["detail"]
    assert "Traceback" not in out.err
    assert world.builds == [] and world.replays == []


def test_R1_kernel_goals_are_infra(world, tmp_path, capsys):
    f = tmp_path / "goals.jsonl"
    f.write_text("".join(json.dumps({"expression": "1 + u", "symbols": "u", "name": n}) + "\n" for n in ("ga", "gb")),
                 encoding="utf-8")
    rc = cli.main(["prove", "--kernel", "--goals", str(f), "--json"])
    out = capsys.readouterr()
    lines = [json.loads(x) for x in out.out.splitlines()]
    assert rc == 9 and [x["verdict"] for x in lines] == ["INFRA", "INFRA"]
    assert all(VAR in x["detail"] for x in lines) and "Traceback" not in out.err
    assert world.builds == [] and world.replays == []


def test_R1_discharge_kernel_true_is_infra(world):
    """bb z-4: discharge(kernel=True), contract version 3 (R2-1a a-1; version 2 before), the same door: INFRA, no
    kernel check, no build."""
    from telperion import tactic
    v = tactic.discharge("1 + u", "u", aux_name="ga", kernel=True)
    assert v["version"] == 3 and v["verdict"] == "INFRA" and v["kernel_checked"] is False and VAR in v["detail"]
    assert world.builds == [] and world.replays == []


def test_R1_mcp_prove_kernel_is_infra(bad):
    """bb z-4: the MCP tool prove_kernel, end to end through its real worker process: INFRA, the setting named. The
    wrapper is resolved before the set-up, so no trusted env is needed for this answer, and nothing reaches Lean
    (the suite's no-lake guard holds in the worker too). Needs mcp: it skips in the blocked form."""
    pytest.importorskip("mcp")
    anyio = pytest.importorskip("anyio")
    from telperion import mcp_server as S
    j = json.loads(anyio.run(S.prove_kernel, "1 + u", "u", "ga"))
    assert j["verdict"] == "INFRA" and VAR in j["detail"]


# ---------------------------------------------------------------- island replay: IslandError before anything runs
def test_R1_island_replay_api(bad, tmp_path):
    calls = []
    with pytest.raises(islands.IslandError, match=VAR):
        islands.replay_island(tmp_path / "repo", "demo", run=lambda *a, **k: calls.append(a), tools=tmp_path / "t",
                              leanlock=islands.FROM_SETTING)
    assert calls == []


def test_R1_island_replay_cli(bad, tmp_path, capsys):
    bad.setattr(islands, "subprocess_run", _never)
    rc = cli.main(["island", "replay", "demo", "--root", str(tmp_path), "--tools", str(tmp_path / "t")])
    err = capsys.readouterr().err
    assert rc == 1 and "IslandError" in err and VAR in err and "Traceback" not in err


# ---------------------------------------------------------------- the older Lean commands: their own error exit
def test_R1_probe_negation(bad, tmp_path, capsys):
    bad.setattr(np_mod, "run_probe", _never)
    rc = cli.main(["probe-negation", "--project", str(tmp_path), "--module", "M", "--theorem", "M.t"])
    out = capsys.readouterr()
    assert rc == 2 and VAR in out.out + out.err and "Traceback" not in out.err


def test_R1_fingerprint(bad, tmp_path, capsys):
    bad.setattr(fingerprint_mod, "run_fingerprint", _never)
    rc = cli.main(["fingerprint", "--project", str(tmp_path), "--import", "M", "--target", "M.t"])
    out = capsys.readouterr()
    assert rc == 2 and VAR in out.out + out.err and "Traceback" not in out.err


def test_R1_audit_closure(bad, tmp_path, capsys):
    bad.setattr(closure_audit, "run_closure_audit_replayed", _never)
    rc = cli.main(["audit-closure", "--project", str(tmp_path), "--import", "M", "--target", "M.t"])
    out = capsys.readouterr()
    assert rc == 2 and VAR in out.out + out.err and "Traceback" not in out.err


def test_R1_mission_freeze_fingerprints(bad, tmp_path):
    import telperion.missions.process as process_mod
    bad.setattr(process_mod, "compute_statement_fingerprints", _never)
    args = SimpleNamespace(fingerprints=True, wrapper=None, timeout=None, trusted_env=None, trusted_manifest=None,
                           olean_dirs=None, memory_mb=None)
    with pytest.raises(ValueError, match=VAR):
        cli._statement_fingerprints_for(args, tmp_path)


# ---------------------------------------------------------------- r-2: the whole prefix is one token in the log
def test_R2_replay_log_shows_the_wrapper_as_one_token(monkeypatch, tmp_path):
    import test_islands as TI
    w = tmp_path / "bin" / "w.sh"
    w.parent.mkdir()
    w.write_text("#!/bin/sh\nexec \"$@\"\n")
    w.chmod(w.stat().st_mode | stat.S_IXUSR)
    monkeypatch.setenv(VAR, f"env SLOTS_FOR_TEST=1 --ignore-environment-not {w}")
    run = TI.FakeRun(probes={TI.THEOREMS[1]: TI._probe_doc(TI.THEOREMS[1], "WITNESSED")})
    root = tmp_path / "repo"
    TI._island(root, replay=None)
    from k5_check_fixtures import register_readings     # B-1 (bb F-1): readings, so the run concludes and is logged
    register_readings(root, {t: islands.INNER_NOTHING for t in TI.THEOREMS}, reader="test-reader", name="demo")
    tools = TI._tools(tmp_path)
    islands.replay_island(root, "demo", run=run, tools=tools, date="2026-10-31", leanlock=islands.FROM_SETTING)
    assert any(c[:4] == ["env", "SLOTS_FOR_TEST=1", "--ignore-environment-not", str(w)] for c in run.calls)
    shown = []
    for p in (root / "islands" / "demo").rglob("*"):
        if p.is_file():
            data = p.read_bytes()
            shown.append(lzma.decompress(data).decode("utf-8", "replace") if p.suffix == ".xz"
                         else data.decode("utf-8", "replace"))
    text = "\n".join(shown)
    assert "<wrapper> lake" in text
    for word in ("SLOTS_FOR_TEST", "--ignore-environment-not", str(w), "w.sh"):
        assert word not in text, word
