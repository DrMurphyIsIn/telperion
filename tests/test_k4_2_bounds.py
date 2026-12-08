"""K-4 K4-2: BATCH_MAX and the two lower-only bounds, on fakes, with no Lean (K4_2_NOTE v0.2 db38cd1c; bb's review
e4a82fd5, p-1..p-3; K4_SHEET v0.4 2.4, F-6).

- trust.policy.BATCH_MAX = 4, prove_batch's round_max default: a guess until the K-4 block measures it (K4-7).
- TELPERION_LEAN_MEMORY_MB (1 to 8192) and TELPERION_KERNEL_ROUND_MAX (1 to BATCH_MAX) are read once, in
  pipeline._setup, before anything is built. Each takes min() with the caller's value, so it can only lower. Any other
  value is the set-up's INFRA: row 3b, exit 9. They govern the kernel pipeline only.
- The bound reaches every Lean call path: the builds, the alone composite, the alone witnessed run, a round's
  composite, W-2 and the B-1 single re-runs (one test id each, bb p-1). Inside run_replay, the list run and the replay
  both carry --memory=N: tests/test_lean_replay.py::test_memory_flag_plumbing holds that already.
- The JSON records what the run used: kernel.memory_mb, one-goal and batch alike, and batch.round_max (bb p-3).
- A memory signal in a round is a whole-replay fact: every built goal goes alone, never a retry at that size."""
from __future__ import annotations

import importlib
import json

import pytest
import sympy as sp

from telperion import cli
from telperion import prove as prove_mod
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import Status

from k4_world import BatchWorld, gev

U = sp.Symbol("u", nonnegative=True)
MEM, RND = "TELPERION_LEAN_MEMORY_MB", "TELPERION_KERNEL_ROUND_MAX"
TIE_BAD = "TIE MISMATCH main is not a theorem"


def _kb():
    return importlib.import_module("telperion.kernel.batch")


def unit(world, name, events):
    return ProveUnit(name=name, expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                     rungs=world.source(name, events))


def batch(world, units, **kw):
    return _kb().prove_batch(units, trusted_env="/env", vacuity=vacuity_outcome, **kw)


def alone(world, u, **kw):
    return KernelPipeline.prove(u, trusted_env="/env", vacuity=vacuity_outcome, **kw)


def kind_of(src: str) -> str:
    if "S3W_" in src:
        return "w2"
    if "runTied" in src:
        return "round"
    return "composite" if "TelperionK.runSection" in src else "witnessed"


@pytest.fixture(autouse=True)
def _env(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    monkeypatch.delenv(MEM, raising=False)
    monkeypatch.delenv(RND, raising=False)


# ---------------------------------------------------------------- BATCH_MAX
def test_batch_max_is_4_and_prove_batch_default():
    import inspect
    kb = _kb()
    assert kb.BATCH_MAX == 4 and inspect.signature(kb.prove_batch).parameters["round_max"].default == 4


@pytest.fixture
def door(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


def goals_file(tmp_path, rows):
    f = tmp_path / "goals.jsonl"
    f.write_text("".join(json.dumps({"expression": e, "symbols": "u", "name": n}) + "\n" for n, e in rows),
                 encoding="utf-8")
    return str(f)


def test_goals_door_cuts_rounds_of_batch_max(door, tmp_path, capsys):
    rows = [(f"g{i}", "1 + u") for i in range(9)]
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, rows), "--json"])
    lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    assert rc == 0 and [j["batch"]["size"] for j in lines] == [4] * 8 + [1]


# ---------------------------------------------------------------- the memory bound, per Lean call path (bb p-1)
PATHS = ("builds", "alone_composite", "alone_witnessed", "round_composite", "w2", "singles")


@pytest.mark.parametrize("path", PATHS)
def test_memory_bound_reaches_each_lean_call_path(path, monkeypatch, tmp_path):
    monkeypatch.setenv(MEM, "4096")
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"tie": TIE_BAD}} if path == "singles" else {})
    if path in ("builds", "alone_composite", "alone_witnessed"):
        alone(w, unit(w, "ga", [gev("ga")]))
    else:
        batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    if path == "builds":
        got = list(w.build_memory)
    else:
        want = {"alone_composite": "composite", "alone_witnessed": "witnessed", "round_composite": "round",
                "w2": "w2", "singles": "composite"}[path]
        got = [r.get("memory_mb") for r in w.replays if kind_of(r["src"]) == want]
    assert got and all(m == 4096 for m in got), got


def test_memory_variable_unset_keeps_8192(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w, unit(w, "ga", [gev("ga")]))
    batch(w, [unit(w, n, [gev(n)]) for n in ("gb", "gc")])
    assert o.memory_mb == 8192 and set(w.build_memory) == {8192}
    assert {r.get("memory_mb") for r in w.replays} == {8192}


def test_memory_variable_never_raises_the_callers_bound(monkeypatch, tmp_path):
    monkeypatch.setenv(MEM, "4096")
    w = BatchWorld(monkeypatch, tmp_path)
    assert alone(w, unit(w, "ga", [gev("ga")]), memory_mb=2048).memory_mb == 2048
    assert alone(w, unit(w, "gb", [gev("gb")]), memory_mb=None).memory_mb == 4096


@pytest.mark.parametrize("value", ["0", "8193", "-1", "abc", "", "4096.0"])
def test_memory_variable_refused(value, monkeypatch, tmp_path):
    monkeypatch.setenv(MEM, value)
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w, unit(w, "ga", [gev("ga")]))
    assert (o.final.status, o.final.row, o.final.stage, o.final.exit_code) == (Status.INFRA, "3b", "setup", 9)
    assert MEM in o.final.detail and w.builds == [] and w.replays == []


def _doors(which, var, value, monkeypatch, tmp_path, capsys):
    """(rc, JSON lines or stderr) through a door with `var` set to `value`."""
    monkeypatch.setenv(var, value)
    if which == "one_goal":
        rc = cli.main(["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"])
        return rc, [json.loads(capsys.readouterr().out)]
    if which == "goals":
        f = goals_file(tmp_path, [("ga", "1 + u"), ("gb", "1 + u +"), ("gc", "1 + u")])
        rc = cli.main(["prove", "--kernel", "--goals", f, "--json"])
        return rc, [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    rc = cli.main(["prove", "1 + u", "--symbols", "u"])
    return rc, capsys.readouterr()


DOORS = ("one_goal", "goals", "plain")


def _check_door(which, rc, got, door, monkeypatch, var, capsys):
    if which == "one_goal":
        j = got[0]
        assert rc == 9 and j["verdict"] == "INFRA" and j["kernel_stage"] == "setup" and door.builds == []
    elif which == "goals":
        assert [j["verdict"] for j in got] == ["INFRA", "INPUT_REFUSED", "INFRA"] and rc == 9 and door.builds == []
    else:
        monkeypatch.delenv(var)
        rc0 = cli.main(["prove", "1 + u", "--symbols", "u"])
        base = capsys.readouterr()
        assert rc == rc0 and got.out == base.out and "INFRA" not in got.err


@pytest.mark.parametrize("which", DOORS)
def test_memory_variable_refused_at_the_doors(which, door, monkeypatch, tmp_path, capsys):
    rc, got = _doors(which, MEM, "0", monkeypatch, tmp_path, capsys)
    _check_door(which, rc, got, door, monkeypatch, MEM, capsys)


# ---------------------------------------------------------------- the round variable (bb p-2)
def test_round_variable_lowers(monkeypatch, tmp_path):
    monkeypatch.setenv(RND, "2")
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc", "gd", "ge")])
    assert [(i.round, i.size) for _, i in res] == [(1, 2), (1, 2), (2, 2), (2, 2), (3, 1)]
    assert {i.round_max for _, i in res} == {2}


def test_round_variable_unset_keeps_batch_max(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert {i.round_max for _, i in res} == {_kb().BATCH_MAX}


def test_round_variable_never_raises_the_callers_round_max(monkeypatch, tmp_path):
    monkeypatch.setenv(RND, "3")
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")], round_max=1)
    assert [(i.size, i.round_max) for _, i in res] == [(1, 1), (1, 1)]
    w2 = BatchWorld(monkeypatch, tmp_path)
    res = batch(w2, [unit(w2, n, [gev(n)]) for n in ("ga", "gb")], round_max=8)
    assert {i.round_max for _, i in res} == {3}


@pytest.mark.parametrize("case", ["zero", "above_cap", "sign", "text", "empty"])
def test_round_variable_refused(case, monkeypatch, tmp_path):
    value = {"zero": "0", "above_cap": str(_kb().BATCH_MAX + 1), "sign": "+2", "text": "abc", "empty": ""}[case]
    monkeypatch.setenv(RND, value)
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert all((o.final.status, o.final.row, o.final.stage, o.final.exit_code) == (Status.INFRA, "3b", "setup", 9)
               and RND in o.final.detail for o, _ in res)
    assert w.builds == [] and w.replays == []


@pytest.mark.parametrize("which", DOORS)
def test_round_variable_refused_at_the_doors(which, door, monkeypatch, tmp_path, capsys):
    rc, got = _doors(which, RND, "0", monkeypatch, tmp_path, capsys)
    _check_door(which, rc, got, door, monkeypatch, RND, capsys)


# ---------------------------------------------------------------- a memory signal in a round
@pytest.mark.parametrize("detail", ["lean exited 137", "lean exited -6"])
def test_memory_signal_in_w2_is_singles(detail, monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"w2_replay": ("ERROR", detail)}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert all(i.fell_back and "witnessed replay" in i.why for _, i in res)
    assert [o.final.status for o, _ in res] == [Status.KERNEL_CHECKED] * 3


def test_memory_signal_round_not_retried(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"replay": ("ERROR", "lean exited 137")}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc", "gd")], round_max=2)
    assert w.composites == [["ga", "gb"], ["ga"], ["gb"], ["gc", "gd"]]
    assert [i.fell_back for _, i in res] == [True, True, False, False]


# ---------------------------------------------------------------- the record (bb p-3)
@pytest.mark.parametrize("which", ["one_goal", "goals"])
def test_json_records_the_bounds(which, door, monkeypatch, tmp_path, capsys):
    monkeypatch.setenv(MEM, "4096")
    monkeypatch.setenv(RND, "2")
    if which == "one_goal":
        cli.main(["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"])
        j = json.loads(capsys.readouterr().out)
        assert j["kernel"]["memory_mb"] == 4096
    else:
        f = goals_file(tmp_path, [("ga", "1 + u"), ("gb", "1 + u"), ("gc", "1 + u")])
        cli.main(["prove", "--kernel", "--goals", f, "--json"])
        lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
        assert [(j["kernel"]["memory_mb"], j["batch"]["round_max"], j["batch"]["size"]) for j in lines] == \
            [(4096, 2, 2), (4096, 2, 2), (4096, 2, 1)]


def test_help_states_the_bounds(capsys):
    with pytest.raises(SystemExit):
        cli.main(["prove", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    for phrase in (f"rounds of at most {_kb().BATCH_MAX} goals", "TELPERION_LEAN_MEMORY_MB lowers",
                   "TELPERION_KERNEL_ROUND_MAX lowers", "for the kernel pipeline only", "INFRA (exit 9)"):
        assert phrase in out, phrase
