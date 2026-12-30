"""K-4 K4-0: the batch door, `telperion prove --kernel --goals FILE --json` (K4_SHEET v0.3 section 2.5; K4_0_NOTE v0.2
section 2.5; bb's review ecca937e n-4, n-5), on fakes, with no Lean.

FILE is JSON lines, each exactly {"expression", "symbols", "name"} (all strings; symbols as --symbols, comma-separated).
Refused with exit 10 before anything runs (one INPUT_REFUSED status line on stderr, nothing on stdout): --goals without
--kernel or --json, with an expression or --namespace; an unreadable or empty file; a line that is not such an object
(a blank line included, n-5); a name repeated in the file. A per-line expression that does not parse is that goal's
INPUT_REFUSED, and the others run. Output: one telperion.prove/4 line per goal, in file order, each with a `batch`
object; the one-goal output has no `batch` key (n-4). The exit is batch_exit of the goals' exits."""
from __future__ import annotations

import json

import pytest

from telperion import cli
from telperion import prove as prove_mod

from k4_world import BatchWorld, gev


@pytest.fixture
def world(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


def goals_file(tmp_path, rows, raw=None):
    f = tmp_path / "goals.jsonl"
    f.write_text(raw if raw is not None else "".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
    return str(f)


def row(name, expression="1 + u", symbols="u"):
    return {"expression": expression, "symbols": symbols, "name": name}


def refused(capsys, rc):
    o = capsys.readouterr()
    return rc == 10 and o.out == "" and "INPUT_REFUSED" in o.err


def test_goals_without_json_refused(world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [row("ga")])])
    assert refused(capsys, rc) and world.builds == []


def test_goals_without_kernel_refused(world, tmp_path, capsys):
    rc = cli.main(["prove", "--goals", goals_file(tmp_path, [row("ga")]), "--json"])
    assert refused(capsys, rc) and world.builds == []


def test_goals_with_expression_refused(world, tmp_path, capsys):
    rc = cli.main(["prove", "1 + u", "--kernel", "--goals", goals_file(tmp_path, [row("ga")]), "--json"])
    assert refused(capsys, rc) and world.builds == []


def test_goals_with_namespace_refused(world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [row("ga")]), "--json", "--namespace", "X"])
    assert refused(capsys, rc) and world.builds == []


def test_goals_repeated_name_refused_nothing_runs(world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [row("ga"), row("ga")]), "--json"])
    assert refused(capsys, rc) and world.builds == [] and world.replays == []


@pytest.mark.parametrize("raw", ['not json\n', '{"expression": "1 + u", "symbols": "u", "name": "ga", "x": 1}\n',
                                 '{"expression": "1 + u", "name": "ga"}\n',
                                 '{"expression": 1, "symbols": "u", "name": "ga"}\n',
                                 '{"expression": "1 + u", "symbols": "u", "name": "ga"}\n\n'],
                         ids=["not_json", "extra_key", "missing_key", "non_string", "blank_line"])
def test_goals_bad_line_refused(raw, world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [], raw=raw), "--json"])
    assert refused(capsys, rc) and world.builds == []


def test_goals_empty_file_refused(world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [], raw=""), "--json"])
    assert refused(capsys, rc)


def test_goals_one_bad_expression_only_that_goal_refused(world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [row("ga"), row("gb", "1 + u +"), row("gc")]),
                   "--json"])
    lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    assert [j["verdict"] for j in lines] == ["KERNEL_CHECKED", "INPUT_REFUSED", "KERNEL_CHECKED"] and rc == 10


def test_goals_output_one_line_per_goal_in_order(world, tmp_path, capsys):
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [row(n) for n in ("ga", "gb", "gc")]), "--json"])
    lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    assert rc == 0 and len(lines) == 3 and all(j["schema"] == "telperion.prove/4" for j in lines)   # R2-1a a-1: prove/4
    assert [set(j["batch"]) for j in lines] == [{"round", "size", "fell_back", "why", "round_olean_sha256",
                                                  "witnessed_shared", "round_max"}] * 3  # K4-1 j-3, K4-2 p-3
    assert [j["batch"]["size"] for j in lines] == [3, 3, 3]
    assert [j["kernel"]["statement_text"] for j in lines] == [lines[0]["kernel"]["statement_text"]] * 3


def test_goals_exit_is_batch_exit(world, tmp_path, capsys):
    world.knobs["gb"] = {"build_rc": {(0, "cert"): 1}}                      # gb: 5
    world.knobs["gc"] = {"tie": "TIE MISMATCH main is not a theorem"}      # gc: 11
    rc = cli.main(["prove", "--kernel", "--goals", goals_file(tmp_path, [row("ga"), row("gb"), row("gc")]), "--json"])
    lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    assert [j["verdict"] for j in lines] == ["KERNEL_CHECKED", "KERNEL_REJECTED", "GATE_ERROR"]
    assert rc == 11                                                         # 11 comes before 5 in the batch order


def test_expression_still_required_without_goals(world, capsys):
    with pytest.raises(SystemExit) as e:
        cli.main(["prove", "--kernel", "--json"])
    assert e.value.code == 2


def test_one_goal_json_has_no_batch_key(world, capsys):
    """bb n-4: the batch key is additive and only under --goals; the one-goal output is unchanged."""
    rc = cli.main(["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"])
    j = json.loads(capsys.readouterr().out)
    assert rc == 0 and "batch" not in j and j["schema"] == "telperion.prove/4"   # R2-1a a-1: prove/4
