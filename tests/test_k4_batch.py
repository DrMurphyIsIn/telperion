"""K-4 K4-0: `prove(units)` on fakes (K4_SHEET v0.3 sections 2.2, 2.3, 2.5; K4_0_NOTE v0.2; bb's review ecca937e
c-1..c-5), with no Lean.

A batch keeps each goal's three modules and three builds, and runs ONE composite replay per round of goals (kernel/
batch.py), judging each goal from its own five sections by the same rule as alone (the rungs' rule moved into
pipeline._GoalState). A fact of the whole replay that cannot be given to one goal (not OK, PROTOCOL, the closure's own
axioms: row 11b) re-runs every goal of the round alone, through the single-goal path. bb n-1: that a goal's PROBE
columns (S3, TELE) equal its alone ones is MEASURED at the block (B2), not true by construction; these fakes show the
Python path only.

The batch module is imported per test (`_kb`), so at RED each test, not the collection, fails."""
from __future__ import annotations

import importlib
import json
import re

import pytest
import sympy as sp

from telperion import prove as prove_mod
from telperion.checks.lean_replay import ReplayResult, closure_digest
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import KernelPipeline, ProveUnit, RungEvent
from telperion.kernel.prove_plan import prove_sections
from telperion.kernel.composite import render_composite
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import Status

from k4_world import BatchWorld, entries, gev

U = sp.Symbol("u", nonnegative=True)


def _kb():
    return importlib.import_module("telperion.kernel.batch")


def unit(world, name, events, namespace=None):
    return ProveUnit(name=name, expression="1 + u", expr=1 + U, symbols=(U,), namespace=namespace,
                     rungs=world.source(name, events))


def batch(world, units, **kw):
    return _kb().prove_batch(units, trusted_env="/env", vacuity=vacuity_outcome, **kw)


def alone(world, u):
    return KernelPipeline.prove(u, trusted_env="/env", vacuity=vacuity_outcome)


def status_of(res):
    return [(o.final.status, o.final.row) for o, _ in res]


@pytest.fixture(autouse=True)
def _no_ledger(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")


# ---------------------------------------------------------------- the batch exit code (Q-3)
@pytest.mark.parametrize("codes,want", [((0, 0, 0), 0), ((0, 12), 12), ((8, 12), 12), ((5, 9), 9), ((2, 11), 11),
                                        ((3, 4), 3), ((10, 6), 10), ((7, 5), 5), ((12, 8), 12), ((8, 2), 8)])
def test_batch_exit_order(codes, want):
    assert _kb().batch_exit(list(codes)) == want


def test_batch_exit_refuses_an_unknown_code():
    with pytest.raises(ValueError):
        _kb().batch_exit([0, 1])


# ---------------------------------------------------------------- acceptance, through the CLI door both ways
EXPR = {"gok": "1 + u", "gtie": "1 + u", "gcert": "1 + u", "gbad": "1 + u +", "gtwo": "1 + u", "gtri": "1 + u"}
EVENTS = {"gok": [gev("gok")], "gtie": [gev("gtie")], "gcert": [gev("gcert")], "gbad": [gev("gbad")],
          "gtwo": [gev("gtwo"), gev("gtwo", "SOSEmitter")],
          "gtri": [RungEvent(emitter="DirectPolyaEmitter", refused="certify refused")]}
KNOBS = {"gtie": {"tie": "TIE MISMATCH main is not a theorem"}, "gcert": {"build_rc": {(0, "cert"): 1}},
         "gtwo": {"build_rc": {(0, "cert"): 1}}}
FATES = {"checked": "gok", "tie_mismatch_row10": "gtie", "cert_build_fails_row5": "gcert",
         "input_refused_row1": "gbad", "rejected_then_checked_round2": "gtwo", "no_rung_triage": "gtri"}
DROP_KERNEL = ("timings", "olean_sha256", "checked_modules")
DROP_TOP = ("lean_block", "aux_lemma", "batch")


def _norm(j: dict) -> dict:
    j = {k: v for k, v in j.items() if k not in DROP_TOP}
    j["kernel"] = {k: v for k, v in j["kernel"].items() if k not in DROP_KERNEL}
    return json.loads(re.sub(r"TpK_[0-9a-f]{16}", "TpK_<rand>", json.dumps(j, sort_keys=True)))


def _cli_world(monkeypatch, tmp_path):
    from telperion import cli
    w = BatchWorld(monkeypatch, tmp_path, KNOBS)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, EVENTS[name]))
    return cli, w


@pytest.mark.parametrize("fate", list(FATES))
def test_acceptance_batch_equals_alone(fate, monkeypatch, tmp_path, capsys):
    """Sheet 2.5: a goal's batch JSON line equals its one-goal JSON on every field but timings, the rand-bearing
    fields (kernel.olean_sha256, kernel.checked_modules, lean_block, aux_lemma; any other TpK_<rand> normalised) and
    the batch object."""
    _kb()
    name = FATES[fate]
    cli, _w = _cli_world(monkeypatch, tmp_path)
    rc1 = cli.main(["prove", EXPR[name], "--symbols", "u", "--name", name, "--kernel", "--json", "--trials", "20"])
    one = json.loads(capsys.readouterr().out)
    cli, _w2 = _cli_world(monkeypatch, tmp_path)
    f = tmp_path / "goals.jsonl"
    f.write_text("".join(json.dumps({"expression": EXPR[n], "symbols": "u", "name": n}) + "\n" for n in EXPR),
                 encoding="utf-8")
    cli.main(["prove", "--kernel", "--goals", str(f), "--json", "--trials", "20"])
    lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    mine = lines[list(EXPR).index(name)]
    assert "batch" in mine and "batch" not in one
    a, b = _norm(one), _norm(mine)
    assert {"verdict", "label", "kernel_stage"} <= set(a) and "attempts" in a["kernel"] and "vacuity" in a["kernel"]
    assert a == b
    assert isinstance(rc1, int)


# ---------------------------------------------------------------- rounds, slicing, isolation
def test_rounds_and_round_numbers(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"build_rc": {(0, "cert"): 1}}})
    res = batch(w, [unit(w, "ga", [gev("ga")]), unit(w, "gb", [gev("gb"), gev("gb", "SOSEmitter")])])
    (oa, ia), (ob, ib) = res
    assert oa.final.status is Status.KERNEL_CHECKED and (ia.round, ia.size) == (1, 2)
    assert [a.status for a in ob.attempts] == [Status.KERNEL_REJECTED, Status.KERNEL_CHECKED]
    assert ob.final.status is Status.KERNEL_CHECKED and (ib.round, ib.size) == (2, 1)


def test_one_composite_per_round(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert [o.final.status for o, _ in res] == [Status.KERNEL_CHECKED] * 3
    assert w.composites == [["ga", "gb", "gc"]]
    assert sum(1 for r in w.replays if "TelperionK.runSection" not in r["src"]) == 0      # K4-1: no alone witnessed run
    assert w.w2 == [["ga", "gb", "gc"]]                                                    # K4-1: one W-2 per round


def test_each_goal_judged_from_its_own_slices(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"tie": "TIE MISMATCH main is not a theorem"}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert status_of(res) == [(Status.KERNEL_CHECKED, "14"), (Status.GATE_ERROR, "10"), (Status.KERNEL_CHECKED, "14")]
    assert w.composites == [["ga", "gb", "gc"], ["gb"]]               # K4-1 rule B-1: gb's row 10 is re-run alone


def test_a_raised_section_stays_with_its_goal(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"s3_raised": "maximum recursion depth"}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert status_of(res) == [(Status.KERNEL_CHECKED, "14"), (Status.GATE_ERROR, "13v"),
                              (Status.KERNEL_CHECKED, "14")]


SINGLES = {"replay_failed_row8": ({"replay": ("FAILED", "the kernel rejected a declaration")}, Status.KERNEL_REJECTED, "8"),
           "replay_error": ({"replay": ("ERROR", "lean exited 1: boom")}, Status.GATE_ERROR, "9"),
           "protocol": ({"protocol": True}, Status.GATE_ERROR, "9"),
           "memory_signal": ({"replay": ("ERROR", "lean exited 137")}, Status.INFRA, "3b"),
           "timeout": ({"replay": ("ERROR", "replay did not finish: timed out")}, Status.INFRA, "3b"),
           "closure_axioms_row11b": ({"closure_axioms": "propext,sorryAx"}, Status.AXIOMS_UNCLEAN, "11b")}


@pytest.mark.parametrize("case", list(SINGLES))
def test_singles_reaction(case, monkeypatch, tmp_path):
    """Sheet 2.3: a whole-replay fact re-runs every goal of the round alone; each verdict equals its alone verdict."""
    knob, status, row = SINGLES[case]
    w = BatchWorld(monkeypatch, tmp_path, {"gb": knob})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert status_of(res) == [(Status.KERNEL_CHECKED, "14"), (status, row), (Status.KERNEL_CHECKED, "14")]
    assert all(i.fell_back and i.why for _, i in res)
    assert w.composites == [["ga", "gb", "gc"], ["ga"], ["gb"], ["gc"]]
    w2 = BatchWorld(monkeypatch, tmp_path, {"gb": knob})
    solo = alone(w2, unit(w2, "gb", [gev("gb")]))
    assert (solo.final.status, solo.final.row) == (status, row)


def test_no_ledger_line_from_a_fallen_back_round(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "on")
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"replay": ("FAILED", "the kernel rejected a declaration")}})
    batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    lines = [json.loads(x) for x in (tmp_path / "home" / "kernel_ledger.jsonl").read_text().splitlines()]
    assert [(e["name"], e["status"]) for e in lines] == [("gb", "KERNEL_REJECTED")]


def test_setup_infra_ends_the_whole_batch(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    w.env_error = OSError("no env")
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert status_of(res) == [(Status.INFRA, "3b")] * 2 and w.builds == [] and w.replays == []


def test_setup_infra_keeps_an_input_refused_goal_at_10(monkeypatch, tmp_path):
    """bb c-2: alone, an input-refused goal returns before set-up; in a batch it stays INPUT_REFUSED (10)."""
    w = BatchWorld(monkeypatch, tmp_path)
    w.env_error = OSError("no env")
    res = batch(w, [unit(w, "ga", [gev("ga")]), unit(w, "gb", [gev("gb")], namespace="X"), unit(w, "gc", [gev("gc")])])
    assert [o.final.exit_code for o, _ in res] == [9, 10, 9]


def test_a_build_failure_leaves_the_round_others_proceed(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"build_rc": {(0, "cert"): 1}}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert status_of(res) == [(Status.KERNEL_CHECKED, "14"), (Status.KERNEL_REJECTED, "5"),
                              (Status.KERNEL_CHECKED, "14")]
    assert w.composites == [["ga", "gc"]]


# ---------------------------------------------------------------- F-5 (bb c-1) and the witness binding
def test_olean_sha256_is_the_goal_digest_in_a_batch(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    (oa, ia), (ob, ib) = res
    assert oa.olean_sha256 == closure_digest(entries(oa.rand)) and ob.olean_sha256 == closure_digest(entries(ob.rand))
    assert ia.round_olean_sha256 == ib.round_olean_sha256 == closure_digest(entries(oa.rand) + entries(ob.rand))
    assert oa.olean_sha256 != ia.round_olean_sha256
    w2 = BatchWorld(monkeypatch, tmp_path)
    solo = alone(w2, unit(w2, "ga", [gev("ga")]))
    assert solo.olean_sha256 == closure_digest(entries(solo.rand))


def test_witness_bound_to_the_goal_digest(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    for o, _ in res:
        assert o.final.status is Status.KERNEL_CHECKED and o.vacuity["outcome"] == "FULL"
        assert "witnessed replay" not in json.dumps(o.vacuity)


def test_witness_digest_mismatch_is_a_witness_problem(monkeypatch, tmp_path):
    other = entries("0" * 16)
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"witness_entries": other}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert res[0][0].vacuity["outcome"] == "FULL"
    assert "witnessed replay: its olean_sha256" in json.dumps(res[1][0].vacuity)


def test_witness_binding_needs_a_present_slice(monkeypatch, tmp_path):
    """Q-4: all three values present on both sides, as _same_binding requires; an empty witnessed closure binds to
    nothing."""
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"witness_entries": []}})
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert "witnessed replay: its olean_sha256" in json.dumps(res[1][0].vacuity)


# ---------------------------------------------------------------- the batch composite (F-9, F-10)
def test_batch_render_suffixes_every_namespace():
    kb = _kb()
    groups = [prove_sections(r, vacuity=True) for r in ("a" * 16, "b" * 16)]
    src = kb.render_batch(groups)
    names = re.findall(r"TelperionK\.(\w+)\.run\b", src)
    assert len(names) == 10 and len(set(names)) == 10
    assert names[:5] == ["Audit_0", "Tie_1", "Fingerprint_2", "S3_3", "Tele_4"] and names[5] == "Audit_5"
    assert "namespace TelperionK.Audit\n" not in src


def test_a_round_of_one_is_the_single_path(monkeypatch, tmp_path):
    """bb Q-6: a round of size 1 runs the single-goal path: its composite callback is render_composite's, byte for
    byte."""
    w = BatchWorld(monkeypatch, tmp_path)
    (o, i), = batch(w, [unit(w, "ga", [gev("ga")])])
    comp = [r for r in w.replays if "TelperionK.runSection" in r["src"]]
    assert len(comp) == 1 and i.size == 1 and i.round_olean_sha256 is None
    assert comp[0]["src"] == render_composite(P.prove_sections(o.rand, vacuity=True))


@pytest.mark.parametrize("case", ["one_group", "out_of_order", "same_rand_twice"])
def test_batch_plan_refusals(case):
    kb = _kb()
    a, b = prove_sections("a" * 16, vacuity=True), prove_sections("b" * 16, vacuity=True)
    groups = {"one_group": [a], "out_of_order": [a, list(reversed(b))], "same_rand_twice": [a, a]}[case]
    with pytest.raises(ValueError):
        kb.batch_plan(groups)


# ---------------------------------------------------------------- the API's guards (bb c-4)
def test_prove_batch_repeated_name_raises(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    with pytest.raises(ValueError):
        batch(w, [unit(w, "ga", [gev("ga")]), unit(w, "ga", [gev("ga")])])
    assert w.builds == [] and w.replays == [] and not any(e for e in w.log if e == "manifest")


def test_round_max_cuts_rounds_2_2_1(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    names = ["ga", "gb", "gc", "gd", "ge"]
    res = batch(w, [unit(w, n, [gev(n)]) for n in names], round_max=2)
    assert [(i.round, i.size) for _, i in res] == [(1, 2), (1, 2), (2, 2), (2, 2), (3, 1)]
    assert w.composites == [["ga", "gb"], ["gc", "gd"], ["ge"]]
    assert [o.final.status for o, _ in res] == [Status.KERNEL_CHECKED] * 5


def test_round_max_below_one_refused(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    for bad in (0, -1):
        with pytest.raises(ValueError):
            batch(w, [unit(w, "ga", [gev("ga")])], round_max=bad)
    assert w.builds == []
