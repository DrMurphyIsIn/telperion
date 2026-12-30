"""K-4 K4-5f: a rung builder's exception is an event, by the certify rule (K4_5f_NOTE v0.1 b831c651; bb a70b1611
p-1..p-6). At 2862aea `prove._rung_attempts` called the rung builder outside any try, so a builder that raised (seen
on real Lean: the no-symbol unit's SOS builder, ValueError "SOS families require at least one symbol") left prove_goal,
kernel_rungs, discharge and prove_batch with a traceback. Now: a CertificationError or ValueError while building the
family is the rung refusing; any other exception is a gate error at the new stage "family"; the next rung is tried
either way; the event carries the rung's fixed label (its emitter's class name). No Lean: the kernel rows run on
k4_world's fake world."""
from __future__ import annotations

import pytest
import sympy as sp

from telperion import cli
from telperion import prove as prove_mod
from telperion import tactic
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel_vacuity import vacuity_outcome

from k4_world import BatchWorld, gev

U = sp.Symbol("u", nonnegative=True)


@pytest.fixture(autouse=True)
def _env(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    for v in ("TELPERION_KERNEL_LOCK_WAIT", "TELPERION_LEAN_PGID_FILE", "TELPERION_KERNEL_CACHE"):
        monkeypatch.delenv(v, raising=False)


def _labelled(fn, label):
    fn.label = label
    return fn


def boom_rung(exc):
    def rung(t, s, n):
        raise exc
    return _labelled(rung, "BoomEmitter")


def _events(target, syms, rungs):
    from telperion.lean import LeanProfile
    return list(prove_mod._rung_attempts(target, syms, "goal", LeanProfile(namespace=("goal",)), rungs))


def test_builder_raising_is_a_family_gate():
    """(a) a builder raising RuntimeError: a gate event at stage family; the next rung still tried and emitted."""
    ev = _events(1 + U, (U,), [boom_rung(RuntimeError("boom")), prove_mod._direct_polya_rung])
    assert ev[0] == ("gate", "BoomEmitter", "family", "RuntimeError", "boom")
    assert ev[1][:2] == ("emitted", "DirectPolyaEmitter")


def test_builder_value_error_is_a_refusal():
    """(b) a builder raising ValueError: the rung refuses (the certify rule); the next rung tried."""
    ev = _events(1 + U, (U,), [boom_rung(ValueError("no")), prove_mod._direct_polya_rung])
    assert ev[0] == ("refused", "BoomEmitter", "ValueError") and ev[1][:2] == ("emitted", "DirectPolyaEmitter")


def test_no_symbol_goal_prove_goal():
    """(c) prove_goal(-1, ()): no traceback; the SOS builder's ValueError is a refusal (p-3: the result is not
    PROVED)."""
    r = prove_mod.prove_goal(sp.Integer(-1), ())
    assert ("SOSEmitter", "ValueError") in r.refusals and not r.proved


def test_no_symbol_goal_discharge_v1():
    """(d) discharge v1 with an Expr target and no symbols: a v1 response, the SOS refusal in it."""
    r = tactic.discharge(sp.Integer(-1), ())
    assert {"rung": "SOSEmitter", "type": "ValueError"} in r["refusals"] and r["proved"] is False


def test_no_symbol_unit_kernel_pipeline(monkeypatch, tmp_path):
    """(e) the no-symbol unit `2` through KernelPipeline.prove with the REAL kernel_rungs on the fake world, its first
    rung's Tie failing to build (NOT_TIED, as on real Lean): no traceback; the SOS refusal is recorded. K4-7 (bb
    181c1726 e-1) pinned it as the K-4 block's B8 showed it on real Lean: the final is DirectPolya's NOT_TIED (row 6,
    exit 6); no vacuity run. O-14c (bb Q-7): the RationalSOS builder now refuses no symbols with a ValueError, so
    the attempts are [NOT_TIED DirectPolya] alone, RationalSOS joins the refusals, and there is no gate error. B8
    showed the old list (a gate at family from RationalSOS) on real Lean; the new list was not run on Lean. The
    final verdict is unchanged. The rule "the first attempt that is not row 2 speaks" is held by test_o14_doors'
    test_first_attempt_not_row_2_speaks since this change."""
    w = BatchWorld(monkeypatch, tmp_path, {"h2": {"build_rc": {(0, "tie"): 1}}})
    two = sp.Integer(2)
    o = KernelPipeline.prove(ProveUnit(name="h2", expression="2", expr=two, symbols=(), namespace=None,
                                       rungs=prove_mod.kernel_rungs(two, (), name="h2")), trusted_env="/env",
                             vacuity=vacuity_outcome)
    assert ("SOSEmitter", "ValueError") in [tuple(r) for r in o.refusals] and o.final is not None
    assert w.builds
    assert (o.final.status.value, o.final.row, o.final.exit_code, o.final.emitter) == \
        ("NOT_TIED", "6", 6, "DirectPolyaEmitter")
    assert [(a.status.value, a.row, a.emitter) for a in o.attempts] == [("NOT_TIED", "6", "DirectPolyaEmitter")]
    assert [tuple(r) for r in o.refusals] == [("SOSEmitter", "ValueError"), ("RationalSOSEmitter", "ValueError")]
    j = cli._kernel_json(o, None)
    assert j["gate_errors"] == []
    assert o.vacuity is None and j["kernel"].get("vacuity") is None


def test_family_is_a_gate_stage():
    """(f) "family" is a gate stage; its status line says no Lean was emitted."""
    from telperion.trust.claims import GATE_STAGES, Status, status_line
    assert "family" in GATE_STAGES
    line = status_line(Status.GATE_ERROR, stage="family")
    assert line.startswith("telperion: GATE_ERROR at family - ") and "no Lean emitted" in line


def test_plain_prove_gate_at_family(monkeypatch, capsys):
    """(g) plain `prove` with a raising builder as the only rung: exit 11, the status line names the family stage."""
    monkeypatch.setattr(prove_mod, "_DEFAULT_RUNGS", (boom_rung(RuntimeError("boom")),))
    rc = cli.main(["prove", "1 + u", "--symbols", "u"])
    err = capsys.readouterr().err
    assert rc == 11 and "GATE_ERROR at family" in err, err[-300:]


def test_rung_labels():
    """(h) each default rung's label is the class name of the emitter it builds."""
    assert [r.label for r in prove_mod._DEFAULT_RUNGS] == ["DirectPolyaEmitter", "SOSEmitter", "RationalSOSEmitter"]
    for rung in prove_mod._DEFAULT_RUNGS[:2]:
        built = rung(U ** 2 + 1, (U,), "goal")
        assert built is not None and type(built[1]).__name__ == rung.label


def test_mcp_tools_cannot_reach_no_symbols(monkeypatch):
    """(i) the MCP tools refuse an empty symbols string (K4-5c, an empty name) before any rung. O-14 (a-5): MCP
    prove_goal now returns the INPUT_REFUSED status line for every refusal, a name refusal included (it raised
    before); discharge_goal still raises ExpressionRefused."""
    pytest.importorskip("mcp")
    from telperion import mcp_server as S
    from telperion.parsing import ExpressionRefused

    def reached(*a, **kw):
        raise AssertionError("a rung was reached")
    monkeypatch.setattr(prove_mod, "prove_goal", reached)
    monkeypatch.setattr(tactic, "discharge", reached)
    text = S.prove_goal("2", "")
    assert text.startswith("telperion: INPUT_REFUSED") and "the symbols: an empty name" in text, text
    with pytest.raises(ExpressionRefused):
        S.discharge_goal("2", "")


def test_kernel_door_family_stage(monkeypatch, tmp_path):
    """(j, bb p-1) the kernel pipeline on the fake world, a raising builder as the only rung: GATE_ERROR row 2, exit
    11; prove/4's and discharge v3's gate_errors[].stage are "family"; the status line names it; no Lean call."""
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "_DEFAULT_RUNGS", (boom_rung(RuntimeError("boom")),))
    o = KernelPipeline.prove(ProveUnit(name="ga", expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                                       rungs=prove_mod.kernel_rungs(1 + U, (U,), name="ga")), trusted_env="/env",
                             vacuity=vacuity_outcome)
    j = cli._kernel_json(o, None)
    assert (o.final.status.value, o.final.row, o.final.exit_code) == ("GATE_ERROR", "2", 11)
    assert [e["stage"] for e in j["gate_errors"]] == ["family"]
    assert "GATE_ERROR at family" in cli._kernel_status_line(o)
    v = tactic.discharge("1 + u", "u", aux_name="ga", kernel=True)
    assert v["version"] == 3 and [e["stage"] for e in v["gate_errors"]] == ["family"]   # R2-1a a-1: version 3
    assert w.builds == [] and w.replays == []


def test_batch_round_with_a_raising_builder(monkeypatch, tmp_path):
    """(k, bb p-2) a prove_batch round of good, raising, good on the fake world: no traceback; the two good goals as
    alone (KERNEL_CHECKED, not fallen back); the raising one GATE_ERROR at family."""
    from telperion.kernel.batch import prove_batch
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "_DEFAULT_RUNGS", (boom_rung(RuntimeError("boom")),))

    def unit(name, rungs):
        return ProveUnit(name=name, expression="1 + u", expr=1 + U, symbols=(U,), namespace=None, rungs=rungs)
    res = prove_batch([unit("ga", w.source("ga", [gev("ga")])),
                       unit("gb", prove_mod.kernel_rungs(1 + U, (U,), name="gb")),
                       unit("gc", w.source("gc", [gev("gc")]))], trusted_env="/env", vacuity=vacuity_outcome)
    (oa, ia), (ob, _ib), (oc, ic) = res
    assert oa.final.status.value == oc.final.status.value == "KERNEL_CHECKED" and not ia.fell_back and not ic.fell_back
    assert ob.final.status.value == "GATE_ERROR" and [e["stage"] for e in cli._kernel_json(ob, None)["gate_errors"]] \
        == ["family"]
