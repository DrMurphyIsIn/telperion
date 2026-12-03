"""K-2 K2-9b: bb's review of K2-8/K2-9 at 483cb87 (REVIEW_K2_8_9_483cb87_bb, afe4cb89), r-1..r-3 and nits s-1..s-3.

- r-1: the emitter's theorem is `name.lower()`; validate_input puts it through the name rule, so `--name Theorem` is
  INPUT_REFUSED (10), not GATE_ERROR (11). The later validate refusal stays as the second line.
- r-2: every rung of prove's default ladder reports an emitter name that is a TIE_TACTICS key (else every rung
  would be NOT_TIED 3t). No Lean.
- r-3: ledger write errors go into JSON (kernel.ledger_errors) and onto one stderr line; no verdict changes.
- s-1: under --kernel, JSON `over_all_reals` is false: the checked claim is R2's statement on the nonnegative
  domain (statement_text), whatever the certificate states.
- s-2: the outcome's per-rung facts are taken from the final verdict's own rung (paired, not found by equality).
- s-3: a GATE_ERROR at a kernel stage says "no Lean shown" (tested in test_k2_cli)."""
from __future__ import annotations

import json

import pytest
import sympy as sp

from telperion import prove
from telperion.cli import main
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import ProveOutcome
from telperion.kernel.tie_tactics import TIE_TACTICS
from telperion.kernel.validate import InputRefused, validate_input
from telperion.kernel.verdict import RungVerdict
from telperion.trust.claims import Status


# ---------------------------------------------------------------- r-1
@pytest.mark.parametrize("name", ["Theorem", "Def", "Sorry", "This", "By", "End", "Namespace"])
def test_r1_a_name_whose_lowercase_is_a_keyword_is_input_refused(name):
    with pytest.raises(InputRefused, match="lowercase"):
        validate_input(name, ("u",), None)


@pytest.mark.parametrize("name", ["Goal", "goal", "Goal_2", "MyLemma", "TypeA"])
def test_r1_ordinary_names_pass(name):
    assert validate_input(name, ("u",), None) is None


def test_r1_through_the_cli(capsys, monkeypatch):
    def boom(*a, **k):
        raise AssertionError("Lean reached")
    monkeypatch.setattr(P, "build_module", boom)
    monkeypatch.setattr(P, "run_replay", boom)
    rc = main(["prove", "1 + u", "--kernel", "--name", "Theorem"])
    out, err = capsys.readouterr()
    assert (rc, out) == (10, "") and err.startswith("telperion: INPUT_REFUSED")


# ---------------------------------------------------------------- r-2
X, Y, U = (sp.Symbol(n, nonnegative=True) for n in ("x", "y", "u"))
MOTZKIN = 1 + X ** 4 * Y ** 2 + X ** 2 * Y ** 4 - 3 * X ** 2 * Y ** 2


def test_r2_the_default_ladder_is_the_three_known_rungs():
    assert [r.__name__ for r in prove._DEFAULT_RUNGS] == ["_direct_polya_rung", "_sos_rung", "_rational_sos_rung"]


@pytest.mark.parametrize("rung,target,syms", [("_direct_polya_rung", 1 + U, (U,)), ("_sos_rung", 1 + U, (U,)),
                                              ("_rational_sos_rung", MOTZKIN, (X, Y))])
def test_r2_each_default_rung_reports_a_tie_tactics_key(rung, target, syms):
    built = getattr(prove, rung)(target, syms, "goal")
    assert built is not None, f"{rung} did not build on its probe target"
    name = type(built[1]).__name__
    assert name in TIE_TACTICS, name


def test_r2_the_rung_source_reports_the_class_name():
    first = next(prove.kernel_rungs(1 + U, (U,), name="goal")(("TelperionK.goal",)))
    assert first.emitter == "DirectPolyaEmitter" and first.emitter in TIE_TACTICS


# ---------------------------------------------------------------- r-3 and s-1 through the CLI (a fake pipeline)
D = "d" * 64
REASM = f"/- re-assembly {D} -/\n\nimport Mathlib\n\nnamespace TpK_x\nend TpK_x\n"


def checked(emitter="SOSEmitter"):
    return RungVerdict(Status.KERNEL_CHECKED, "14", "checked", "", emitter, True, ("propext",))


def fake(monkeypatch, out):
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(lambda unit, **kw: out))


def test_r3_ledger_errors_in_json_and_on_stderr(capsys, monkeypatch):
    v = RungVerdict(Status.NOT_TIED, "6", "build_tie", "the tie module did not build (exit 1)", "SOSEmitter")
    fake(monkeypatch, ProveOutcome(final=v, attempts=[v], ledger_errors=["OSError: disk full"]))
    rc = main(["prove", "1 + u", "--kernel"])
    _out, err = capsys.readouterr()
    lines = err.splitlines()
    assert rc == 6 and lines[-1] == ("telperion: ledger: could not record the attempt (OSError: disk full); the "
                                     "verdict is unchanged")
    assert sum("ledger" in ln for ln in lines) == 1
    rc = main(["prove", "1 + u", "--kernel", "--json"])
    resp = json.loads(capsys.readouterr().out)
    assert rc == 6 and resp["kernel"]["ledger_errors"] == ["OSError: disk full"]


def test_r3_no_ledger_line_without_errors(capsys, monkeypatch):
    v = RungVerdict(Status.NOT_TIED, "6", "build_tie", "x", "SOSEmitter")
    fake(monkeypatch, ProveOutcome(final=v, attempts=[v]))
    main(["prove", "1 + u", "--kernel"])
    assert "ledger" not in capsys.readouterr().err
    main(["prove", "1 + u", "--kernel", "--json"])
    assert json.loads(capsys.readouterr().out)["kernel"]["ledger_errors"] == []


@pytest.mark.parametrize("emitter", ["SOSEmitter", "RationalSOSEmitter", "DirectPolyaEmitter"])
def test_s1_over_all_reals_is_false_under_kernel(capsys, monkeypatch, emitter):
    v = checked(emitter)
    fake(monkeypatch, ProveOutcome(final=v, attempts=[v], reassembly=(REASM, REASM), olean_sha256=D))
    main(["prove", "1 + u", "--kernel", "--json"])
    assert json.loads(capsys.readouterr().out)["over_all_reals"] is False


# ---------------------------------------------------------------- s-2: the final verdict's own rung facts
def test_s2_equal_verdicts_take_the_final_rungs_own_facts(monkeypatch, tmp_path):
    """Two rungs with EQUAL verdicts (same status, row, stage, detail, emitter): the outcome's rand is the first's
    (the final), not found by equality."""
    from test_k2_pipeline_prove import World, ev, run   # the K2-8 fakes
    w = World(monkeypatch, tmp_path)
    w.build_rc[(0, "tie")] = 1
    w.build_rc[(1, "tie")] = 1
    out = run(w, [ev(), ev()])
    assert out.attempts[0] == out.attempts[1] and out.final is out.attempts[0]
    rands = [b["module"].split("_")[1] for b in w.builds if b["module"].endswith("_Stmt")]
    assert len(set(rands)) == 2 and out.rand == rands[0]
