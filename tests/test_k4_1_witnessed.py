"""K-4 K4-1: one witnessed replay per round (W-2), and rule B-1, on fakes, with no Lean (K4_1_NOTE v0.1 33b84b04;
bb's review dbb43ae4, j-1..j-3; K4_SHEET v0.4 5c1d812e, 2.3a).

- sections.WitnessedS3Section: the alone witnessed S3 callback as a section, for R2's own witness only (exactly
  r2_witness(n), n >= 1), with a content tie: its tied run prints `S3W <nonce>` first and its parser requires it. A
  composite refuses it (K-1's Q-1 d stands).
- batch: in a round of two or more, the goals at row 14 with symbols share ONE witnessed replay (two or more) or keep
  the alone witnessed run (exactly one). A whole-replay fact of that run sends every built goal alone.
- Rule B-1: a round keeps a goal's result only if it is KERNEL_CHECKED with vacuity FULL (or no vacuity stage); any
  other result is discarded, is not an attempt and writes no ledger line, and the goal is re-run alone.
The W-2 text has not met Lean: its first contact is the K-4 block (B3). These fakes show the Python path only."""
from __future__ import annotations

import ast
import importlib
from pathlib import Path

import pytest
import sympy as sp

from telperion.checks import vacuity_sections
from telperion.checks.lean_replay import ReplayResult, as_section, closure_digest
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import pipeline as P
from telperion.kernel.composite import plan_of, render_composite
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel.prove_plan import prove_sections
from telperion.kernel.render_ref import r2_witness
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import Status

from k3_world import S3_LINES, TAG, WITNESS_LINES
from k4_world import BatchWorld, entries, gev

U = sp.Symbol("u", nonnegative=True)
V = sp.Symbol("v", nonnegative=True)
MAIN = "TpK_" + "a" * 16 + ".main"
SPEC2 = ProbeSpec("TpK_" + "a" * 16 + "_Tie", MAIN, r2_witness(2))
NONCE = "0123abcd" * 4
OPEN_LINE = "WITNESS TIMEOUT x"


def _kb():
    return importlib.import_module("telperion.kernel.batch")


def _ws(spec=SPEC2, n=2):
    from telperion.kernel.sections import WitnessedS3Section
    return WitnessedS3Section(spec, n)


def _tws(spec=SPEC2, n=2, nonce=NONCE):
    """K4-1b (bb Q-1): the W-2 section as a round reads it, inside the one proxy, kernel/batch.TiedSection."""
    return _kb().TiedSection(_ws(spec, n), nonce=nonce)


def unit(world, name, events, symbols=(U,), expr=None):
    return ProveUnit(name=name, expression="1 + u", expr=(1 + U) if expr is None else expr, symbols=symbols,
                     namespace=None, rungs=world.source(name, events))


def batch(world, units, **kw):
    return _kb().prove_batch(units, trusted_env="/env", vacuity=vacuity_outcome, **kw)


def alone(world, u):
    return KernelPipeline.prove(u, trusted_env="/env", vacuity=vacuity_outcome)


def three(monkeypatch, tmp_path, knobs=None, names=("ga", "gb", "gc")):
    w = BatchWorld(monkeypatch, tmp_path, knobs or {})
    return w, batch(w, [unit(w, n, [gev(n)]) for n in names])


def alone_witnessed(w):
    return [r for r in w.replays if "TelperionK.runSection" not in r["src"]]


def verdict_of(o):
    return (o.final.status, o.final.row, (o.vacuity or {}).get("outcome"))


@pytest.fixture(autouse=True)
def _no_ledger(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")


# ---------------------------------------------------------------- the section (note 2.1)
def test_w2_section_renders_the_alone_callback():
    """K4-1b: the section is the alone witnessed callback as a section, exactly; its tie is TiedSection's."""
    src = _ws().render("S3W_0")
    assert src == as_section(vacuity_sections.render_callback(MAIN, r2_witness(2)), "S3W_0")
    assert "runTied" not in src and "SLICE" not in src


REFUSE = {"r2_for_n_plus_1": (r2_witness(3), 2), "r2_for_n_minus_1": (r2_witness(1), 2),
          "doubled_space": (r2_witness(2).replace(", ", ",  ", 1), 2),
          "callers_witness": ("⟨1, 1, le_rfl, le_rfl, trivial⟩", 2), "none": (None, 2),
          "n_zero": (r2_witness(2), 0), "n_bool": (r2_witness(1), True)}


@pytest.mark.parametrize("case", list(REFUSE))
def test_w2_section_refuses_a_witness_not_r2(case):
    witness, n = REFUSE[case]
    with pytest.raises(ValueError):
        _ws(ProbeSpec(SPEC2.module, MAIN, witness), n)


def _view(lines):
    r = ReplayResult("OK", "x", list(lines), "", ["propext"], [], "d" * 64, [["m", "olean", "e" * 64]], "e" * 64)
    r.tag = TAG
    return r


def test_w2_section_parses_as_the_alone_run():
    body = [*S3_LINES, *WITNESS_LINES]
    got = _ws().parse(_view(body))
    want = vacuity_sections.columns_from_replay(_view(body), SPEC2)
    assert got == want


def test_w2_section_parse_refuses_another_nonce():
    """The content tie (sheet v0.4 2.3a; K4-1b: TiedSection's, bb Q-1): a W-2 slice that does not open with this
    section's own nonce is refused."""
    body = [*S3_LINES, *WITNESS_LINES]
    for lines in ([f"SLICE {'f' * 32}", *body], body, [*body, f"SLICE {NONCE}"],
                  [f"SLICE {NONCE}", f"SLICE {NONCE}", *body]):
        with pytest.raises(ValueError):
            _tws().parse(_view(lines))
    assert _tws().parse(_view([f"SLICE {NONCE}", *body])) == _ws().parse(_view(body))


def test_composite_refuses_a_witnessed_section():
    secs = [*prove_sections("a" * 16), _ws()]
    with pytest.raises(ValueError):
        plan_of(secs)
    with pytest.raises(ValueError):
        render_composite(secs)


# ---------------------------------------------------------------- the plan and the text (note 2.2)
@pytest.mark.parametrize("case", ["one_section", "plain_s3_section", "same_subject_twice"])
def test_w2_plan_refusals(case):
    from telperion.kernel.sections import S3Section
    other = _ws(ProbeSpec("TpK_" + "b" * 16 + "_Tie", "TpK_" + "b" * 16 + ".main", r2_witness(1)), 1)
    secs = {"one_section": [_tws()], "plain_s3_section": [_tws(), S3Section(ProbeSpec("m", "TpK_b.main"))],
            "same_subject_twice": [_tws(), _tws(nonce="cd" * 16)]}[case]          # K4-1b: tied, as W-2 holds them
    assert other.subject != _ws().subject
    with pytest.raises(ValueError):
        _kb().witness_plan(secs)


def test_w2_render_indexed_namespaces():
    other = _tws(ProbeSpec("TpK_" + "b" * 16 + "_Tie", "TpK_" + "b" * 16 + ".main", r2_witness(1)), 1, nonce="ab" * 16)
    src = _kb().render_witnessed([_tws(), other])
    assert "namespace TelperionK.S3W_0\n" in src and "namespace TelperionK.S3W_1\n" in src
    assert 'TelperionK.runSection "S3" 0 (TelperionK.S3W_0.runTied)' in src
    assert 'TelperionK.runSection "S3" 1 (TelperionK.S3W_1.runTied)' in src
    assert src.count("def runSection") == 1


# ---------------------------------------------------------------- one witnessed replay per round (note 2.3, 3)
def test_one_witnessed_replay_per_round(monkeypatch, tmp_path):
    w, res = three(monkeypatch, tmp_path)
    assert [verdict_of(o) for o, _ in res] == [(Status.KERNEL_CHECKED, "14", "FULL")] * 3
    assert w.composites == [["ga", "gb", "gc"]] and w.w2 == [["ga", "gb", "gc"]] and alone_witnessed(w) == []
    assert all(not i.fell_back and i.witnessed_shared for _, i in res)


def test_w2_each_goal_reads_its_own_slice(monkeypatch, tmp_path):
    """gb's witness line makes its V4 OPEN: only gb is not a pass in the round, so only gb goes alone (B-1)."""
    w, res = three(monkeypatch, tmp_path, {"gb": {"witness_line": OPEN_LINE}})
    (oa, ia), (ob, ib), (oc, ic) = res
    assert verdict_of(oa) == verdict_of(oc) == (Status.KERNEL_CHECKED, "14", "FULL")
    assert not ia.fell_back and not ic.fell_back and ia.witnessed_shared and ic.witnessed_shared
    assert ib.fell_back and "row" in ib.why and ob.vacuity["outcome"] == "OPEN"
    assert w.composites == [["ga", "gb", "gc"], ["gb"]]


def test_w2_binds_each_goal_to_its_own_digest(monkeypatch, tmp_path):
    seen = {}
    real = P._vacuity_outcome

    def spy(vacuity, m, stmt, s3, tele, wcols, problem):
        seen[m.rand] = (wcols.olean_sha256 if wcols is not None else None, problem)
        return real(vacuity, m, stmt, s3, tele, wcols, problem)
    monkeypatch.setattr(P, "_vacuity_outcome", spy)
    w, res = three(monkeypatch, tmp_path)
    for o, i in res:
        assert seen[o.rand] == (closure_digest(entries(o.rand)), None) and i.witnessed_shared


def test_w2_digest_mismatch_sends_that_goal_alone(monkeypatch, tmp_path):
    w, res = three(monkeypatch, tmp_path, {"gb": {"witness_entries": entries("0" * 16)}})
    (oa, ia), (ob, ib), _ = res
    assert not ia.fell_back and ia.witnessed_shared
    assert ib.fell_back and "not bound" in ib.why
    assert "witnessed replay: its olean_sha256" in str(ob.vacuity)          # its own alone run says so too


def test_w2_raised_section_sends_that_goal_alone(monkeypatch, tmp_path):
    w, res = three(monkeypatch, tmp_path, {"gb": {"w2_raised": "maximum recursion depth"}})
    assert [i.fell_back for _, i in res] == [False, True, False]
    assert "section RAISED" in res[1][1].why and res[1][0].vacuity["outcome"] == "FULL"


def test_w2_slice_with_another_goals_nonce_goes_alone(monkeypatch, tmp_path):
    """The pass guard (sheet v0.4 2.3a): gb's slice opens with ga's nonce, so it is not gb's, and gb does not pass in
    the round, though every other line of that slice is good."""
    w, res = three(monkeypatch, tmp_path, {"gb": {"w2_foreign_nonce": True}})
    (_oa, ia), (ob, ib), _ = res
    assert not ia.fell_back and ib.fell_back and "not this goal's" in ib.why
    assert verdict_of(ob) == (Status.KERNEL_CHECKED, "14", "FULL")          # from its own single run


W2_WHOLE = {"failed": {"w2_replay": ("FAILED", "the kernel rejected a declaration")},
            "error": {"w2_replay": ("ERROR", "lean exited 1: boom")},
            "timeout": {"w2_replay": ("ERROR", "replay did not finish: timed out")},
            "protocol": {"w2_protocol": True}}


@pytest.mark.parametrize("case", list(W2_WHOLE))
def test_w2_whole_replay_failure_singles(case, monkeypatch, tmp_path):
    """A whole-replay fact of the round's witnessed run: every built goal alone; each verdict equals its alone one."""
    w = BatchWorld(monkeypatch, tmp_path)
    w.knobs["gb"] = dict(W2_WHOLE[case])
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    assert all(i.fell_back and "the round's witnessed replay" in i.why for _, i in res)
    assert [verdict_of(o) for o, _ in res] == [(Status.KERNEL_CHECKED, "14", "FULL")] * 3
    assert w.composites == [["ga", "gb", "gc"], ["ga"], ["gb"], ["gc"]] and len(alone_witnessed(w)) == 3


def test_w2_timing_is_shared(monkeypatch, tmp_path):
    """bb j-3: each W-2 goal's timings.replay_witness is the round's W-2 time, and its batch object says so."""
    w = BatchWorld(monkeypatch, tmp_path)
    infos = []
    real = _kb()._run_round

    def spy(chunk, env):
        out = real(chunk, env)
        infos.extend(out[g.idx][1] for g, _p in chunk)
        return out
    monkeypatch.setattr(_kb(), "_run_round", spy)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    times = {i["timings"]["replay_witness"] for i in infos}
    assert len(times) == 1 and all(b.witnessed_shared for _, b in res)
    assert {"round", "size", "fell_back", "why", "round_olean_sha256", "witnessed_shared",
            "round_max"} == set(res[0][1].to_json())                                 # K4-2 (bb p-3): round_max


# ---------------------------------------------------------------- rule B-1 (sheet v0.4 2.3a, bb j-1)
B1 = {"tie_mismatch_row10": ({"tie": "TIE MISMATCH main is not a theorem"}, Status.GATE_ERROR, "10"),
      "s3_raised_row13v": ({"s3_raised": "maximum recursion depth"}, Status.GATE_ERROR, "13v")}


@pytest.mark.parametrize("case", list(B1))
def test_b1_non_pass_goes_alone_with_its_row(case, monkeypatch, tmp_path):
    knob, status, row = B1[case]
    w, res = three(monkeypatch, tmp_path, {"gb": knob})
    (_oa, ia), (ob, ib), (_oc, ic) = res
    assert (ob.final.status, ob.final.row) == (status, row)
    assert ib.fell_back and f"row {row}" in ib.why and not ia.fell_back and not ic.fell_back
    assert w.composites == [["ga", "gb", "gc"], ["gb"]]
    w2 = BatchWorld(monkeypatch, tmp_path, {"gb": knob})
    solo = alone(w2, unit(w2, "gb", [gev("gb")]))
    assert (solo.final.status, solo.final.row) == (status, row)


def test_b1_discarded_round_result_is_not_an_attempt(monkeypatch, tmp_path):
    """Nothing is added to a goal's state before the filter: gb's discarded round result is not one of its attempts
    (and a ledger line is written only with an attempt, in _GoalState.add). gb's one attempt is its single run's: its
    rand is not one of the round composite's."""
    added = []
    real = P._GoalState.add

    def spy(self, e, v, info):
        added.append((self.unit.name, v.row, info.get("rand")))
        return real(self, e, v, info)
    monkeypatch.setattr(P._GoalState, "add", spy)
    w, res = three(monkeypatch, tmp_path, {"gb": {"tie": "TIE MISMATCH main is not a theorem"}})
    assert sorted((n, row) for n, row, _r in added) == [("ga", "14"), ("gb", "10"), ("gc", "14")]
    assert [len(o.attempts) for o, _ in res] == [1, 1, 1]
    round_targets = " ".join(w.replays[0]["targets"])
    gb_rand = next(r for n, _row, r in added if n == "gb")
    assert gb_rand and gb_rand not in round_targets


def test_w2_goal_without_symbols_takes_no_section(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    units = [unit(w, "ga", [gev("ga")]), unit(w, "gn", [gev("gn")], symbols=(), expr=sp.Integer(1)),
             unit(w, "gc", [gev("gc")])]
    res = batch(w, units)
    assert w.w2 == [["ga", "gc"]]
    assert res[1][1].fell_back and res[1][0].vacuity["outcome"] != "FULL"      # n = 0 is never FULL: alone (B-1)


def test_w2_goal_not_at_row_14_takes_no_section(monkeypatch, tmp_path):
    w, res = three(monkeypatch, tmp_path, {"gb": {"tie": "TIE MISMATCH main is not a theorem"}})
    assert w.w2 == [["ga", "gc"]]


def test_w2_one_witness_goal_runs_alone(monkeypatch, tmp_path):
    """bb Q-2: with exactly one goal needing a witness, no W-2 of one section: its alone witnessed run."""
    w, res = three(monkeypatch, tmp_path, {"gb": {"tie": "TIE MISMATCH main is not a theorem"}}, names=("ga", "gb"))
    assert w.w2 == [] and len(alone_witnessed(w)) == 1
    assert res[0][0].vacuity["outcome"] == "FULL" and not res[0][1].fell_back and not res[0][1].witnessed_shared


SCEN = {"all_checked": {}, "one_tie_mismatch": {"gb": {"tie": "TIE MISMATCH main is not a theorem"}},
        "one_open": {"gb": {"witness_line": OPEN_LINE}}}


@pytest.mark.parametrize("scen", list(SCEN))
def test_batch_equals_alone_with_w2(scen, monkeypatch, tmp_path):
    w, res = three(monkeypatch, tmp_path, SCEN[scen])
    for (o, _i), n in zip(res, ("ga", "gb", "gc")):
        w2 = BatchWorld(monkeypatch, tmp_path, SCEN[scen])
        solo = alone(w2, unit(w2, n, [gev(n)]))
        assert verdict_of(o) == verdict_of(solo)
        assert (o.vacuity or {}).get("label") == (solo.vacuity or {}).get("label")


# ---------------------------------------------------------------- bb e-5
def test_batch_imports_public_names_only():
    tree = ast.parse(Path(_kb().__file__).read_text(encoding="utf-8"))
    names = [a.name for n in tree.body if isinstance(n, ast.ImportFrom) and n.module in ("composite", "verdict")
             for a in n.names]
    assert names and not [x for x in names if x.startswith("_")]
