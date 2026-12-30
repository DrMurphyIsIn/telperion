"""K-3 K3-6: the CLI and JSON of the vacuity stage (K3_6_SHEET_NOTE v0.1 96c217f7; bb REVIEW_K3_6_NOTE_v0.1
e6ac8d30, Q-1, u-1..u-5; the user's Q-2 and Q-3 of 2026-12-05), with no Lean.

- `--strict-vacuity` (with --kernel): row 14o gives VACUITY_OPEN, 8. Without --kernel: exit 10 (the --kernel table's
  INPUT_REFUSED on a non-kernel call), stdout empty, nothing run (u-1); plain `prove` is byte-identical.
- stdout is non-empty only on exit 0 (Q-3, D-1): nothing on 12 or 8; the Lean is in --json's lean_block.
- JSON schema telperion.prove/4 (prove/3 at Q-2); kernel.vacuity{label_version, outcome, label, columns (every column
  label v3 read, Q-1), examined, witness, counterexample}, null when the stage did not run (u-5); `proved` false on
  VACUOUS and VACUITY_OPEN; kernel_stage "open" on 14o without strict (u-2).
- stderr: the status line (the first `telperion: ` line) names the vacuity outcome (t-3); the time line follows the
  status lines. K3-8 e-1: with real rungs, emitter progress lines can come before it (the K-3 block: line 4); these
  tests' rungs are faked, so here it is line 0.
- Through the real door with VacuityWorld (tests/k3_world.py) and the real vacuity function."""
from __future__ import annotations

import contextlib
import io
import json
import re
from pathlib import Path

import pytest

from k3_world import VacuityWorld
from test_k2_pipeline_prove import ev
from telperion.cli import main
# Row 81: telperion.tactic binds prove.prove_goal at its import (tactic.py `from .prove import prove_goal`). It is
# imported here, before any test patches prove.prove_goal, so it never binds a patched one (the file passes alone).
import telperion.tactic  # noqa: F401,E402
from telperion.checks import lean_replay
from telperion.kernel import pipeline as P
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import SENTENCE, Status, status_line

UNS = "UNSEARCHED(no Testable instance)"
GOLDEN = json.loads((Path(__file__).parent / "fixtures" / "k0a_prove_golden.json").read_text(encoding="utf-8"))


def _run(argv):
    o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e):
        rc = main(argv)
    return rc, o.getvalue(), e.getvalue()


def _door(monkeypatch, tmp_path, argv, **world):
    w = VacuityWorld(monkeypatch, tmp_path, **world)
    monkeypatch.setattr("telperion.prove.kernel_rungs", lambda *a, **k: w.source([ev()]))
    rc, out, err = _run(["prove", "1 + u", "--kernel", "--name", "goal", *argv])
    return w, rc, out, err


#: G7-8a (G7_CLOSE_NOTE v0.1 section 2.1): the line lean_replay.default_wrapper prints once per process when the
#: wrapper setting is unset. The first door test of a process is its first caller, so a status line read by its
#: position (line 0) failed when this file ran alone.
_NOTICE = f"telperion: no Lean lock wrapper is set ({lean_replay.WRAPPER_VAR}); Lean runs unwrapped"


def _status(err: str) -> str:
    """stderr's status line: its first line that is not the unset-wrapper notice."""
    return next(x for x in err.splitlines() if x != _NOTICE)


OPEN = dict(witness_line="WITNESS TIMEOUT x")
VAC = dict(tele_false="PROVED CLEAN")


# ---------------------------------------------------------------- u-1: the flag and its refusal
def test_the_door_passes_strict_and_the_function(monkeypatch):
    seen = {}

    def prove_(unit, **kw):
        seen.update(kw)
        raise SystemExit(0)
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(prove_))
    with pytest.raises(SystemExit):
        main(["prove", "1 + u", "--kernel", "--strict-vacuity"])
    assert seen["strict_vacuity"] is True and seen["vacuity"] is vacuity_outcome


def test_without_the_flag_strict_is_false(monkeypatch):
    seen = {}
    def prove_(unit, **kw):
        seen.update(kw)
        raise SystemExit(0)
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(prove_))
    with pytest.raises(SystemExit):
        main(["prove", "1 + u", "--kernel"])
    assert seen["strict_vacuity"] is False


@pytest.mark.parametrize("extra", [[], ["--json"]])
def test_strict_without_kernel_exits_10(extra):
    rc, out, err = _run(["prove", "1 + u", "--strict-vacuity", *extra])
    assert rc == 10
    assert err.splitlines()[0] == status_line(Status.INPUT_REFUSED, why="--strict-vacuity needs --kernel")


@pytest.mark.parametrize("extra", [[], ["--json"]])
def test_strict_without_kernel_writes_no_stdout(extra):
    assert _run(["prove", "1 + u", "--strict-vacuity", *extra])[1] == ""


def test_strict_without_kernel_runs_nothing(monkeypatch):
    import telperion.prove as PR

    def boom(*a, **k):
        raise AssertionError("certify ran")
    monkeypatch.setattr(PR, "prove_goal", boom)
    monkeypatch.setattr("telperion.tactic.discharge", boom)
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(boom))
    assert _run(["prove", "1 + u", "--strict-vacuity"])[0] == 10


# K3-6b (bb v-1): plain `prove` unchanged, by checks that hold across environments (CI's sympy and Python jobs, a
# version bump): stdout against the K-0a golden (made at ce2402e9; the same fixture test_k0a_honesty's T-1 pins for all
# seven goals on every CI job), and --json against the same run's own discharge() (both sides computed here).
def test_plain_prove_stdout_is_the_k0a_golden():
    g = GOLDEN["goals"][0]
    rc, out, err = _run(["prove", g["expression"], "--symbols", g["symbols"]])
    assert rc == 0 and out == g["cli_stdout"]


def test_plain_prove_json_is_discharges_own():
    import sympy as sp

    from telperion.parsing import safe_parse_expr
    from telperion.tactic import discharge
    u = sp.Symbol("u", nonnegative=True)
    want = json.dumps(discharge(safe_parse_expr("1 + u", (u,)), (u,), aux_name="Goal"))    # --name's default
    rc, out, err = _run(["prove", "1 + u", "--json"])
    assert rc == 0 and out == want + "\n"


# ---------------------------------------------------------------- through the real door: FULL, OPEN, strict, VACUOUS
def test_full_through_the_door(monkeypatch, tmp_path):
    w, rc, out, err = _door(monkeypatch, tmp_path, [])
    assert rc == 0 and out and "theorem" in out
    assert _status(err).endswith(" - vacuity: no vacuity found (see --json kernel.vacuity for what was examined)")
    assert _status(err).startswith("telperion: KERNEL_CHECKED via ")


def test_open_names_the_columns_on_line_0(monkeypatch, tmp_path):
    """t-3: exit 0 on an open vacuity column, and the status line says so (line 0 here: the rungs are faked; K3-8
    e-1)."""
    w, rc, out, err = _door(monkeypatch, tmp_path, [], **OPEN)
    assert rc == 0 and out
    assert _status(err).endswith(" - vacuity OPEN: V4=PROBE_ONLY; --strict-vacuity makes this exit 8")


def test_open_with_strict_exits_8_with_no_stdout(monkeypatch, tmp_path):
    w, rc, out, err = _door(monkeypatch, tmp_path, ["--strict-vacuity"], **OPEN)
    assert (rc, out) == (8, "")
    assert _status(err).startswith("telperion: VACUITY_OPEN via ") and "V4=PROBE_ONLY" in _status(err)


def test_vacuous_exits_12_with_no_stdout(monkeypatch, tmp_path):
    """Q-3, t-4: nothing on stdout on 12; the status line is first on stderr."""
    w, rc, out, err = _door(monkeypatch, tmp_path, [], **VAC)
    assert (rc, out) == (12, "")
    assert _status(err).startswith("telperion: VACUOUS via ") and "hypotheses contradictory" in err


def _json(monkeypatch, tmp_path, argv=(), **world):
    w, rc, out, err = _door(monkeypatch, tmp_path, ["--json", *argv], **world)
    return rc, json.loads(out)


def test_json_schema_is_3(monkeypatch, tmp_path):
    rc, resp = _json(monkeypatch, tmp_path)
    assert resp["schema"] == "telperion.prove/4"   # R2-1a a-1: prove/4


def test_json_full(monkeypatch, tmp_path):
    rc, resp = _json(monkeypatch, tmp_path)
    assert rc == 0 and resp["proved"] is True and resp["kernel_checked"] is True and resp["verdict"] == "KERNEL_CHECKED"
    assert resp["kernel_stage"] == "checked" and resp["lean_block"]
    v = resp["kernel"]["vacuity"]
    assert v["label_version"] == "v3" and v["outcome"] == "FULL" and v["witness"] == "⟨0, le_rfl, trivial⟩"
    assert v["label"].startswith("verified, non-vacuous") and v["examined"] == "UNEXAMINED(0 of 1)"


def test_json_open_says_open_at_the_top(monkeypatch, tmp_path):
    """u-2: 14o without strict: proved true (D-4 a) and kernel_stage "open"."""
    rc, resp = _json(monkeypatch, tmp_path, **OPEN)
    assert rc == 0 and resp["proved"] is True and resp["kernel_stage"] == "open"
    assert resp["kernel"]["vacuity"]["outcome"] == "OPEN"


def test_json_strict_open(monkeypatch, tmp_path):
    rc, resp = _json(monkeypatch, tmp_path, ["--strict-vacuity"], **OPEN)
    assert rc == 8 and resp["proved"] is False and resp["kernel_checked"] is True
    assert resp["verdict"] == "VACUITY_OPEN" and resp["kernel"]["failure"]["cls"] == "VACUITY_OPEN"
    assert resp["lean_block"]


def test_json_vacuous_cannot_read_as_a_proof(monkeypatch, tmp_path):
    """t-4: proved false, the verdict and failure name VACUOUS, and the Lean is only in lean_block."""
    rc, resp = _json(monkeypatch, tmp_path, **VAC)
    assert rc == 12 and resp["proved"] is False and resp["kernel_checked"] is True
    assert resp["verdict"] == "VACUOUS" and resp["kernel"]["failure"]["cls"] == "VACUOUS"
    assert resp["kernel"]["vacuity"]["outcome"] == "VACUOUS" and resp["lean_block"]
    assert resp["label"].startswith("VACUOUS; VACUOUS | hypotheses contradictory")


COLUMNS = ("F", "V1", "V2", "V3", "V4", "V5", "V6", "V7", "V8", "V9", "V3FULL", "V3FULL[probe]", "V6FULL", "V5FULL")


def test_json_columns_are_every_column_label_v3_read(monkeypatch, tmp_path):
    """Q-1: every column, from the one Row (the values below are the Row's for this composite)."""
    rc, resp = _json(monkeypatch, tmp_path)
    cols = resp["kernel"]["vacuity"]["columns"]
    assert tuple(cols) == COLUMNS
    assert cols["F"] == UNS and cols["V3"] == "PROBE_ONLY" and cols["V4"] == "WITNESSED"
    assert cols["V9"] == "UNCONDITIONAL"
    assert cols["V2"].startswith("NOT_APPLICABLE(statement rendered by R2") and cols["V7"] == "-"
    assert cols["V3FULL"] == "PROBE_ONLY" and cols["V5FULL"] == "PASS[elab]" and cols["V6FULL"] == "-"


def test_the_columns_equal_the_rows():
    """Q-1, at the source: kernel_vacuity's columns are the Row's fields, string for string."""
    from dataclasses import replace

    import sympy as sp

    from telperion import vacuity_probes as vp
    from telperion.checks import vacuity_sections
    from telperion.kernel import telescope as T
    from telperion.kernel.render_ref import render_stmt
    from telperion.kernel_vacuity import R2, row_text
    U = sp.Symbol("u", nonnegative=True)
    stmt = render_stmt(1 + U, (U,))
    ls = ["PREMISES 1", "FALSE FAILED x", "NEGATION NO_TESTABLE", "ELAB PASS", "TRIV NONE", "HEAD OK LE.le", "V8 PASS",
          "V5 DONE empty= unknown= skipped="]
    s3 = vacuity_sections.columns(ls, False)
    wit = vacuity_sections.columns(ls[:3] + ["WITNESS PROVED axioms=[propext]", "REDUCED PROVED axioms=[propext]",
                                             "ALLOW OK"] + ls[3:], True)
    tele = T.TeleResult("COUNTS", 1, 0, 1, 2, "FAILED", "NONE", "DONE self= hyp= unknown= skipped=")
    o = vacuity_outcome(theorem="m", stmt=stmt, s3=s3, tele=tele, witness=wit)
    row = replace(vp.battery_row("main", s3, row_text(stmt.prop), V2=R2.v2, V9=R2.v9), V4="WITNESSED")
    full = T.full_columns(tele, s3)
    want = {**{c: getattr(row, c) for c in COLUMNS[:10]}, "V3FULL": full.V3FULL, "V3FULL[probe]": full.V3FULL_probe,
            "V6FULL": full.V6FULL, "V5FULL": full.V5FULL}
    assert o.facts["columns"] == want


def test_vacuity_is_null_when_the_stage_did_not_run(monkeypatch, tmp_path):
    """u-5 on 3w (the witnessed replay's INFRA): kernel.vacuity is null; the top-level stage says why."""
    w = VacuityWorld(monkeypatch, tmp_path)
    monkeypatch.setattr("telperion.prove.kernel_rungs", lambda *a, **k: w.source([ev()]))
    seq = iter(["composite", "infra"])
    real = w.replay

    def replay(targets, callback_src, **kw):
        if next(seq) == "infra":
            from telperion.checks.lean_replay import ReplayResult
            w.replays.append({"src": callback_src})
            return ReplayResult("ERROR", "replay did not finish within 1800 s", [], "", None)
        return real(targets, callback_src, **kw)
    monkeypatch.setattr(P, "run_replay", replay)
    rc, out, err = _run(["prove", "1 + u", "--kernel", "--name", "goal", "--json"])
    resp = json.loads(out)
    assert rc == 9 and resp["kernel"]["vacuity"] is None and resp["kernel_stage"] == "replay_witness"


def test_vacuity_is_null_on_13v(monkeypatch, tmp_path):
    """K3-6b (bb v-2): u-5 on 13v (an S3 section raised in the composite)."""
    w, rc, out, err = _door(monkeypatch, tmp_path, ["--json"], s3_raised="boom")
    resp = json.loads(out)
    assert rc == 11 and resp["kernel"]["vacuity"] is None and resp["kernel_stage"] == "vacuity"
    assert resp["kernel"]["attempts"][0]["row"] == "13v"


def test_vacuity_is_null_on_the_k2_api_path(monkeypatch, tmp_path):
    """K3-6b (bb v-2): KernelPipeline.prove without the vacuity function (K-2's API path) carries no vacuity."""
    from test_k2_pipeline_prove import World, run as run_k2
    out = run_k2(World(monkeypatch, tmp_path), [ev()])
    assert out.final.row == "14" and out.vacuity is None


# ---------------------------------------------------------------- the help and the time line
@pytest.mark.parametrize("phrase", [
    "no sampler over the reals",                                    # F silent over R
    "code a module declares",                                       # the S-1 limit (K2-RR B-2)
    "true of every prove goal by the template's construction",      # the witness caveat (F-8)
    "--strict-vacuity",                                             # the exits
    "exits 5-12 (8 only with --strict-vacuity)",                    # K3-6b (bb v-3)
])
def test_the_help_text(capsys, phrase):
    with pytest.raises(SystemExit):
        main(["prove", "--help"])
    text = re.sub(r"\s+", " ", capsys.readouterr().out)
    assert phrase in text


#: Row 79 (bb R-325, R-326, R-327): the missions limit, said in the help of the door that judges the records, with
#: the field a user can read in the record (no internal label). It left prove's help, a door that never touches
#: missions.
OLD_RECORD_RULE = ("A [checks] record with an empty `source` field (written by an older version of the tool) is still "
                   "judged by the old probe's verdict, which does not examine hypotheses written as arrows; a record "
                   "written by `check-built` is judged on its full-telescope label.")


def _help_of(capsys, *argv) -> str:
    with pytest.raises(SystemExit):
        main([*argv, "--help"])
    return re.sub(r"\s+", " ", capsys.readouterr().out)


def test_the_old_record_rule_is_in_the_checks_record_help(capsys):
    assert OLD_RECORD_RULE in _help_of(capsys, "mission", "checks-record")
    assert "old premise split" not in _help_of(capsys, "prove")


def test_no_help_text_says_until_k5(monkeypatch):
    """Row 79 (bb R-327 Q-3, scoped by R-431): no help text of any command says "until K-5", a plan label that tells
    a user a fix is coming. Every help text is read: the root parser and every subparser, walked from the parser
    main() builds (caught at its parse, so no command runs)."""
    import argparse

    class _Built(Exception):
        pass

    def _catch(self, *a, **k):
        raise _Built(self)

    monkeypatch.setattr(argparse.ArgumentParser, "parse_args", _catch)
    monkeypatch.setattr(argparse.ArgumentParser, "parse_known_args", _catch)
    monkeypatch.setenv("COLUMNS", "100000")
    with pytest.raises(_Built) as ei:
        main(["--help"])

    def walk(p, name):
        yield name, p
        for act in p._actions:
            if isinstance(act, argparse._SubParsersAction):
                for n, sp in act.choices.items():
                    yield from walk(sp, f"{name} {n}")

    texts = [(name, re.sub(r"\s+", " ", p.format_help())) for name, p in walk(ei.value.args[0], "telperion")]
    assert len(texts) > 80, f"only {len(texts)} help texts read"
    bad = [name for name, t in texts if "until K-5" in t]
    assert bad == [], "help texts that say 'until K-5': " + "; ".join(bad)


def test_the_time_line(monkeypatch, tmp_path):
    w, rc, out, err = _door(monkeypatch, tmp_path, [])
    lines = err.splitlines()
    t = [ln for ln in lines if ln.startswith("telperion: time: ")]
    assert len(t) == 1 and "build_stmt " in t[0] and "replay " in t[0] and "replay_witness " in t[0]
    assert not re.search(r"kernel[- ]checked", t[0], re.IGNORECASE)
    assert lines.index(t[0]) > 0


def test_the_new_sentences_point_to_json_not_stdout():
    """Q-3: the two sentences say where the Lean is (--json), not that it is shown."""
    for s in (Status.VACUOUS, Status.VACUITY_OPEN):
        assert "lean_block" in SENTENCE[s] and "the Lean shown" not in SENTENCE[s]
