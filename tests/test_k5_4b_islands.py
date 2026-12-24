"""K-5 K5-4b: the island's old form refused; `island replay` on check-built; bb v-1 (a FULL label said), v-2 (the
island read's axiom lines), v-3 (the bounds defined once). K5_4b's short note is at the top of its RED console. No
Lean."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from telperion import cli, islands
from telperion.kernel import pipeline as P
from telperion.trust import policy

from k5_check_fixtures import facts, register_readings
from test_islands import (FakeRun, THEOREMS, _check_doc, _cli, _dump, _inputs, _island, _probe_doc, _record,
                          _tools)


# ---------------------------------------------------------------- the old form refused (D-K5-1 (a); m-3)
@pytest.mark.parametrize("flags", [("probe",), ("fp",), ("probe", "check")], ids=["probe", "fingerprint", "mixed"])
def test_the_old_island_form_is_refused_with_exit_10(tmp_path, flags):
    root = _island(tmp_path / "repo", replay=None)
    kw = _inputs(tmp_path)
    (tmp_path / "ext" / "p.json").write_bytes(_dump(_probe_doc(THEOREMS[0])))
    argv = ["island", "record-replay", "demo", "--root", str(root), "--log", str(kw["log"]), "--date", "2026-10-31",
            "--comparator-tag", "v4.35.0"]
    argv += {"probe": ["--probe-json", str(tmp_path / "ext" / "p.json")],
             "fp": ["--fingerprint-json", str(tmp_path / "ext" / "p.json")]}[flags[0]]
    if "check" in flags:
        argv += ["--check-json", str(kw["check_json"])]
    r = _cli(*argv)
    assert r.returncode == 10 and "--check-json" in r.stderr and "Traceback" not in r.stderr
    assert islands.load_island(root, "demo").replay is None and not (root / "islands" / "demo" / "replay").exists()


@pytest.mark.parametrize("kw,needle", [
    (dict(probe_jsons=["x.json"]), "--check-json"), (dict(fingerprint_json="x.json"), "--check-json"),
    (dict(), "--check-json"),
], ids=["probe-jsons", "fingerprint-json", "no-check-json"])
def test_record_replay_has_no_door_for_the_old_form(tmp_path, kw, needle):
    root = _island(tmp_path / "repo", replay=None)
    log = _inputs(tmp_path)["log"]
    with pytest.raises(islands.IslandError, match=needle):
        islands.record_replay(root, "demo", log=log, date="2026-10-31", comparator_tag="v4.35.0", **kw)
    assert islands.load_island(root, "demo").replay is None


# ---------------------------------------------------------------- island replay: the toolchain refusals first
@pytest.mark.parametrize("toolchain,needle", [("leanprover/lean4:v4.34.0-rc2", "below-floor toolchain"),
                                              ("leanprover/lean4:v4.36.0", "pinned toolchain")],
                         ids=["below-floor", "not-pinned"])
def test_island_replay_refuses_the_toolchain_before_anything_runs(tmp_path, toolchain, needle):
    root = tmp_path / "repo"
    _island(root, replay=None, toolchain=toolchain)
    tools = _tools(tmp_path)
    run = FakeRun()
    with pytest.raises(islands.IslandError, match=needle):
        islands.replay_island(root, "demo", run=run, tools=tools, date="2026-10-31", leanlock=None)
    assert run.calls == [] and islands.load_island(root, "demo").replay is None


# ---------------------------------------------------------------- v-1: a FULL label is said, as checks-record says it
def test_v1_a_full_label_passes_with_the_not_expected_line(tmp_path, capsys):
    label = "verified, non-vacuous | UNDECLARED | V2=NOT_APPLICABLE(no certificate) | V3=PROBE_ONLY examined 1/1"
    vac = {**facts(witnessed=False), "label_v3": label, "label_kind": "FULL", "open_columns": []}
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-1)
    root, res = _record(tmp_path, check=_check_doc(per={THEOREMS[0]: dict(vac=vac)}))
    assert res.verdict == "pass", res.problems
    line = "label FULL under author None: not expected"
    assert line in (root / "islands" / "demo" / "REPLAY.md").read_text() and line in capsys.readouterr().err


# ---------------------------------------------------------------- v-2: the mission read's two axiom lines
@pytest.mark.parametrize("change,needle", [
    (dict(top=dict(axioms=["propext", "TpBad.bad"])), "non-standard"),
    (dict(top=dict(axioms=None)), "axioms"),
    (dict(per={THEOREMS[0]: dict(audit_axioms=["propext", "Classical.choice"])}), "closure audit's axioms"),
], ids=["unclean", "null", "audit-not-among"])
def test_v2_a_check_json_disagreeing_with_the_permitted_axioms_is_inconsistent(tmp_path, change, needle):
    root, res = _record(tmp_path, check=_check_doc(**change))
    assert res.verdict == "fail" and any(needle in p for p in res.problems), res.problems
    assert islands.load_island(root, "demo").replay is None


# ---------------------------------------------------------------- v-3: one definition of each bound
def test_v3_the_bounds_are_defined_once():
    assert (policy.CHECK_COMPOSITE_MAX, policy.CHECK_RUN_MAX) == (4, 32)          # G7-5c (G7-5b 8; K-5 12, 48)
    assert (cli.CHECK_MAX_THEOREMS, cli.CHECK_MAX_RUN) == (P.COMPOSITE_MAX, P.RUN_MAX) == \
        (policy.CHECK_COMPOSITE_MAX, policy.CHECK_RUN_MAX)
    src = Path(cli.__file__).read_text() + Path(P.__file__).read_text()
    assert "CHECK_MAX_THEOREMS = 4" not in src and "COMPOSITE_MAX = 4" not in src and "RUN_MAX = 32" not in src


def test_record_replay_refuses_a_mixed_form_with_a_valid_check_json(tmp_path):
    """Added at PLANT (the library's old-form refusal had no test that only it could fail: without it, the CLI exits
    10 first and the library's own --check-json demand catches the other cases). Probe JSONs beside a valid check
    JSON: refused, nothing written (m-3: no door)."""
    root = _island(tmp_path / "repo", replay=None)
    kw = _inputs(tmp_path)
    (tmp_path / "ext" / "p.json").write_bytes(_dump(_probe_doc(THEOREMS[0])))
    with pytest.raises(islands.IslandError, match="no longer records"):
        islands.record_replay(root, "demo", date="2026-10-31", comparator_tag="v4.35.0",
                              probe_jsons=[tmp_path / "ext" / "p.json"], **kw)
    assert islands.load_island(root, "demo").replay is None and not (root / "islands" / "demo" / "replay").exists()
