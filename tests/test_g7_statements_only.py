"""G7-S: check-built's statements-only mode, for the island route alone (G7_STMT_NOTE v0.1 10c52982, FIT to RED by bb
daafb52a: Q-3 an island-only entry point, `telperion island check-statements`, and no flag on check-built; Q-1 the
audit runs and is recorded, judged NOT_JUDGED; Q-2 a /1 doc reads as full with the audit verdict unknown; v-1, v-2,
v-4). No Lean: the replay is tests/test_k1_pipeline's Fake under test_k5_1_check_built's Vac."""
from __future__ import annotations

import contextlib
import copy
import io
import json
import re

import pytest

from telperion import cli, islands
from telperion.checks import lean_replay
from telperion.checks.lean_replay import ReplayResult
from telperion.kernel import check_json as CJ
from telperion.kernel.pipeline import KernelPipeline

import test_k1_pipeline as T
import test_k5_1_check_built as K1
from test_k5_1_check_built import lock  # noqa: F401  (the kernel-lock stand-in fixture)
from k5_check_fixtures import check_doc, island_doc, register_readings
from k5_check_fixtures import check_record as rec
from test_islands import CHALLENGE_SHA, THEOREMS, _island
from test_k5_4a_islands import ISL_MODULE, _evaluate
from test_missions_checks import _cli_campaign


def stmt_run(monkeypatch, fake, *extra, theorems=("TpK.t",), module="TpK"):
    monkeypatch.setattr(lean_replay, "run_replay", K1.Vac(fake, theorems))
    argv = ["island", "check-statements", "--project", "/p", "--trusted-env", "/env", "--import", module,
            "--file", str(K1.SOURCE)]
    for t in theorems:
        argv += ["--theorem", t]
    argv += list(extra)
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = cli.main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, (json.loads(out.getvalue()) if out.getvalue().strip() else None), err.getvalue()


# ---------------------------------------------------------------- the entry point and the verdict table
def test_check_built_has_no_statements_flag():
    opts = set(re.findall(r"--[a-z-]+", K1.cli_help("check-built")))
    assert not [o for o in opts if "statement" in o], opts


@pytest.mark.parametrize("fake_kw", [{"audit_kw": {"verdict": "FAIL"}}, {"audit_kw": {"axioms": ("sorryAx",)}}],
                         ids=["audit-fail", "sorry-axiom"])
def test_the_audit_and_axioms_are_not_judged(monkeypatch, lock, fake_kw):
    ax = fake_kw["audit_kw"].get("axioms")
    rc, doc, err = stmt_run(monkeypatch, T.Fake(T._good(**fake_kw), **({"axioms": ax} if ax else {})))
    e = doc["theorems"]["TpK.t"]
    assert doc["mode"] == "statements_only" and e["audit_verdict"] == "NOT_JUDGED"
    assert e["verdict"] == "PROBE_ONLY" and e["passing"] is False and rc == 0, (e, err)


def test_the_same_module_under_check_built_is_still_audit_fail(monkeypatch, lock):
    rc, doc, _ = K1._doc(monkeypatch, T.Fake(T._good(audit_kw={"verdict": "FAIL"})))
    e = doc["theorems"]["TpK.t"]
    assert doc["mode"] == "full" and e["audit_verdict"] == "FAIL" and e["verdict"] == "AUDIT_FAIL" and rc == 13


def test_a_full_mode_pass_records_audit_pass(monkeypatch, lock):
    _rc, doc, _ = K1._doc(monkeypatch, T.Fake(T._good()))
    assert doc["mode"] == "full" and doc["theorems"]["TpK.t"]["audit_verdict"] == "PASS"


def test_the_entry_point_takes_no_witness():
    opts = set(re.findall(r"--[a-z-]+", _help("island", "check-statements")))
    assert "--project" in opts and "--theorem" in opts and "--witness" not in opts and "--json" not in opts


def test_the_pipeline_refuses_a_witness_in_the_mode():
    with pytest.raises(ValueError, match="witness"):
        KernelPipeline.check_built("TpK", ["TpK.t"], witnesses={"TpK.t": "x"}, statements_only=True)


def test_exit_9_when_the_env_cannot_be_set_up(monkeypatch, lock):
    def infra(target, callback, **kw):
        return ReplayResult("ERROR", "cannot set up the replay: no trusted env", [], "", None, [], None, [], None)
    rc, doc, _ = stmt_run(monkeypatch, infra)
    assert rc == 9 and doc["theorems"]["TpK.t"]["verdict"] == "ERROR(INFRA)"


def test_exit_11_on_a_protocol_error_and_13_never(monkeypatch, lock):
    def make(a, f):
        return T._out(T._sec("AUDIT", 0, T._audit(a)) + [("SEC FP 1 BEGIN", True)])
    rc, doc, _ = stmt_run(monkeypatch, T.Fake(make))
    assert rc == 11 and doc["theorems"]["TpK.t"]["verdict"] == "ERROR"


def test_exit_10_on_a_refused_input(monkeypatch, lock):
    rc, doc, err = stmt_run(monkeypatch, T.Fake(T._good()), theorems=("TpK.t", "TpK.t"))
    assert rc == 10 and doc is None


def _help(*cmd):
    out = io.StringIO()
    with contextlib.redirect_stdout(out), pytest.raises(SystemExit):
        cli.main([*cmd, "--help"])
    return out.getvalue()


def test_the_help_says_what_the_mode_cannot_tell():
    h = " ".join(_help("island", "check-statements").split())
    assert islands.STATEMENTS_LIMIT in h
    assert "sorryAx" in islands.STATEMENTS_LIMIT and "definition" in islands.STATEMENTS_LIMIT
    assert "Comparator" in islands.STATEMENTS_LIMIT and "reader" in islands.STATEMENTS_LIMIT


# ---------------------------------------------------------------- the JSON and the reader
def _stmt_doc(mroot):
    d = check_doc(mroot, verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY", audit_verdict="NOT_JUDGED")
    d["mode"] = "statements_only"
    return d


@pytest.mark.parametrize("mode,audit,ok", [("full", "PASS", True), ("full", "FAIL", True),
                                           ("full", "NOT_JUDGED", False), ("statements_only", "NOT_JUDGED", True),
                                           ("statements_only", "PASS", False), ("statements_only", "FAIL", False),
                                           ("other", "PASS", False)])
def test_the_reader_holds_mode_and_audit_verdict_together(tmp_path, mode, audit, ok):
    d = check_doc(_cli_campaign(tmp_path), audit_verdict=audit, passing=False, verdict="PROBE_ONLY",
                  probe_verdict="PROBE_ONLY")
    d["mode"] = mode
    if ok:
        CJ.read_check_json(d)
    else:
        with pytest.raises(CJ.CheckJsonRefused):
            CJ.read_check_json(d)


def test_statements_only_with_passing_true_is_refused(tmp_path):
    d = _stmt_doc(_cli_campaign(tmp_path))
    d["theorems"]["lemma_ck"]["passing"] = True
    with pytest.raises(CJ.CheckJsonRefused, match="passing"):
        CJ.read_check_json(d)


def test_a_1_doc_reads_as_full_with_the_audit_verdict_unknown(tmp_path):
    d = check_doc(_cli_campaign(tmp_path))
    one = copy.deepcopy(d)
    one["schema"] = "telperion.check/1"
    del one["mode"]
    for e in one["theorems"].values():
        for k in ("inner", "S3_HEAD", "audit_verdict"):
            del e[k]
    got = CJ.read_check_json(one)
    assert got["mode"] == "full" and got["theorems"]["lemma_ck"]["audit_verdict"] is None


# ---------------------------------------------------------------- the guards, both ways (v-4)
def test_checks_record_refuses_a_statements_only_object(tmp_path, capsys):
    """v-4: a statements-only object of an ordinary PROVED module is refused by its field."""
    mroot = _cli_campaign(tmp_path)
    capsys.readouterr()
    rc = rec(mroot, tmp_path, _stmt_doc(mroot), "--note", "signoff: bb")
    err = " ".join(capsys.readouterr().err.split())
    assert rc == 2 and "statements-only" in err and "not a check of a proof" in err, err


def test_the_island_route_refuses_a_full_mode_object(tmp_path):
    """v-4: a full-mode check (the missions' object) is refused by the island route."""
    d = island_doc(THEOREMS, module=ISL_MODULE, source_sha256=CHALLENGE_SHA)
    d["mode"] = "full"
    for e in d["theorems"].values():
        e["audit_verdict"] = "PASS"
    probs = _evaluate(tmp_path, d).problems
    assert any("statements-only" in p for p in probs), probs


def test_the_island_route_accepts_sorry_axioms_and_refuses_others(tmp_path):
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-2)
    d = island_doc(THEOREMS, module=ISL_MODULE, source_sha256=CHALLENGE_SHA)
    d["axioms"] = ["propext", "sorryAx"]
    assert _evaluate(tmp_path, d).problems == ()
    bad = copy.deepcopy(d)
    bad["axioms"] = ["propext", "Challenge.myAxiom"]
    assert any("axioms" in p for p in _evaluate(tmp_path, bad).problems)


def test_the_island_replay_step_runs_the_entry_point():
    import inspect
    src = inspect.getsource(islands.replay_island)
    assert '"island", "check-statements"' in src and '"check-built"' not in src
