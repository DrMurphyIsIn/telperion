"""K-5 K5-5: probe-negation's two new JSON fields, `examined` and `label_v3`, from a SECOND kernel replay bound to the
probe's (K5_5_NOTE v0.1 9f896225; bb 39066c62: Q-a (B), Q-c, f-1 one stderr line in both modes, f-2 the exit stays the
old verdict's and the help says so, f-3 the cost in the help). Information only: the verdict, detail, exit and every
existing key are the old probe's. No Lean."""
from __future__ import annotations

import contextlib
import io
import json

import pytest

from telperion import cli
from telperion.checks import lean_replay
from telperion.checks import negation_probe as np_
from telperion.checks.lean_replay import ReplayResult
from telperion.checks.negation_probe import ProbeResult
from telperion.kernel.pipeline import KernelPipeline
from telperion.trust import policy

import test_k1_pipeline as T
import test_k5_1_check_built as K1
from test_k5_1_check_built import lock  # noqa: F401  (the kernel-lock stand-in, for check-built's control)

THM = "TpK.t"
KEYS = ("examined", "label_v3", "inner")          # G7-3: inner joins the second replay's fields


def _inner(calls):
    """The composite's stand-in under K1.Vac: an OK replay at the probe's digests, no sections of its own (Vac adds
    the S3 and TELE sections and answers a witnessed S3 callback)."""
    def run(target, callback, **kw):
        calls.append(kw)
        out = f"{T.TAG}-REPLAY OK modules=[TpK] constants=3 declared=[] axioms=[propext]\n{T.TAG}-DONE\n"
        r = ReplayResult("OK", "modules=[TpK] constants=3 declared=[] axioms=[propext]", [], out, ["propext"], [],
                         T.OLEAN, list(T.CLOSURE), T.ENV)
        r.tag = T.TAG
        return r
    return run


def _probe(verdict="PROBE_ONLY"):
    return ProbeResult(verdict, "no counterexample found", T.OLEAN, list(T.CLOSURE), ["propext"])


def run(monkeypatch, *extra, probe=None, replay=None, json_out=True):
    calls = []
    monkeypatch.setattr(np_, "run_probe", lambda spec, project, **kw: probe or _probe())
    monkeypatch.setattr(lean_replay, "run_replay", replay or K1.Vac(_inner(calls), [THM]))
    argv = ["probe-negation", "--project", "/p", "--trusted-env", "/env", "--module", "TpK", "--theorem", THM,
            "--file", str(K1.SOURCE), *(["--json"] if json_out else []), *extra]
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = cli.main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue(), calls


def _lines(err):
    return [ln for ln in err.splitlines() if ln.startswith(f"probe-negation {THM}:")]


# ---------------------------------------------------------------- the fields, from the second bound replay
def test_the_json_carries_examined_and_label_v3_as_check_built_writes_them(monkeypatch, lock):
    rc, out, err, calls = run(monkeypatch)
    doc = json.loads(out)
    _rc, cdoc, _e = K1._doc(monkeypatch, T.Fake(T._good()))
    t = cdoc["theorems"][THM]
    assert (doc["examined"], doc["label_v3"]) == (t["examined"], t["label_v3"])
    assert len(calls) == 1 and calls[0].get("pinned_toolchain") == policy.PINNED_TOOLCHAIN


def test_the_old_output_and_exit_are_unchanged(monkeypatch):
    rc, out, err, _ = run(monkeypatch)
    doc = json.loads(out)

    def stub(*a, **k):
        return "not-run", None, "stubbed"
    monkeypatch.setattr(KernelPipeline, "full_reading", staticmethod(stub))
    rc0, out0, _err0, _ = run(monkeypatch)
    doc0 = json.loads(out0)
    assert rc == rc0 == 0
    assert {k: v for k, v in doc.items() if k not in KEYS} == {k: v for k, v in doc0.items() if k not in KEYS}
    rcp, outp, _e, _ = run(monkeypatch, json_out=False)
    monkeypatch.setattr(KernelPipeline, "full_reading", staticmethod(stub))
    assert rcp == 0 and outp.count("\n") == 1 and outp.startswith(f"probe-negation {THM}: PROBE_ONLY")


@pytest.mark.parametrize("json_out", [True, False], ids=["json", "plain"])
def test_f1_one_stderr_line_in_both_modes_never_stdout(monkeypatch, json_out):
    rc, out, err, _ = run(monkeypatch, json_out=json_out)
    lines = _lines(err)
    assert len(lines) == 1 and "examined" in lines[0] and "telperion check-built" in lines[0]
    assert "examined" not in out or json_out                   # the plain stdout line is the old one


def test_f1_the_line_says_so_when_the_label_fails_beside_a_passing_old_verdict(monkeypatch):
    facts = {"examined": "UNEXAMINED(0 of 2)", "examined_full": "2/2", "label_kind": "VACUOUS",
             "label_v3": "VACUOUS | V5=VACUOUS[elab] | UNDECLARED"}
    monkeypatch.setattr(KernelPipeline, "full_reading", staticmethod(lambda *a, **k: ("ok", facts, "")))
    rc, out, err, _ = run(monkeypatch)
    line = _lines(err)[0]
    assert rc == 0 and json.loads(out)["label_v3"].startswith("VACUOUS")
    assert "UNEXAMINED(0 of 2)" in line and "2/2" in line and "VACUOUS" in line
    assert "the old verdict PROBE_ONLY passes, but the full telescope's label is VACUOUS" in line


def test_an_unbound_second_replay_gives_the_error_forms(monkeypatch):
    def other(target, callback, **kw):
        r = _inner([])(target, callback, **kw)
        r.olean_sha256 = "a" * 64
        return r
    rc, out, err, _ = run(monkeypatch, replay=K1.Vac(other, [THM]))
    doc = json.loads(out)
    assert rc == 0 and doc["verdict"] == "PROBE_ONLY"
    assert doc["examined"].startswith("ERROR(") and doc["label_v3"].startswith("ERROR")
    assert "not bound" in _lines(err)[0]


def test_a_set_up_refusal_gives_the_error_forms(monkeypatch):
    def refused(target, callback, **kw):
        return ReplayResult("ERROR", "cannot set up the replay: no readable trusted manifest at /x")
    rc, out, err, _ = run(monkeypatch, replay=refused)
    doc = json.loads(out)
    assert rc == 0 and doc["examined"].startswith("ERROR(") and doc["label_v3"].startswith("ERROR")


def test_a_non_pinned_env_is_not_run_null_and_said(monkeypatch):
    def other_toolchain(target, callback, **kw):
        return ReplayResult("ERROR", "cannot set up the replay: the trusted env's toolchain leanprover/lean4:v4.36.0 "
                                     f"is not the pinned toolchain {policy.PINNED_TOOLCHAIN} that check-built's "
                                     "sections run on")
    rc, out, err, _ = run(monkeypatch, replay=other_toolchain)
    doc = json.loads(out)
    assert rc == 0 and (doc["examined"], doc["label_v3"]) == (None, None)
    assert "full-telescope reading was not run" in _lines(err)[0] and "v4.36.0" in _lines(err)[0]


def test_island_is_not_run_null_and_said(monkeypatch):
    rc, out, err, calls = run(monkeypatch, "--island", "weil")
    doc = json.loads(out)
    assert (doc["examined"], doc["label_v3"]) == (None, None) and calls == []
    assert "full-telescope reading was not run" in _lines(err)[0] and "--island" in _lines(err)[0]


def test_a_probe_that_did_not_replay_does_not_run_the_second_replay(monkeypatch):
    rc, out, err, calls = run(monkeypatch, probe=ProbeResult("ERROR", "cannot set up the replay: x"))
    doc = json.loads(out)
    assert rc == 2 and (doc["examined"], doc["label_v3"]) == (None, None) and calls == []
    assert "full-telescope reading was not run" in _lines(err)[0]


# ---------------------------------------------------------------- readers, help
def test_the_archived_evidence_reader_ignores_the_two_keys(tmp_path):
    from telperion import islands
    from test_islands import THEOREMS, _island, _probe_doc
    root = _island(tmp_path, evidence={"probes": [_probe_doc(t, examined="1/1", label_v3="kernel-checked; open: x")
                                                  for t in THEOREMS]})
    assert islands.island_problems(root, "demo") == []


def test_f2_f3_the_help_says_what_the_exit_means_and_what_it_costs(capsys):
    with pytest.raises(SystemExit):
        cli.main(["probe-negation", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    assert "exit 0 means the OLD probe did not refute the premises before the first arrow" in out
    assert "it is not the full-telescope reading" in out
    assert "two kernel replays" in out and "about twice the time" in out
