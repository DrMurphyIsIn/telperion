"""K-0b C9 [BC]: prove_goal's two honesty fixes (sheet v0.2 C9; bb J-1; H-1, H-2 and the notes).

- The record emit is given is an honest one, ("single-goal: no family validation", True), not ("prove_goal", True).
  M-B counted 0 output bytes changed by it: the stamped Lean is pinned byte-identical by tests/test_k0a_honesty.py.
- prove_goal classifies each rung's failure by STAGE (bb J-1; certify's raised types are left alone):
  - inside certify(), CertificationError or ValueError is a REFUSAL: recorded (rung, type) in `refusals`, next rung;
  - inside certify(), any other type, and inside emit(), ANY exception (LintError, a ValueError subclass, included)
    is a GATE ERROR: recorded (rung, stage, type, message) in `gate_errors`; later rungs are still tried;
  - no rung closes and at least one gate error: verdict GATE_ERROR (exit 10), with the H-1 status line;
  - a later rung closes after a gate error: PROVED, and the CERTIFICATE_EMITTED line gets the H-2 suffix.
M-A's corpus (tests/fixtures/k0b_c9_ma_corpus.json, 65 goals, 101 certify refusals) changes 0 verdicts. That corpus
never reaches the emit path (bb's limit on M-A's zero), so the planted tests below are what exercise it."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp

from telperion import cli, prove
from telperion.lint import LintError
from telperion.tactic import discharge

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "tests" / "fixtures" / "k0b_c9_ma_corpus.json"
CORPUS_MD5 = "f6adee29166dfa8bc3e7540647152305"
u = sp.Symbol("u", nonnegative=True)
BOTH = u**2 + 1                     # both the Polya and the SOS rung certify and emit it (1 + u is Polya-only)
H1 = ("telperion: GATE_ERROR at {stage} - Telperion failed inside its own {stage} step (a Telperion bug, please "
      "report it); no Lean emitted")
H2 = " (earlier rung(s) hit GATE_ERROR: {n}; see --json gate_errors)"


def _emit_raising(exc, *, times=None):
    """A planted emit: raises `exc` (the first `times` calls only, when given), else runs the real emit."""
    real, calls = prove.emit, []

    def emit(*a, **k):
        calls.append(1)
        if times is None or len(calls) <= times:
            raise exc
        return real(*a, **k)
    return emit


# ---------------------------------------------------------------- the honest record (l.150)
def test_emit_gets_the_honest_record(monkeypatch):
    seen, real = [], prove.emit

    def emit(certified, profile, emitters, report):
        seen.append(report.checks)
        return real(certified, profile, emitters, report)
    monkeypatch.setattr(prove, "emit", emit)
    assert prove.prove_goal(1 + u, (u,)).proved
    assert seen == [(("single-goal: no family validation", True),)]


# ---------------------------------------------------------------- refusals (certify stage)
def test_certify_refusal_is_recorded_and_the_next_rung_runs():
    res = prove.prove_goal((u - 1) ** 2, (u,))            # Polya refuses the interior zero; SOS closes it
    assert res.verdict == "PROVED" and res.emitter == "SOSEmitter"
    assert res.refusals == (("DirectPolyaEmitter", "CertificationError"),)
    assert res.gate_errors == ()


def test_certify_value_error_is_a_refusal(monkeypatch):
    real, calls = prove.certify, []

    def certify(fam):
        calls.append(1)
        if len(calls) == 1:
            raise ValueError("planted certify ValueError")
        return real(fam)
    monkeypatch.setattr(prove, "certify", certify)
    res = prove.prove_goal(BOTH, (u,))
    assert res.verdict == "PROVED" and res.emitter == "SOSEmitter"
    assert res.refusals == (("DirectPolyaEmitter", "ValueError"),) and res.gate_errors == ()


def test_certify_other_type_is_a_gate_error(monkeypatch):
    def certify(fam):
        raise RuntimeError("planted certify bug")
    monkeypatch.setattr(prove, "certify", certify)
    res = prove.prove_goal(1 + u, (u,))
    assert res.verdict == "GATE_ERROR" and not res.proved and res.lean is None
    assert res.refusals == ()
    assert res.gate_errors[0] == ("DirectPolyaEmitter", "certify", "RuntimeError", "planted certify bug")


# ---------------------------------------------------------------- gate errors (emit stage)
def test_emit_stage_lint_error_is_a_gate_error_not_a_refusal(monkeypatch):
    assert issubclass(LintError, ValueError)               # the reason the rule is by stage, not by type
    monkeypatch.setattr(prove, "emit", _emit_raising(LintError("planted lint failure")))
    res = prove.prove_goal(BOTH, (u,))
    assert res.verdict == "GATE_ERROR" and not res.proved and res.lean is None
    assert res.refusals == ()
    assert [g[:3] for g in res.gate_errors[:2]] == [("DirectPolyaEmitter", "emit", "LintError"),
                                                     ("SOSEmitter", "emit", "LintError")]
    assert all(g[1:3] == ("emit", "LintError") for g in res.gate_errors)
    assert all(g[3] == "planted lint failure" for g in res.gate_errors)
    assert "planted lint failure" in res.detail


def test_a_later_rung_closes_after_a_gate_error(monkeypatch):
    monkeypatch.setattr(prove, "emit", _emit_raising(LintError("planted"), times=1))
    res = prove.prove_goal(BOTH, (u,))
    assert res.verdict == "PROVED" and res.proved and res.emitter == "SOSEmitter"
    assert res.gate_errors == (("DirectPolyaEmitter", "emit", "LintError", "planted"),)


# ---------------------------------------------------------------- the CLI and the wire form
def _prove_cli(capsys, *extra):
    rc = cli.main(["prove", "u**2 + 1", "--symbols", "u", *extra])
    out, err = capsys.readouterr()
    return rc, out, err


def test_cli_gate_error_exit_10_and_the_H1_line(capsys, monkeypatch):
    monkeypatch.setattr(prove, "emit", _emit_raising(LintError("planted lint failure")))
    rc, out, err = _prove_cli(capsys)
    assert rc == 10 and out == ""
    lines = err.splitlines()
    assert H1.format(stage="emit") in lines
    assert lines[0] == H1.format(stage="emit")
    assert "planted lint failure" in err
    assert lines[0].isascii()


def test_cli_success_after_a_gate_error_has_the_H2_suffix(capsys, monkeypatch):
    monkeypatch.setattr(prove, "emit", _emit_raising(LintError("planted"), times=1))
    rc, out, err = _prove_cli(capsys)
    assert rc == 0 and out.strip()
    assert err.splitlines()[-1] == ("telperion: CERTIFICATE_EMITTED via SOSEmitter - Lean text emitted, NOT "
                                    "kernel-checked (compile it with Lean to check it)" + H2.format(n=1))


def test_cli_success_without_a_gate_error_has_no_suffix(capsys):
    rc, out, err = _prove_cli(capsys)
    assert rc == 0 and "GATE_ERROR" not in err


def test_json_gate_error(capsys, monkeypatch):
    monkeypatch.setattr(prove, "emit", _emit_raising(LintError("planted lint failure")))
    rc, out, err = _prove_cli(capsys, "--json")
    resp = json.loads(out)
    assert rc == 10
    assert (resp["proved"], resp["verdict"], resp["label"], resp["certificate_emitted"], resp["aux_lemma"]) == \
        (False, "GATE_ERROR", "GATE_ERROR", False, None)
    assert resp["refusals"] == []
    assert resp["gate_errors"][0] == {"rung": "DirectPolyaEmitter", "stage": "emit", "type": "LintError",
                                      "message": "planted lint failure"}


def test_json_refusals_listed():
    resp = discharge("(u - 1)**2", "u")
    assert resp["refusals"] == [{"rung": "DirectPolyaEmitter", "type": "CertificationError"}]
    assert resp["gate_errors"] == []
    json.loads(json.dumps(resp))


def test_exit_table_states_once_that_0_is_not_kernel_checked():
    doc = " ".join(cli.cmd_prove.__doc__.split())
    assert doc.count("0 = certificate emitted (not kernel-checked) - there is no --kernel option yet") == 1
    assert "10 = GATE_ERROR" in doc


# ---------------------------------------------------------------- claims
def test_gate_error_status_line():
    from telperion.trust.claims import Status, status_line
    for stage in ("certify", "emit"):
        line = status_line(Status.GATE_ERROR, stage=stage)
        assert line == H1.format(stage=stage) and line.isascii()


# ---------------------------------------------------------------- M-A's corpus: 0 verdict changes
def test_ma_corpus_changes_no_verdict():
    assert hashlib.md5(CORPUS.read_bytes()).hexdigest() == CORPUS_MD5
    rows = json.loads(CORPUS.read_text(encoding="utf-8"))["rows"]
    assert len(rows) == 65 and sum(len(r["refusals"]) for r in rows) == 101
    changed = []
    for r in rows:
        res = prove.prove_goal(sp.sympify(r["goal"]), tuple(sp.sympify(s) for s in r["symbols"]), name="Goal")
        if (res.verdict, [list(x) for x in res.refusals], res.gate_errors) != (r["verdict"], r["refusals"], ()):
            changed.append((r["goal"], res.verdict, res.refusals, res.gate_errors))
    assert changed == []
