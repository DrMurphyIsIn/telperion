"""B-2 (B2_DELTA_NOTE v0.2; bb's review c774cc76 g-4): MCP prove_goal says what Door A says. No Lean.

PE-3: on success MCP prove_goal returned the emitter's Lean file alone: no status line, no "NOT kernel-checked". One
function, `prove.door_a_status(res, json_hint=...)`, now builds Door A's words for both doors; the CLI passes
json_hint=True (its stderr line is unchanged byte for byte) and the MCP tool json_hint=False (no "--json" hint at a
door that has no such flag).

The MCP text's FORM was the user's question (g-4); the user chose the COMMENT form (the Lead's words file, entry 6;
B2_DELTA_NOTE v0.3): `-- <the words>` as the first line and the Lean after it, so the whole text still compiles. Its
rows are W-3 and W-4. The status-line form's two rows (ALT-3, ALT-4), written and skipped before the answer, are
deleted (GREEN's console names them).

Rows W-* are RED before the change; rows C-* are controls that pass before and after."""
from __future__ import annotations

import pytest

from telperion import cli, prove
from telperion.parsing import parse_goal
from telperion.prove import ProofResult
from telperion.trust.claims import Status, status_line

GATE = (("SOSEmitter", "emit", "LintError", "planted"),)
PLANTED_LEAN = "/- telperion planted -/\ntheorem t : (0 : ℝ) ≤ 1 := by norm_num\n"


def _mcp():
    pytest.importorskip("mcp")
    from telperion import mcp_server
    return mcp_server


def _real():
    expr, syms = parse_goal("u + 1", "u")
    return prove.prove_goal(expr, syms, name="Goal", trials=400)


def _planted(monkeypatch, res):
    monkeypatch.setattr(prove, "prove_goal", lambda *a, **k: res)


# ---------------------------------------------------------------- W-1, W-2: the one function
def test_W1_door_a_status_is_the_cli_line(capsys):
    res = _real()
    assert cli.main(["prove", "u + 1", "--symbols", "u"]) == 0
    _out, err = capsys.readouterr()
    assert prove.door_a_status(res, json_hint=True) == err.rstrip("\n").splitlines()[-1]


def test_W2_the_json_hint_is_a_parameter():
    res = ProofResult(proved=True, verdict="PROVED", lean=PLANTED_LEAN, emitter="DirectPolyaEmitter", gate_errors=GATE)
    base = status_line(Status.CERTIFICATE_EMITTED, emitter="DirectPolyaEmitter")
    assert prove.door_a_status(res, json_hint=True) == (
        base + " (earlier rung(s) hit GATE_ERROR: 1; see --json gate_errors)")
    assert prove.door_a_status(res, json_hint=False) == base + " (earlier rung(s) hit GATE_ERROR: 1)"


# ---------------------------------------------------------------- W-3, W-4: the comment form [mcp] (bb's recommendation)
def test_W3_mcp_text_is_the_words_as_a_comment_then_the_lean():
    S = _mcp()
    res = _real()
    words = status_line(Status.CERTIFICATE_EMITTED, emitter=res.emitter)
    assert S.prove_goal("u + 1", "u") == "-- " + words + "\n" + res.lean


def test_W4_mcp_text_with_an_earlier_gate_error(monkeypatch):
    S = _mcp()
    res = ProofResult(proved=True, verdict="PROVED", lean=PLANTED_LEAN, emitter="DirectPolyaEmitter", gate_errors=GATE)
    _planted(monkeypatch, res)
    words = status_line(Status.CERTIFICATE_EMITTED, emitter="DirectPolyaEmitter") + " (earlier rung(s) hit GATE_ERROR: 1)"
    assert S.prove_goal("u + 1", "u") == "-- " + words + "\n" + PLANTED_LEAN


# ---------------------------------------------------------------- controls
def test_C1_cli_stdout_is_the_lean_unchanged(capsys):
    res = _real()
    assert cli.main(["prove", "u + 1", "--symbols", "u"]) == 0
    out, err = capsys.readouterr()
    assert out == res.lean + "\n"
    assert err.rstrip("\n").splitlines()[-1].startswith(status_line(Status.CERTIFICATE_EMITTED, emitter=res.emitter))


def test_C3_mcp_text_carries_the_lean_unchanged():
    S = _mcp()
    res = _real()
    assert S.prove_goal("u + 1", "u").endswith(res.lean)


def test_C5_mcp_triage_text_unchanged(monkeypatch):
    S = _mcp()
    res = ProofResult(proved=False, verdict="FALSE", detail="planted", counterexample={"u": "0"})
    _planted(monkeypatch, res)
    assert S.prove_goal("u + 1", "u") == res.render()
