"""K-4 K4-0b: one parse step for `prove` (K4_0b_NOTE v0.1 f1f0144b; bb's review d9890d2c, d-1, Q-3), with no Lean.

`telperion.parsing.parse_goal(expression, symbols)` is the one place `prove` parses its expression: the one-goal
--kernel door, the --goals door (each line), and (bb d-1) plain `prove` without --kernel. Its `try` covers the one
call to safe_parse_expr; every error the parser can raise there is ExpressionRefused, so INPUT_REFUSED, exit 10, never a
traceback:
- today's three types (ValueError, which includes UnsafeExpressionError; SyntaxError; TypeError) with today's message,
  `the expression: <message>`;
- named: tokenize.TokenError (an unbalanced or lone `(`, nesting over 200) and RecursionError (a long power chain),
  `the expression: <Type>: <message>`;
- the one last catch at that step, `the expression could not be parsed (<Type>: <message>)`.
A later step's exception is not caught by it. The power-tower hang is K4-0c's, not this step's."""
from __future__ import annotations

import ast
import json
from pathlib import Path

import pytest
import sympy as sp

from telperion import cli
from telperion import parsing as parsing_mod
from telperion import prove as prove_mod

from k4_world import BatchWorld, gev

CASES = {
    "unbalanced_open": ("1 + (", "the expression"),              # K4-0c (bb Q-4): these four are now refused
    "lone_open": ("(", "the expression"),                        # by ast.parse or rule S, whose words vary
    "nesting_250": ("(" * 250 + "u" + ")" * 250, "the expression"),  # with the Python version; the named
    "power_chain_recursion": ("u**" * 2000 + "u", "the expression"),  # branches are held in test_k4_0c_bounds
    "syntax_error": ("1 + u +", "the expression: "),
    "unsafe_name": ("1 + v", "the expression: unknown name"),
    "last_catch": ("1 + u", "the expression could not be parsed (LookupError"),
}


@pytest.fixture
def world(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


def _arm(case, monkeypatch, only=None):
    """For last_catch: sympy's parse_expr raises an exception no handler names (for the text `only`, if given)."""
    if case != "last_catch":
        return
    real = parsing_mod.sp.parse_expr

    def boom(text, *a, **kw):
        if only is None or text == only:
            raise LookupError("planted: not a parser error anyone names")
        return real(text, *a, **kw)
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", boom)


@pytest.mark.parametrize("case", list(CASES))
def test_one_goal_parse_error_refused(case, world, monkeypatch, capsys):
    text, prefix = CASES[case]
    _arm(case, monkeypatch)
    rc = cli.main(["prove", text, "--symbols", "u", "--name", "ga", "--kernel", "--json"])
    j = json.loads(capsys.readouterr().out)
    assert rc == 10 and j["verdict"] == "INPUT_REFUSED" and j["detail"].startswith(prefix), j["detail"][:120]
    assert world.builds == [] and world.replays == []


@pytest.mark.parametrize("case", list(CASES))
def test_goals_parse_error_refused(case, world, monkeypatch, tmp_path, capsys):
    text, prefix = CASES[case]
    bad = "u + 7" if case == "last_catch" else text           # last_catch: the planted error on gb's text only
    _arm(case, monkeypatch, only=bad)
    f = tmp_path / "goals.jsonl"
    f.write_text("".join(json.dumps({"expression": e, "symbols": "u", "name": n}) + "\n"
                         for n, e in (("ga", "1 + u"), ("gb", bad), ("gc", "1 + u"))), encoding="utf-8")
    rc = cli.main(["prove", "--kernel", "--goals", str(f), "--json"])
    lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
    assert [j["verdict"] for j in lines] == ["KERNEL_CHECKED", "INPUT_REFUSED", "KERNEL_CHECKED"] and rc == 10
    assert lines[1]["detail"].startswith(prefix), lines[1]["detail"][:120]


@pytest.mark.parametrize("case", list(CASES))
def test_plain_prove_parse_error_refused(case, monkeypatch, capsys):
    """bb d-1: plain `prove` (no --kernel) refuses the same way: one INPUT_REFUSED status line on stderr naming the
    reason, nothing on stdout, exit 10."""
    text, prefix = CASES[case]
    _arm(case, monkeypatch)
    rc = cli.main(["prove", text, "--symbols", "u"])
    o = capsys.readouterr()
    assert rc == 10 and o.out == "" and "INPUT_REFUSED" in o.err and prefix in o.err, o.err[:200]


def test_plain_prove_json_parse_error_refused_on_stderr(capsys):
    """bb d-1: with --json the discharge contract's verdict vocabulary has no refusal, so the refusal is stderr and
    exit 10 with stdout empty, as without --json (no new key or value in the contract)."""
    rc = cli.main(["prove", "1 + (", "--symbols", "u", "--json"])
    o = capsys.readouterr()
    assert rc == 10 and o.out == "" and "INPUT_REFUSED" in o.err


def test_the_prove_doors_use_parse_goal():
    """The one-goal --kernel door, the --goals door and plain prove each call parse_goal and none calls
    safe_parse_expr."""
    tree = ast.parse(Path(cli.__file__).read_text(encoding="utf-8"))
    fns = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}

    def calls(fn):
        return {c.func.id if isinstance(c.func, ast.Name) else getattr(c.func, "attr", None)
                for c in ast.walk(fns[fn]) if isinstance(c, ast.Call)}
    for fn in ("cmd_prove", "_cmd_prove_kernel", "_cmd_prove_goals"):
        assert "parse_goal" in calls(fn) and "safe_parse_expr" not in calls(fn), fn


def test_a_later_exception_is_not_swallowed(world, monkeypatch):
    """The catch is at the parse step only: an exception after it (here from the rung source) still propagates."""
    def raising(expr, syms, name):
        raise LookupError("a later step")
    monkeypatch.setattr(prove_mod, "kernel_rungs", raising)
    with pytest.raises(LookupError):
        cli.main(["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"])


def test_goals_help_says_symbols_and_name_are_per_line(capsys):
    """bb e-4: with --goals the command line's --symbols and --name are not used; each line carries its own."""
    with pytest.raises(SystemExit):
        cli.main(["prove", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    assert "--symbols, --name and --namespace's default are not used with --goals" in out
