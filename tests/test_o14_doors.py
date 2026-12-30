"""O-14: every door that takes an expression string parses through parsing.parse_goal or parse_expression
(O14_NOTE v0.3 740d72d3; bb 6a66fd9e a-1 to a-7). No Lean.

The doors: CLI probe, diagnose (its expression form), ties, hunt, sonc and psd; the MCP tools polya_probe, diagnose,
ties, hunt, prove_goal and discharge_goal; discharge v1 and discharge_json; evolve's ratio parse; formalize's
proposer. A refusal is INPUT_REFUSED: exit 10 with stdout empty on the CLI, the status line as the text of an MCP tool
that runs a CLI command (and of prove_goal), ExpressionRefused raised by discharge_goal, discharge v1 and formalize, a
miss in evolve. Nothing reaches sympy's parser for a refused input (the `no_sympy` recorder). MCP diagnose no longer
takes the `path:factory` form (A-3); the CLI keeps it.
"""
from __future__ import annotations

import ast
import contextlib
import io
import json
import platform
from pathlib import Path

import pytest
import sympy as sp

from telperion import cli
from telperion import parsing as parsing_mod
from telperion.parsing import ExpressionRefused, parse_goal

ROOT = Path(__file__).resolve().parents[1]
GOLDEN = json.loads((ROOT / "tests" / "fixtures" / "o14_door_golden.json").read_text(encoding="utf-8"))
# O-14b2 (bb f-1): keyed on Python's major.minor and sympy's version, so a CI job with another patch level runs them
SAME_VERSIONS = (GOLDEN["python"].split(".")[:2] == platform.python_version().split(".")[:2]
                 and GOLDEN["sympy"] == sp.__version__)
VERSIONS_WHY = (f"the golden was made with Python {GOLDEN['python']} and sympy {GOLDEN['sympy']}; this run has "
                f"Python {platform.python_version()} and sympy {sp.__version__} (major.minor or sympy differ), and "
                f"an answer's text can move with them")

INPUTS = {                                              # (expression, symbols)
    "I-1": ("(u", "u"),
    "I-2": ("9" + "**9" * 2, "u"),                      # built from pieces: test_k4_0c_bounds' control scan
    "I-3": ("0x10 - 16", "x10"),
    "I-4": ("2j", "j"),
    "I-5": ("2 - True", "True"),
    "I-6": ("None", "None"),
    "I-7": ("(" * 300 + "u" + ")" * 300, "u"),
    "I-8": ("u" + "**u" * 3000, "u"),
}
I8_FORMS = ("the expression: RecursionError: ", "the expression could not be parsed (")
STATUS = "telperion: INPUT_REFUSED"
CLI_DOORS = ("probe", "diagnose", "ties", "hunt", "sonc")


@pytest.fixture
def no_sympy(monkeypatch):
    """sympy's parse_expr as a double that records each call (and raises): a refused case must not reach it."""
    reached: list = []

    def double(text, *a, **kw):
        reached.append(text)
        raise LookupError("the sympy parse was reached")
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", double)
    return reached


def run_cli(argv):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = cli.main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue()


def _mcp():
    pytest.importorskip("mcp")
    from telperion import mcp_server
    return mcp_server


# ---------------------------------------------------------------- T-1, T-17: the CLI doors refuse
@pytest.mark.parametrize("case", sorted(INPUTS))
@pytest.mark.parametrize("door", CLI_DOORS)
def test_cli_door_refuses(door, case, no_sympy, tmp_path):
    """T-1: exit 10, stdout empty, the INPUT_REFUSED line on stderr, nothing parsed by sympy, no ledger written."""
    expr, syms = INPUTS[case]
    ledger = tmp_path / "ledger.json"
    extra = ["--ledger", str(ledger)] if door in ("diagnose", "hunt") else []
    rc, out, err = run_cli([door, f"--symbols={syms}", *extra, "--", expr])
    assert (rc, out) == (10, "") and err.startswith(STATUS), (rc, out[:80], err[:200])
    assert no_sympy == [] and not ledger.exists()
    if case == "I-8":
        assert any(f in err for f in I8_FORMS), err[:300]


@pytest.mark.parametrize("syms", ["True", "u,u"])
@pytest.mark.parametrize("door", CLI_DOORS)
def test_moved_doors_check_symbols(door, syms):
    """T-17 (n-1): the moved doors inherit parse_goal's symbol-name check."""
    rc, out, err = run_cli([door, f"--symbols={syms}", "--", "u + 1"])
    assert (rc, out) == (10, "") and "the symbols:" in err, (rc, err[:200])


# ---------------------------------------------------------------- T-2, T-6: accepted controls unchanged
@pytest.mark.skipif(not SAME_VERSIONS, reason=VERSIONS_WHY)
@pytest.mark.parametrize("case", ["C-1", "C-2", "C-3"])
@pytest.mark.parametrize("door", CLI_DOORS)
def test_cli_door_controls_unchanged(door, case):
    """T-2 (r-6, a-7): an accepted control's exit and stdout equal the golden made before the src change. sonc's C-1
    is a polynomial (bb f-2; the rational C-1 raised PolynomialError in sonc and is refused since O-14b2)."""
    g = GOLDEN["cli"][door][case]
    if "raises" in g:
        with pytest.raises(Exception) as e:
            cli.main(g["argv"])
        assert type(e.value).__name__ == g["raises"]
        return
    rc, out, _err = run_cli(g["argv"])
    assert (rc, out) == (g["rc"], g["stdout"])


def test_golden_was_made_at_the_base():
    """r-6, a-7: the golden was made before a src change and records the interpreter and sympy: first at main e291dd7
    (O-14 commit 1), remade at ed23325 for O-14b2 with sonc's polynomial C-1 (bb f-2); its other 22 answers were
    byte-equal to e291dd7's."""
    assert GOLDEN["generated_at_commit"] == "ed23325c512c7a06f745e8139ce8c35b75458c91"
    assert GOLDEN["python"] and GOLDEN["sympy"]


@pytest.mark.skipif(not SAME_VERSIONS, reason=VERSIONS_WHY)
@pytest.mark.parametrize("case", ["C-1", "C-2"])
@pytest.mark.parametrize("tool", ["polya_probe", "diagnose", "ties", "hunt"])
def test_mcp_cli_tool_controls_unchanged(tool, case):
    """T-6: the four MCP tools that run a CLI command answer an accepted control as at the base."""
    S = _mcp()
    g = GOLDEN["mcp"][tool][case]
    assert getattr(S, g["tool"])(**g["kwargs"]) == g["text"]


# ---------------------------------------------------------------- T-4 to T-5, T-10: the MCP tools run by _cli
MCP_ROWS = {"I-1": INPUTS["I-1"], "I-3": INPUTS["I-3"], "I-5": INPUTS["I-5"], "I-6": INPUTS["I-6"],
            "2001 chars": ("u+" * 1000 + "u", "u"), "9 symbols": ("a", "a,b,c,d,e,f,g,h,k"),
            "a newline": ("u\n+1", "u")}
MCP_TOOLS = {"polya_probe": lambda S, e, s: S.polya_probe(e, s), "diagnose": lambda S, e, s: S.diagnose(e, s, 50),
             "ties": lambda S, e, s: S.ties(e, s), "hunt": lambda S, e, s: S.hunt(e, s, 5)}


@pytest.mark.parametrize("row", list(MCP_ROWS))
@pytest.mark.parametrize("tool", list(MCP_TOOLS))
def test_mcp_cli_tool_refuses(tool, row, no_sympy):
    """T-4: the INPUT_REFUSED line as the tool's text, no exception, nothing parsed by sympy (parsing.MCP_LIMITS)."""
    S = _mcp()
    text = MCP_TOOLS[tool](S, *MCP_ROWS[row])
    assert text.startswith(STATUS), text[:200]
    assert no_sympy == []


FAMILY_SRC = ("from pathlib import Path\nPath(__file__).with_name('imported.marker').write_text('x')\n"
              "class _Fam:\n    name = 'fam'\n\ndef factory():\n    return _Fam()\n")


def _family(tmp_path, monkeypatch):
    (tmp_path / "fam.py").write_text(FAMILY_SRC)
    import telperion.diagnose as dmod
    monkeypatch.setattr(dmod, "diagnose_family", lambda fam, trials=400: [])
    return f"{tmp_path / 'fam.py'}:factory", tmp_path / "imported.marker"


def test_mcp_diagnose_refuses_a_family_target(tmp_path, monkeypatch):
    """T-4b (A-3): MCP diagnose no longer takes `path:factory`: refused at the pre-check (`:` is outside the token
    filter), and the named module is not imported."""
    S = _mcp()
    target, marker = _family(tmp_path, monkeypatch)
    text = S.diagnose(target, "u", 50)
    assert text.startswith(STATUS), text[:200]
    assert not marker.exists()


def test_cli_diagnose_keeps_the_family_form(tmp_path, monkeypatch):
    """T-4c (A-3): the CLI keeps the family form: the branch runs as at the base."""
    target, marker = _family(tmp_path, monkeypatch)
    rc, out, _err = run_cli(["diagnose", target])
    assert (rc, out) == (0, "all instances of fam are certifiable\n") and marker.exists()


def test_mcp_diagnose_a_file_name_without_a_colon(tmp_path, monkeypatch):
    """T-4d (a-3): a target with no `:` that names an existing file is an unknown name, refused."""
    S = _mcp()
    monkeypatch.chdir(tmp_path)
    (tmp_path / "fam").write_text("u")
    text = S.diagnose("fam", "u", 50)
    assert text.startswith(STATUS) and "unknown name 'fam'" in text, text[:200]


@pytest.mark.parametrize("tool", list(MCP_TOOLS))
def test_mcp_cli_tool_argv_is_safe(tool):
    """T-5 (M-4): `-u+1` reaches the command as the expression (`--` before it), not as an option."""
    S = _mcp()
    argv = {"polya_probe": ["probe", "--symbols=u", "--", "-u+1"],
            "diagnose": ["diagnose", "--symbols=u", "--trials", "50", "--", "-u+1"],
            "ties": ["ties", "--symbols=u", "--", "-u+1"],
            "hunt": ["hunt", "--symbols=u", "--iters", "5", "--", "-u+1"]}[tool]
    rc, out, _err = run_cli(argv)
    assert rc != 2 and MCP_TOOLS[tool](S, "-u+1", "u") == (out.strip() or f"exit {rc}")


def test_cli_never_returns_a_traceback(monkeypatch):
    """T-10 (r-3): `_cli` returns stderr only on exit 10 or 2 with a status line or usage text: a command that writes
    other text to stderr and exits 1 gives `exit 1`; an exception is not caught."""
    S = _mcp()
    import telperion.cli as cmod

    def noisy(argv):
        import sys
        print("Traceback (most recent call last): planted", file=sys.stderr)
        return 1
    monkeypatch.setattr(cmod, "main", noisy)
    assert S.polya_probe("u", "u") == "exit 1"

    def raises(argv):
        raise RuntimeError("planted")
    monkeypatch.setattr(cmod, "main", raises)
    with pytest.raises(RuntimeError):
        S.polya_probe("u", "u")


# ---------------------------------------------------------------- T-7, T-8: MCP prove_goal and discharge_goal
@pytest.mark.parametrize("case", sorted(INPUTS))
def test_mcp_prove_goal_refuses(case, no_sympy, monkeypatch):
    """T-7 (a-5): MCP prove_goal returns the INPUT_REFUSED text for every refusal, a symbol name included (until
    O-14 a name refusal raised); prove_goal is not called."""
    S = _mcp()
    import telperion.prove as pmod

    def reached(*a, **kw):
        raise AssertionError("prove_goal was reached")
    monkeypatch.setattr(pmod, "prove_goal", reached)
    text = S.prove_goal(*INPUTS[case])
    assert text.startswith(STATUS), text[:200]
    assert no_sympy == []


@pytest.mark.parametrize("case", sorted(INPUTS))
def test_mcp_discharge_goal_refuses(case, no_sympy):
    """T-8 (Q-2 (A)): MCP discharge_goal raises ExpressionRefused, as before (no wire change)."""
    S = _mcp()
    with pytest.raises(ExpressionRefused):
        S.discharge_goal(*INPUTS[case])
    assert no_sympy == []


# ---------------------------------------------------------------- T-9: discharge v1 and discharge_json
@pytest.mark.parametrize("case", sorted(INPUTS))
def test_discharge_v1_refuses(case, no_sympy):
    """T-9: discharge v1 with the wire form raises ExpressionRefused; nothing parsed by sympy."""
    from telperion import tactic
    with pytest.raises(ExpressionRefused):
        tactic.discharge(*INPUTS[case])
    assert no_sympy == []


def test_discharge_json_refuses(no_sympy):
    from telperion import tactic
    with pytest.raises(ExpressionRefused):
        tactic.discharge_json(json.dumps({"target": "(u", "symbols": "u"}))
    assert no_sympy == []


# ---------------------------------------------------------------- T-11, T-12: evolve and formalize
EVOLVE = {"open": "(s", "tower": "9" + "**9" * 2 + "*s", "chain": "s" + "**s" * 3000}   # pieces, as I-2


@pytest.mark.parametrize("case", list(EVOLVE))
def test_evolve_bad_ratio_is_a_miss(case, no_sympy):
    """T-11: an unparseable ratio is a miss: from_llm_text gives None; to_certificate's error names
    ExpressionRefused."""
    from telperion.evolve.genome import UnimodalGenome, from_llm_text, to_certificate
    src = EVOLVE[case]
    assert from_llm_text(json.dumps({"ratio_src": src, "s0": 0, "lift_max": 1})) is None
    cert, art = to_certificate(UnimodalGenome(ratio_src=src, s0=0, lift_max=1))
    assert cert is None and art["error"].startswith("parse: ExpressionRefused"), art
    assert no_sympy == []


@pytest.mark.parametrize("case", ["I-1", "I-2"])
def test_formalize_proposer_refuses(case, no_sympy, monkeypatch):
    """T-12 (Q-1): formalize's opt-in proposer raises ExpressionRefused on a refused proposal."""
    import telperion.evolve.ollama as omod
    from telperion.formalize import ollama_proposer

    class FakeClient:
        def __init__(self, **kw):
            pass

        def chat(self, **kw):
            return INPUTS[case][0]
    monkeypatch.setattr(omod, "OllamaClient", FakeClient)
    propose = ollama_proposer((sp.Symbol("u", nonnegative=True),))
    with pytest.raises(ExpressionRefused):
        propose("an informal claim")
    assert no_sympy == []


# ---------------------------------------------------------------- T-13: psd
PSD = {"a name": "x", "ragged": "[[1, 2], [3]]", "a huge literal": "[['1e9999999']]", "complex": "[[1j]]",
       "a float": "[[0.1]]", "a bool": "[[True]]"}


@pytest.mark.parametrize("case", list(PSD))
def test_psd_refuses(case):
    """T-13 (r-1): psd refuses with exit 10 and stdout empty."""
    rc, out, err = run_cli(["psd", PSD[case]])
    assert (rc, out) == (10, "") and err.startswith(STATUS), (rc, out[:80], err[:200])


# ---------------------------------------------------------------- T-14 to T-18: static and limits
def _calls(path: Path, name: str) -> list:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return [n for n in ast.walk(tree) if isinstance(n, ast.Call)
            and (getattr(n.func, "id", None) == name or getattr(n.func, "attr", None) == name)]


def test_no_door_calls_safe_parse_expr():
    """T-14: only parsing.py calls safe_parse_expr."""
    src = ROOT / "src" / "telperion"
    callers = sorted(str(p.relative_to(src)) for p in src.rglob("*.py") if _calls(p, "safe_parse_expr"))
    assert callers == ["parsing.py"], callers


def _func(path: Path, name: str):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return next(n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name == name)


def test_expression_doors_use_parse_goal():
    """T-15: the CLI doors parse through _door_parse (parse_goal); the MCP doors through parse_goal or _refused."""
    src = ROOT / "src" / "telperion"
    door_parse = _func(src / "cli.py", "_door_parse")
    assert [c for c in ast.walk(door_parse) if isinstance(c, ast.Call) and getattr(c.func, "id", None) == "parse_goal"]
    for name in ("cmd_probe", "cmd_diagnose", "cmd_ties", "cmd_hunt", "cmd_sonc"):
        f = _func(src / "cli.py", name)
        calls = {getattr(c.func, "id", None) for c in ast.walk(f) if isinstance(c, ast.Call)}
        assert "_door_parse" in calls and "safe_parse_expr" not in calls, name
    for name in ("polya_probe", "diagnose", "ties", "hunt", "prove_goal", "discharge_goal"):
        f = _func(src / "mcp_server.py", name)
        calls = {getattr(c.func, "id", None) for c in ast.walk(f) if isinstance(c, ast.Call)}
        assert calls & {"parse_goal", "_refused"} and "safe_parse_expr" not in calls, name


def test_mcp_limits_agree():
    """T-16: parsing.MCP_LIMITS equals mcp_kernel.MCP_LIMITS."""
    from telperion import mcp_kernel
    assert parsing_mod.MCP_LIMITS == mcp_kernel.MCP_LIMITS


def test_prove_doors_never_pass_real():
    """T-18 (r-5): no parse_goal call in the prove doors passes `real`. Stage 1 (a)-1 (bb r-2): every door named here
    exists in one of the four files, so a renamed door fails this row instead of leaving its walk."""
    src = ROOT / "src" / "telperion"
    doors = ("cmd_prove", "_cmd_prove_kernel", "_kernel_outcome", "_cmd_prove_goals", "discharge",
             "_discharge_v3", "prove_goal", "discharge_goal", "prove_kernel", "kernel_prove_json")
    seen = set()
    for path in (src / "cli.py", src / "mcp_kernel.py", src / "tactic.py", src / "mcp_server.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for f in ast.walk(tree):
            if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)) and f.name in doors:
                seen.add(f.name)
                for c in ast.walk(f):
                    if isinstance(c, ast.Call) and getattr(c.func, "id", None) == "parse_goal":
                        assert "real" not in [k.arg for k in c.keywords], (path.name, f.name)
    assert sorted(set(doors) - seen) == [], "a named door no longer exists"


# ---------------------------------------------------------------- T-19: O-14b, rule V (bb Q-6 (a))
NON_FINITE = {"u/0": "u/0", "0/0": "0/0", "1/(u-u)": "1/(u - u)"}
POWERS = {"u**0.5": "u**0.5", "u**(1/2)": "u**(1/2)", "2**u": "2**u"}
RULE_V = {**NON_FINITE, **POWERS}


@pytest.mark.parametrize("case", list(RULE_V))
def test_rule_v_plain_prove(case):
    """T-19: plain prove refuses with exit 10 and stdout empty. At e291dd7 `u/0`, `0/0` and `1/(u - u)` were GATE_ERROR
    11 (a certify step raising on zoo or nan, since K4-5f; a traceback before it) and the three powers a traceback
    (PolynomialError in the triage)."""
    rc, out, err = run_cli(["prove", RULE_V[case], "--symbols", "u"])
    assert (rc, out) == (10, "") and err.startswith(STATUS) and "the expression:" in err, (rc, err[:200])


@pytest.mark.parametrize("case", list(RULE_V))
def test_rule_v_discharge_v1(case):
    from telperion import tactic
    with pytest.raises(ExpressionRefused):
        tactic.discharge(RULE_V[case], "u")


@pytest.mark.parametrize("case", ["u/0", "0/0", "u**0.5", "2**u"])
def test_rule_v_kernel_door(case, monkeypatch, tmp_path):
    """T-19 kernel-door rows: `prove --kernel --json` still exits 10 with no Lean call (fakes); the message is now the
    parse's, where R2's render refused before."""
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    from k4_world import BatchWorld
    w = BatchWorld(monkeypatch, tmp_path)
    rc, out, _err = run_cli(["prove", RULE_V[case], "--symbols", "u", "--kernel", "--json"])
    j = json.loads(out)
    assert rc == 10 and j["verdict"] == "INPUT_REFUSED" and j["detail"].startswith("the expression:"), (rc, j)
    assert w.builds == [] and w.replays == []


@pytest.mark.parametrize("case", list(POWERS))
@pytest.mark.parametrize("door", ["probe", "diagnose", "ties", "sonc"])
def test_rule_v_powers_refused_where_they_raised(door, case):
    """T-19, bb's RED table: probe, diagnose, ties and sonc raised PolynomialError on these powers at the base, so
    they get the refusal."""
    rc, out, err = run_cli([door, "--symbols=u", "--", POWERS[case]])
    assert (rc, out) == (10, "") and "(rule V)" in err, (rc, err[:200])


HUNT_AT_BASE = {"u**0.5": "adversarial minimum: 0 at u = 0  [12 exact evaluations]\n",
                "u**(1/2)": "adversarial minimum: 0 at u = 0  [12 exact evaluations]\n",
                "2**u": "adversarial minimum: 1 at u = 0  [12 exact evaluations]\n"}


@pytest.mark.parametrize("case", list(POWERS))
def test_rule_v_hunt_keeps_its_answer(case):
    """T-19 control rows: hunt answered these powers at the base (numeric) and keeps the answer (powers="any")."""
    rc, out, _err = run_cli(["hunt", "--symbols=u", "--iters", "5", "--restarts", "1", "--", POWERS[case]])
    assert (rc, out) == (0, HUNT_AT_BASE[case])


@pytest.mark.parametrize("case", ["s**0.5", "s**(1/2)", "2**s"])
def test_rule_v_evolve_keeps_its_answer(case):
    """T-19 control rows: evolve gave a miss from the certifier (not from the parse) at the base, and still does."""
    from telperion.evolve.genome import UnimodalGenome, from_llm_text, to_certificate
    assert from_llm_text(json.dumps({"ratio_src": case, "s0": 0, "lift_max": 1})) is not None
    cert, art = to_certificate(UnimodalGenome(ratio_src=case, s0=0, lift_max=1))
    assert cert is None and art["error"].startswith("PolynomialError"), art


@pytest.mark.parametrize("door", CLI_DOORS)
def test_rule_v_non_finite_on_every_cli_door(door):
    """T-19: the non-finite part is on every door, hunt included."""
    rc, out, err = run_cli([door, "--symbols=u", "--", "u/0"])
    assert (rc, out) == (10, "") and "not a finite real number" in err, (rc, err[:200])


def test_rule_v_non_finite_evolve_is_a_miss():
    from telperion.evolve.genome import UnimodalGenome, to_certificate
    cert, art = to_certificate(UnimodalGenome(ratio_src="s/0", s0=0, lift_max=1))
    assert cert is None and art["error"].startswith("parse: ExpressionRefused"), art


@pytest.mark.parametrize("tool", ["polya_probe", "diagnose", "ties", "hunt"])
def test_rule_v_mcp_tools(tool):
    """T-19 [mcp]: the MCP tools follow their CLI door: refused, but hunt answers as the CLI's hunt."""
    S = _mcp()
    text = MCP_TOOLS[tool](S, "u**0.5", "u")
    if tool == "hunt":
        rc, out, _err = run_cli(["hunt", "--symbols=u", "--iters", "5", "--", "u**0.5"])
        assert text == out.strip()
    else:
        assert text.startswith(STATUS) and "(rule V)" in text, text[:200]


def test_rule_v_mcp_prove_goal_and_discharge_goal():
    S = _mcp()
    assert S.prove_goal("u/0", "u").startswith(STATUS)
    with pytest.raises(ExpressionRefused):
        S.discharge_goal("u/0", "u")


# ---------------------------------------------------------------- T-21, T-22: O-14c (bb Q-7)
def test_no_symbols_rational_sos_refuses():
    """T-21 (Q-7): with no symbols the RationalSOS builder refuses (a ValueError before sympy), so prove_goal(-1, ())
    has no gate error and gets the triage's FALSE; it was GATE_ERROR at family (sympy's GeneratorsNeeded)."""
    from telperion.prove import prove_goal
    r = prove_goal(sp.Integer(-1), ())
    assert ("RationalSOSEmitter", "ValueError") in r.refusals and not r.gate_errors and r.verdict == "FALSE", r


def test_first_attempt_not_row_2_speaks(monkeypatch, tmp_path):
    """T-22: the rungs' rule (pipeline docstring, step 4) with a row-2 gate after a NOT_TIED: the final is the
    NOT_TIED. Test (e) held this until O-14c left the no-symbol unit with one attempt; here the second rung is a
    planted builder that raises, on the fake world, with the first rung's Tie failing."""
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    from k4_world import BatchWorld
    from telperion import prove as prove_mod
    from telperion.kernel.pipeline import KernelPipeline, ProveUnit
    from telperion.kernel_vacuity import vacuity_outcome

    def boom(t, s, n):
        raise RuntimeError("planted")
    boom.label = "BoomEmitter"
    BatchWorld(monkeypatch, tmp_path, {"ga": {"build_rc": {(0, "tie"): 1}}})
    monkeypatch.setattr(prove_mod, "_DEFAULT_RUNGS", (prove_mod._direct_polya_rung, boom))
    u = sp.Symbol("u", nonnegative=True)
    o = KernelPipeline.prove(ProveUnit(name="ga", expression="1 + u", expr=1 + u, symbols=(u,), namespace=None,
                                       rungs=prove_mod.kernel_rungs(1 + u, (u,), name="ga")), trusted_env="/env",
                             vacuity=vacuity_outcome)
    assert [(a.status.value, a.row) for a in o.attempts] == [("NOT_TIED", "6"), ("GATE_ERROR", "2")]
    assert (o.final.status.value, o.final.row, o.final.exit_code) == ("NOT_TIED", "6", 6)


# ---------------------------------------------------------------- O-14b2: f-1, f-2, g-1, j-1
A4 = [tuple(g) for g in
      json.loads((ROOT / "tests" / "fixtures" / "k4_a4_goals.json").read_text(encoding="utf-8"))["goals"]]
PARSE_SAME = {**{f"C-{i}": (e, "u") for i, e in enumerate(
    ["(1 + u)/(u + 1) - 1/(u + 2)", "u - 1", "(u - 1)**2"], 1)}, **{f"g{k:02d}": g for k, g in enumerate(A4, 1)}}


@pytest.mark.parametrize("kind", ["nonnegative", "real"])
@pytest.mark.parametrize("case", list(PARSE_SAME))
def test_parse_goal_equals_safe_parse_expr(case, kind):
    """bb f-1: the invariant the goldens stand for, with no golden, in every job: for the controls and the 17 block
    goals, parse_goal's expression equals safe_parse_expr's (srepr), for each door's symbol kind (sonc's real)."""
    text, symbols = PARSE_SAME[case]
    names = [n.strip() for n in symbols.split(",")]
    syms = tuple(sp.Symbol(n, **{kind: True}) for n in names)
    expr, got = parse_goal(text, symbols, real=(kind == "real"))
    assert got == syms and sp.srepr(expr) == sp.srepr(parsing_mod.safe_parse_expr(text, syms))


def test_sonc_refuses_a_non_polynomial():
    """bb f-2: sonc raised PolynomialError on a rational function (the old control C-1); its door refuses it now."""
    rc, out, err = run_cli(["sonc", "--symbols=u", "--", "(1 + u)/(u + 1) - 1/(u + 2)"])
    assert (rc, out) == (10, "") and "sonc needs a polynomial" in err, (rc, err[:200])


ROOT_OF_SQUARE = "((u - 1)**2)**(1/2)"                 # sympy: Abs(u - 1)


@pytest.mark.parametrize("door", ["probe", "diagnose", "ties", "sonc"])
def test_rule_v_functions_refused_on_cli_doors(door):
    """bb g-1: a root of an even power parses to Abs(...); with powers="integer" a function in the value is refused.
    At 1669a17 these doors raised PolynomialError."""
    rc, out, err = run_cli([door, "--symbols=u", "--", ROOT_OF_SQUARE])
    assert (rc, out) == (10, "") and "Abs" in err and "(rule V)" in err, (rc, err[:200])


def test_rule_v_functions_sonc_real_abs():
    """g-1, sonc's real symbols: (x**2)**(1/2) is Abs(x) (for a nonnegative x it is x, accepted elsewhere)."""
    rc, out, err = run_cli(["sonc", "--symbols=x", "--", "(x**2)**(1/2)"])
    assert (rc, out) == (10, "") and "Abs" in err, (rc, err[:200])


def test_rule_v_functions_plain_prove_and_discharge():
    rc, out, err = run_cli(["prove", ROOT_OF_SQUARE, "--symbols", "u"])
    assert (rc, out) == (10, "") and "Abs" in err, (rc, err[:200])
    from telperion import tactic
    with pytest.raises(ExpressionRefused):
        tactic.discharge(ROOT_OF_SQUARE, "u")


def test_rule_v_functions_kernel_door(monkeypatch, tmp_path):
    """g-1 on the kernel door: still exit 10 with no Lean call; the message is the parse's (R2 refused Abs before)."""
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    from k4_world import BatchWorld
    w = BatchWorld(monkeypatch, tmp_path)
    rc, out, _err = run_cli(["prove", ROOT_OF_SQUARE, "--symbols", "u", "--kernel", "--json"])
    j = json.loads(out)
    assert rc == 10 and j["detail"].startswith("the expression:") and "Abs" in j["detail"], j
    assert w.builds == [] and w.replays == []


def test_rule_v_functions_hunt_and_nonneg_root_keep_their_answers():
    """g-1 controls: hunt answers the Abs value (powers="any"), and (x**2)**(1/2) over a nonnegative x is x."""
    rc, out, _err = run_cli(["hunt", "--symbols=u", "--iters", "5", "--restarts", "1", "--", ROOT_OF_SQUARE])
    assert (rc, out) == (0, "adversarial minimum: 0 at u = 1  [12 exact evaluations]\n")
    rc, out, _err = run_cli(["probe", "--symbols=x", "--", "(x**2)**(1/2)"])
    assert (rc, out) == (0, "certifiable: 0 <= (x) / (1)\n")


def test_cli_exit_10_returns_only_input_refused(monkeypatch):
    """bb j-1: on exit 10, _cli returns stderr only when it is the INPUT_REFUSED line."""
    S = _mcp()
    import telperion.cli as cmod

    def other_status(argv):
        import sys
        print("telperion: GATE_ERROR - planted", file=sys.stderr)
        return 10
    monkeypatch.setattr(cmod, "main", other_status)
    assert S.polya_probe("u", "u") == "exit 10"
