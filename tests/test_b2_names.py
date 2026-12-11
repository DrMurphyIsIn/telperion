"""B-2 (B2_DELTA_NOTE v0.2; bb's review c774cc76): the Lean name rule at Door A, at the door and at the root. No Lean.

PE-1n: `--namespace` and `--name` (and `name`, `aux_name` at the MCP tools and discharge v1) reached the emitted file
with no name rule outside `--kernel`. The door now refuses them with INPUT_REFUSED (exit 10 at the CLI; the status
line as MCP prove_goal's text; ExpressionRefused from discharge v1, discharge_json and MCP discharge_goal), by
`parsing.check_names`, which applies trust.names' rule as kernel/validate's validate_input does (g-3 / B2-12: the two
agree, and check_name itself refuses a trailing newline, a trailing space, a NUL and a non-ASCII letter).

g-1: the guard also stands at the root. `LeanProfile.file_shell`, the one writer of `namespace` and `end` lines on Door
A's path, applies the name rule to every element of its namespace and raises TemplateError, so a direct library call of
prove_goal with an injected namespace gets no file (a gate error at emit, which is right for a library call: s-1).
g-2: `_IDENT` is a full match, so a trailing newline no longer passes a name hole.

Rows N-* are RED before the change; rows C-* and P-* are controls and pins that pass before and after."""
from __future__ import annotations

import ast
import re
from pathlib import Path

import pytest
import sympy as sp

import telperion
from telperion import cli, lean, prove, tactic
from telperion.lean import LeanProfile, TemplateError
from telperion.parsing import ExpressionRefused, parse_goal
from telperion.trust.names import check_name

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
U = sp.Symbol("u", nonnegative=True)
STATUS = "telperion: INPUT_REFUSED"


class _Lazy:
    """parsing.check_names at first use, so that at RED each row fails by itself, not the collection."""

    def __getattr__(self, attr):
        from telperion import parsing
        return getattr(parsing, attr)


PARSING = _Lazy()

#: bad names and namespaces at the CLI's plain path; each wants exit 10 (today, by the note's prediction: 0, or 11)
BAD_CLI = {
    "ns_open_lines": ["--namespace", "A\nopen Classical\nnamespace B"],
    "ns_axiom_line": ["--namespace", "A\naxiom bad : False\nnamespace B"],
    "ns_keyword": ["--namespace", "A.open"],
    "ns_empty_component": ["--namespace", "A..B"],
    "name_trailing_newline": ["--name", "Goal\n"],
    "name_space": ["--name", "a b"],
    "name_lowercase_keyword": ["--name", "Theorem"],
    "name_dotted": ["--name", "A.B"],
}
BAD_NAMES = {"space": "a b", "trailing_newline": "Goal\n"}
BAD_NAMESPACES = {"open_lines": "A\nopen Classical\nnamespace B", "keyword": "A.open", "empty_component": "A..B"}


def _cli(capsys, argv):
    rc = cli.main(argv)
    out, err = capsys.readouterr()
    return rc, out, err


def _mcp():
    pytest.importorskip("mcp")
    from telperion import mcp_server
    return mcp_server


# ---------------------------------------------------------------- C-0: the code under test is this worktree's
def test_C0_imports_this_worktree():
    assert Path(telperion.__file__).resolve().is_relative_to(SRC.resolve()), telperion.__file__


# ---------------------------------------------------------------- N-1, N-2: the CLI door (plain and --json)
@pytest.mark.parametrize("case", list(BAD_CLI))
def test_N1_cli_plain_refuses_bad_names(case, capsys):
    rc, out, err = _cli(capsys, ["prove", "u + 1", "--symbols", "u", *BAD_CLI[case]])
    assert rc == 10, (rc, err[-300:])
    assert out == ""
    assert err.startswith(STATUS)
    assert ("the namespace:" if case.startswith("ns_") else "the theorem name:") in err


@pytest.mark.parametrize("case", list(BAD_NAMES))
def test_N2_cli_json_refuses_bad_names(case, capsys):
    rc, out, err = _cli(capsys, ["prove", "u + 1", "--symbols", "u", "--name", BAD_NAMES[case], "--json"])
    assert rc == 10, (rc, out[-300:])
    assert out == ""
    assert err.startswith(STATUS) and "the theorem name:" in err


# ---------------------------------------------------------------- N-3, N-4: the MCP tools [mcp]
@pytest.mark.parametrize("case", list(BAD_NAMES))
def test_N3_mcp_prove_goal_refuses_bad_names(case, monkeypatch):
    S = _mcp()

    def reached(*a, **kw):
        raise AssertionError("prove_goal was reached")
    monkeypatch.setattr(prove, "prove_goal", reached)
    text = S.prove_goal("u + 1", "u", name=BAD_NAMES[case])
    assert text.startswith(STATUS) and "the theorem name:" in text, text[:300]


@pytest.mark.parametrize("case", list(BAD_NAMES))
def test_N4_mcp_discharge_goal_refuses_bad_names(case, monkeypatch):
    S = _mcp()

    def reached(*a, **kw):
        raise AssertionError("prove_goal was reached")
    monkeypatch.setattr(tactic, "prove_goal", reached)
    with pytest.raises(ExpressionRefused, match="the theorem name:"):
        S.discharge_goal("u + 1", "u", aux_name=BAD_NAMES[case])


# ---------------------------------------------------------------- N-5: discharge v1 and discharge_json
@pytest.mark.parametrize("case", list(BAD_NAMES))
def test_N5_discharge_v1_refuses_bad_names(case, monkeypatch):
    def reached(*a, **kw):
        raise AssertionError("prove_goal was reached")
    monkeypatch.setattr(tactic, "prove_goal", reached)
    with pytest.raises(ExpressionRefused, match="the theorem name:"):
        tactic.discharge("u + 1", "u", aux_name=BAD_NAMES[case])


def test_N5_discharge_json_refuses_a_bad_name(monkeypatch):
    import json

    def reached(*a, **kw):
        raise AssertionError("prove_goal was reached")
    monkeypatch.setattr(tactic, "prove_goal", reached)
    with pytest.raises(ExpressionRefused, match="the theorem name:"):
        tactic.discharge_json(json.dumps({"target": "u + 1", "symbols": "u", "aux_name": "a b"}))


# ---------------------------------------------------------------- N-6: the root (g-1)
@pytest.mark.parametrize("case", list(BAD_NAMESPACES))
def test_N6_library_prove_goal_writes_no_file_for_a_bad_namespace(case):
    res = prove.prove_goal(1 + U, (U,), name="Goal", namespace=(BAD_NAMESPACES[case],))
    assert not res.proved and res.lean is None, (res.verdict, (res.lean or "")[:200])
    assert res.verdict == "GATE_ERROR"
    assert any(stage == "emit" and ty == "TemplateError" for _r, stage, ty, _m in res.gate_errors), res.gate_errors


@pytest.mark.parametrize("case", list(BAD_NAMESPACES))
def test_N6_file_shell_refuses_a_bad_namespace(case):
    with pytest.raises(TemplateError, match="namespace"):
        LeanProfile(namespace=(BAD_NAMESPACES[case],)).file_shell("/- telperion h -/", "theorem t : True := trivial")


# ---------------------------------------------------------------- N-8: _IDENT is a full match (g-2)
def test_N8_name_hole_refuses_a_trailing_newline():
    with pytest.raises(TemplateError):
        lean._validate_fill("name", "goal\n")


def test_C8_name_hole_still_takes_what_it_took():
    """Control: B-2 does not switch the holes to trust.names' rule (B-2b measures first): a dot, an apostrophe and a
    leading underscore still pass a name hole."""
    for v in ("goal_2", "a.b", "goal'", "_aux"):
        lean._validate_fill("name", v)


# ---------------------------------------------------------------- P-9: check_name itself (g-3), pins
@pytest.mark.parametrize("bad", ["goal\n", "goal ", "go\x00al", "gö", "α"])
def test_P9_check_name_refuses(bad):
    with pytest.raises(ValueError):
        check_name(bad)


def test_P9c_check_name_accepts():
    assert check_name("goal_2") == ("goal_2",) and check_name("My.Proof") == ("My", "Proof")


# ---------------------------------------------------------------- N-10: the door's rule agrees with the kernel door's
AGREE = ["u", "x", "a1_b", "U2", "v) (h : False", "1u", "_u", "u.v", "theorem", "sorry", "__X__", "u\nh", "", "u v",
         "α", "x'", "True", "False", "None", "Prop", "this", "_root_", "Theorem", "Goal\n", "A.B", "Goal", "ga"]


def test_N10_check_names_agrees_with_validate_input():
    from telperion.kernel.validate import validate_input
    diff = set()
    for n in AGREE:
        try:
            PARSING.check_names(n)
            ours = True
        except ExpressionRefused:
            ours = False
        try:
            validate_input(n, [], None)
            theirs = True
        except ValueError:
            theirs = False
        if ours != theirs:
            diff.add(n)
    assert diff == set(), sorted(diff)


# ---------------------------------------------------------------- N-11: the source (g-1)
DOOR_A_PATH = ("prove.py", "emit.py", "emit_sos.py", "emit_rational_sos.py", "workflow.py", "provenance.py", "lean.py",
               "lint.py", "certify.py")
_NS_WRITE = re.compile(r"""(namespace|end) \{""")


def test_P11_on_door_a_path_only_file_shell_writes_namespace_lines():
    """Pin: on Door A's path the only writers of a `namespace`/`end` line from a variable are lean.py's two lines
    inside LeanProfile.file_shell."""
    hits = []
    for name in DOOR_A_PATH:
        for i, line in enumerate((SRC / name).read_text(encoding="utf-8").splitlines(), 1):
            if _NS_WRITE.search(line) and not line.lstrip().startswith("#"):
                hits.append((name, line.strip()))
    assert sorted(h[1] for h in hits) == ['parts.append(f"end {ns}")', 'parts.append(f"namespace {ns}")'], hits
    tree = ast.parse((SRC / "lean.py").read_text(encoding="utf-8"))
    owners = {f.name for c in ast.walk(tree) if isinstance(c, ast.ClassDef)
              for f in c.body if isinstance(f, ast.FunctionDef)
              and any(isinstance(s, ast.Constant) and isinstance(s.value, str) and s.value.startswith(("namespace ", "end "))
                      for s in ast.walk(f))}
    assert owners == {"file_shell"}, owners


def test_N11_file_shell_applies_the_name_rule():
    tree = ast.parse((SRC / "lean.py").read_text(encoding="utf-8"))
    shell = next(f for c in ast.walk(tree) if isinstance(c, ast.ClassDef) and c.name == "LeanProfile"
                 for f in c.body if isinstance(f, ast.FunctionDef) and f.name == "file_shell")
    calls = {getattr(n.func, "id", getattr(n.func, "attr", None)) for n in ast.walk(shell) if isinstance(n, ast.Call)}
    assert "check_name" in calls, sorted(c for c in calls if c)


# ---------------------------------------------------------------- C-12: every literal namespace in the repository passes
def test_C12_every_literal_profile_namespace_passes_the_rule():
    """Control for g-1: the root guard refuses none of the namespaces written as literals in src/, examples/ and
    tests/ (dynamic ones are measured by the full suite at GREEN)."""
    seen, bad = 0, []
    for top in ("src", "examples", "tests"):
        for path in sorted((ROOT / top).rglob("*.py")):
            try:
                tree = ast.parse(path.read_text(encoding="utf-8"))
            except (SyntaxError, UnicodeDecodeError):
                continue
            for n in ast.walk(tree):
                if not (isinstance(n, ast.Call) and getattr(n.func, "id", getattr(n.func, "attr", "")) == "LeanProfile"):
                    continue
                for kw in n.keywords:
                    if kw.arg == "namespace" and isinstance(kw.value, ast.Tuple):
                        for el in kw.value.elts:
                            if isinstance(el, ast.Constant) and isinstance(el.value, str):
                                seen += 1
                                try:
                                    check_name(el.value)
                                except ValueError:
                                    bad.append((str(path.relative_to(ROOT)), el.value))
    assert seen > 0 and bad == [], (seen, bad)


# ---------------------------------------------------------------- controls at the door
def test_C1_cli_legal_dotted_namespace_unchanged(capsys):
    rc, out, _err = _cli(capsys, ["prove", "u + 1", "--symbols", "u", "--namespace", "My.Proof"])
    expr, syms = parse_goal("u + 1", "u")
    want = prove.prove_goal(expr, syms, name="Goal", namespace=("My", "Proof"), trials=400).lean
    assert rc == 0 and out == want + "\n"
    assert "namespace My\nnamespace Proof\n" in out


def test_C2_cli_legal_name_passes(capsys):
    rc, out, _err = _cli(capsys, ["prove", "u + 1", "--symbols", "u", "--name", "goal_2"])
    assert rc == 0 and "theorem goal_2 " in out


def test_C3_library_prove_goal_legal_namespace_proves():
    res = prove.prove_goal(1 + U, (U,), name="Goal", namespace=("My", "Proof"))
    assert res.proved and "namespace My\nnamespace Proof\n" in res.lean


def test_P7_library_bad_name_is_a_gate_error_there():
    """s-1, a pin: a library call with a bad name gets no file and a gate error at emit (before and after B-2); the
    doors refuse it earlier as INPUT_REFUSED."""
    res = prove.prove_goal(1 + U, (U,), name="a b")
    assert not res.proved and res.verdict == "GATE_ERROR"
    assert any(stage == "emit" for _r, stage, _t, _m in res.gate_errors)
