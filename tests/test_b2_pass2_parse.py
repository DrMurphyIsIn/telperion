"""B-2 pass 2 (B2_PASS2_DELTA_NOTE v0.1 eda92df3; bb's ruling 43852166 and his review 1100cbc5): four refusals the
expression doors share. No Lean; the --kernel rows and the MCP prove_kernel worker's request run on k4_world's fake.

- TR-5: a declared symbol named like a name sympy's parser writes into the code it generates (Integer, Float, ...;
  the seventeen read from the pinned sympy 1.14.0's sympy/parsing/sympy_parser.py) takes over the parser's own calls.
- TR-6, TR-12: `//` passes the token filter and rule S and is folded as a floor division.
- TR-18: the token filter's digit and space classes are Unicode; the filter and Python's parser then disagree.
- RV-11: a name the module check (kernel/validate's lists) would refuse passes the name rule and ends as GATE_ERROR at
  validate ("a Telperion bug"), or as a binder in Door A's file.

RED first: each row MEASURES today's outcome and prints it as a `MEASURED` line, then asserts what is wanted. The bad
inputs are built from pieces, so test_k4_0c_bounds' scan of string constants in tests/ does not take them up."""
from __future__ import annotations

import ast
import json
import re
from pathlib import Path

import pytest
import sympy as sp

from telperion import cli, tactic
from telperion import prove as prove_mod
from telperion.kernel.render_ref import render_stmt
from telperion.parsing import ExpressionRefused, check_size, check_symbols, parse_goal
from telperion.trust.names import check_name

from k4_world import BatchWorld, gev

ROOT = Path(__file__).resolve().parents[1]
STATUS = "telperion: INPUT_REFUSED"
#: bb Q-1: all seventeen names the pinned parser's transformations can inject (B2_PASS2_DELTA_NOTE 1.1)
PARSER_NAMES = ("Integer", "Float", "Rational", "I", "Symbol", "Function", "Lambda", "factorial", "factorial2",
                "Number", "Eq", "Add", "Mul", "Pow", "Or", "And", "Not")
#: RV-11's sample of names kernel/validate's module check refuses and trust.names' rule passes today
DENY_SAMPLE = ("seal", "meta", "alias", "native", "simproc", "polyrith", "register_x", "declare_y")
SLASH2 = "/" + "/"


def FW(d: str) -> str:
    """The full-width digit d (U+FF10 + d), built at run time."""
    return chr(0xFF10 + int(d))


@pytest.fixture(autouse=True)
def _env(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")


@pytest.fixture
def world(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


def _show(capsys, row, measured):
    with capsys.disabled():
        print(f"\nMEASURED {row}: {measured}")


def _parse(text, symbols):
    """Today's outcome at the shared parse step, and R2's statement for the parsed value (bb b)."""
    try:
        expr, syms = parse_goal(text, symbols)
    except ExpressionRefused as exc:
        return {"parse": "refused", "msg": str(exc)[:200]}
    out = {"parse": "value", "value": str(expr)}
    try:
        out["rendered"] = render_stmt(expr, syms).prop
    except Exception as exc:                            # noqa: BLE001 -- measured, not judged
        out["rendered"] = f"{type(exc).__name__}: {exc}"[:200]
    return out


def _cli(capsys, argv):
    try:
        rc = cli.main(argv)
    except Exception as exc:                            # noqa: BLE001
        capsys.readouterr()
        return {"raised": f"{type(exc).__name__}: {exc}"[:200]}
    o = capsys.readouterr()
    last = o.err.rstrip("\n").splitlines()[-1] if o.err.strip() else ""
    return {"rc": rc, "stdout_bytes": len(o.out), "stderr_last": last[:200], "_out": o.out}


def _kernel(capsys, text, symbols, world):
    got = _cli(capsys, ["prove", text, "--symbols", symbols, "--name", "ga", "--kernel", "--json"])
    if "raised" in got:
        return got
    j = json.loads(got["_out"]) if got["_out"].strip() else {}
    return {"rc": got["rc"], "verdict": j.get("verdict"), "detail": str(j.get("detail", ""))[:200],
            "statement": (j.get("kernel") or {}).get("statement_text"), "builds": len(world.builds)}


def _worker(text, symbols, world):
    """The MCP prove_kernel worker's request, in-process (mcp_kernel.worker_main's one call)."""
    from telperion.mcp_kernel import MCP_LIMITS
    try:
        j = cli.kernel_prove_json(text, symbols, "ga", limits=MCP_LIMITS, lock=None)
    except Exception as exc:                            # noqa: BLE001
        return {"raised": f"{type(exc).__name__}: {exc}"[:200]}
    return {"verdict": j.get("verdict"), "detail": str(j.get("detail", ""))[:200],
            "statement": (j.get("kernel") or {}).get("statement_text"), "builds": len(world.builds)}


def _symbols_refusal(msg: str) -> bool:
    return msg.startswith("the symbols:") and "sympy's parser" in msg


# ---------------------------------------------------------------- P2-1: TR-5, bb's two inputs, with R2's text (bb b)
TR5 = {"Integer": ("0/0 - 1" + "/1", "Integer"), "Float": ("0.0/0.0 - 1.0" + "/1.0", "Float")}


@pytest.mark.parametrize("case", list(TR5))
def test_P2_1_parser_name_symbol_is_refused(case, capsys):
    m = _parse(*TR5[case])
    _show(capsys, f"P2-1 {case}", {k: v for k, v in m.items()})
    assert m["parse"] == "refused" and _symbols_refusal(m["msg"]), m


@pytest.mark.parametrize("name", PARSER_NAMES)
def test_P2_1a_each_parser_name_refused_at_the_parse(name, capsys):
    m = _parse(name + " + 1", name)
    _show(capsys, f"P2-1a {name}", m)
    assert m["parse"] == "refused" and _symbols_refusal(m["msg"]), m


@pytest.mark.parametrize("door", ["prove", "prove_json", "mcp_prove_goal", "discharge_v1"])
@pytest.mark.parametrize("name", ["Integer", "Symbol"])
def test_P2_1b_doors_refuse_a_parser_name(name, door, capsys):
    text = name + " + 1"
    if door == "prove":
        m = _cli(capsys, ["prove", text, "--symbols", name])
    elif door == "prove_json":
        m = _cli(capsys, ["prove", text, "--symbols", name, "--json"])
    elif door == "mcp_prove_goal":
        pytest.importorskip("mcp")
        from telperion import mcp_server as S
        t = S.prove_goal(text, name)
        m = {"text_head": t[:200]}
    else:
        try:
            r = tactic.discharge(text, name)
            m = {"returned": {k: r.get(k) for k in ("verdict", "proved")}}
        except Exception as exc:                        # noqa: BLE001
            m = {"raised": f"{type(exc).__name__}: {exc}"[:200]}
    _show(capsys, f"P2-1b {name} {door}", {k: v for k, v in m.items() if k != "_out"})
    if door in ("prove", "prove_json"):
        assert m.get("rc") == 10 and m.get("stdout_bytes") == 0 and "the symbols:" in m.get("stderr_last", ""), m
    elif door == "mcp_prove_goal":
        assert m["text_head"].startswith(STATUS) and "the symbols:" in m["text_head"], m
    else:
        assert m.get("raised", "").startswith("ExpressionRefused: the symbols:"), m


def test_P2_1k_kernel_door_refuses_a_parser_name(world, capsys):
    """bb a: the kernel door, where a "checked" would come out: prove --kernel on the fake."""
    m = _kernel(capsys, "Float + 1", "Float", world)
    _show(capsys, "P2-1k Float prove --kernel (fake)", m)
    assert m.get("rc") == 10 and m.get("verdict") == "INPUT_REFUSED" and "the symbols:" in m.get("detail", ""), m


def test_P2_1w_mcp_worker_request_refuses_a_parser_name(world, capsys):
    """bb a: the MCP prove_kernel worker's request, on the fake."""
    m = _worker("0/0 - 1" + "/1", "Integer", world)
    _show(capsys, "P2-1w Integer prove_kernel worker request (fake)", m)
    assert m.get("verdict") == "INPUT_REFUSED" and "the symbols:" in m.get("detail", ""), m


# ---------------------------------------------------------------- P2-2: the list is the parser's (a pin)
def test_P2_2_generated_call_names_are_on_the_list(capsys):
    from sympy.parsing.sympy_parser import standard_transformations, stringify_expr

    from test_k4_0c_bounds import _control_set
    found: set = set()
    for text in _control_set():
        names = set(re.findall(r"[A-Za-z_]\w*", text))
        code = stringify_expr(text.replace("^", "**"), {n: sp.Symbol(n) for n in names}, {}, standard_transformations)
        for n in ast.walk(ast.parse(code, mode="eval")):
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id not in names:
                found.add(n.func.id)
    _show(capsys, "P2-2 called names in the generated code of the control set", sorted(found))
    from telperion import parsing
    listed = set(getattr(parsing, "SYMPY_PARSER_NAMES", ()))
    assert listed == set(PARSER_NAMES) and found <= listed, (sorted(found), sorted(listed))


# ---------------------------------------------------------------- P2-3, P2-4: `//` (TR-6, TR-12), with R2's text (bb b)
FLOOR = {"1/3 - 1//2": "1/3 - 1" + SLASH2 + "2", "7//2 + u": "7" + SLASH2 + "2 + u", "u**(7//2)": "u**(7" + SLASH2 + "2)"}


@pytest.mark.parametrize("case", list(FLOOR))
def test_P2_3_floor_division_refused(case, capsys):
    m = _parse(FLOOR[case], "u")
    _show(capsys, f"P2-3 {case}", m)
    assert m["parse"] == "refused" and m["msg"].startswith("the expression:") and SLASH2 in m["msg"], m


def test_P2_4_rule_s_does_not_size_a_floor_division(capsys):
    try:
        m = {"bits": check_size("1" + SLASH2 + "2")}
    except ValueError as exc:
        m = {"refused": f"{type(exc).__name__}: {exc}"[:200]}
    _show(capsys, "P2-4 check_size('1//2')", m)
    assert "does not cover" in m.get("refused", ""), m


# ---------------------------------------------------------------- P2-5: the filter ASCII only (TR-18)
ASCII = {"fullwidth_digit_after_name": "u" + FW("3") + " + 1", "em_space": "u" + " " + "+ 1",
         "arabic_indic_digit": "u + " + "٣"}


@pytest.mark.parametrize("case", list(ASCII))
def test_P2_5_non_ascii_refused_at_the_filter(case, capsys):
    m = _parse(ASCII[case], "u")
    _show(capsys, f"P2-5 {case}", m)
    assert m["parse"] == "refused" and "illegal character" in m["msg"], m


def test_P2_5b_fullwidth_digit_at_plain_prove(capsys):
    m = _cli(capsys, ["prove", ASCII["fullwidth_digit_after_name"], "--symbols", "u"])
    _show(capsys, "P2-5b fullwidth digit plain prove", {k: v for k, v in m.items() if k != "_out"})
    assert m.get("rc") == 10 and "illegal character" in m.get("stderr_last", ""), m


def test_P2_5k_fullwidth_digit_at_the_kernel_door(world, capsys):
    m = _kernel(capsys, ASCII["fullwidth_digit_after_name"], "u", world)
    _show(capsys, "P2-5k fullwidth digit prove --kernel (fake)", m)
    assert m.get("rc") == 10 and "illegal character" in m.get("detail", ""), m


# ---------------------------------------------------------------- P2-6, P2-7: names the module check would catch (RV-11)
@pytest.mark.parametrize("name", DENY_SAMPLE)
def test_P2_6_deny_name_symbol_plain_prove(name, capsys):
    m = _cli(capsys, ["prove", name + " + 1", "--symbols", name])
    m["binder_in_file"] = f"({name} : ℝ)" in m.get("_out", "")
    _show(capsys, f"P2-6 {name} plain prove", {k: v for k, v in m.items() if k != "_out"})
    assert m.get("rc") == 10 and "the symbols:" in m.get("stderr_last", ""), m


@pytest.mark.parametrize("name", DENY_SAMPLE)
def test_P2_6k_deny_name_symbol_kernel_door(name, world, capsys):
    m = _kernel(capsys, name + " + 1", name, world)
    _show(capsys, f"P2-6k {name} prove --kernel (fake)", m)
    assert m.get("rc") == 10 and m.get("verdict") == "INPUT_REFUSED" and "the symbols:" in m.get("detail", ""), m


def test_P2_6w_deny_name_mcp_worker_request(world, capsys):
    m = _worker("seal + 1", "seal", world)
    _show(capsys, "P2-6w seal prove_kernel worker request (fake)", m)
    assert m.get("verdict") == "INPUT_REFUSED" and "the symbols:" in m.get("detail", ""), m


def test_P2_7_deny_lowercase_theorem_name(capsys):
    m = _cli(capsys, ["prove", "u + 1", "--symbols", "u", "--name", "Meta"])
    m["theorem_meta_in_file"] = "theorem meta " in m.get("_out", "")
    _show(capsys, "P2-7 --name Meta plain prove", {k: v for k, v in m.items() if k != "_out"})
    assert m.get("rc") == 10 and "the theorem name:" in m.get("stderr_last", ""), m


# ---------------------------------------------------------------- P2-8: the one list (bb Q-2), pins
def test_P2_8a_validate_reexports_the_trust_lists(capsys):
    try:
        from telperion.trust import lean_tokens as LT
        from telperion.kernel import validate as V
        m = {"same": (V.COMMAND_KEYWORDS is LT.COMMAND_KEYWORDS, V.K1A_TOKENS is LT.K1A_TOKENS,
                      V.COMMAND_PREFIXES is LT.COMMAND_PREFIXES)}
    except ImportError as exc:
        m = {"raised": f"{type(exc).__name__}: {exc}"[:200]}
    _show(capsys, "P2-8a the trust module and validate's names", m)
    assert m.get("same") == (True, True, True), m


def test_P2_8b_check_name_refuses_every_listed_token(capsys):
    from telperion.kernel.validate import COMMAND_KEYWORDS, COMMAND_PREFIXES, K1A_TOKENS
    accepted = []
    for t in (*COMMAND_KEYWORDS, *K1A_TOKENS, *(p + "x" for p in COMMAND_PREFIXES)):
        try:
            check_name(t)
            accepted.append(t)
        except ValueError:
            pass
    _show(capsys, "P2-8b listed tokens check_name accepts today", accepted)
    assert accepted == [], accepted


# ---------------------------------------------------------------- P2-9: the two rules, differences by name (bb Q-5)
def test_P2_9_symbol_rule_and_validate_input_differ_by_name(capsys):
    from telperion.kernel.validate import validate_input
    diff = set()
    for n in (*PARSER_NAMES, *DENY_SAMPLE, "True", "False", "None", "u", "integer"):
        try:
            check_symbols([n])
            ours = True
        except ExpressionRefused:
            ours = False
        try:
            validate_input("goal", [n], None)
            theirs = True
        except ValueError:
            theirs = False
        if ours != theirs:
            diff.add(n)
    _show(capsys, "P2-9 names on which the two rules differ today", sorted(diff))
    assert diff == {"True", "False", "None", *PARSER_NAMES}, sorted(diff)


# ---------------------------------------------------------------- controls (pass before and after)
def test_C_P2_10_literal_namespaces_pass_the_wider_rule(capsys):
    """bb Q-3: B-2's control C-12 again, under the wider rule (check_name and kernel/validate's lists)."""
    from telperion.kernel.validate import COMMAND_KEYWORDS, COMMAND_PREFIXES, K1A_TOKENS
    deny = set(COMMAND_KEYWORDS) | set(K1A_TOKENS)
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
                                parts = el.value.split(".")
                                try:
                                    check_name(el.value)
                                    if any(p in deny or p.startswith(COMMAND_PREFIXES) for p in (el.value, *parts)):
                                        bad.append(el.value)
                                except ValueError:
                                    bad.append(el.value)
    _show(capsys, "C-P2-10 literal namespaces checked", {"seen": seen, "refused": bad})
    assert seen > 0 and bad == [], (seen, bad)


@pytest.mark.parametrize("text,symbols", [("u + 1", "u"), ("integer + 1", "integer"), ("1/2 + u", "u"), ("u/2", "u"),
                                          ("u + 3", "u")])
def test_C_P2_accepted(text, symbols, capsys):
    m = _parse(text, symbols)
    _show(capsys, f"C-P2 accepted {text!r} [{symbols}]", m)
    assert m["parse"] == "value", m


def test_C_P2_ascii_undeclared_name_still_unknown(capsys):
    m = _parse("u3 + 1", "u")
    _show(capsys, "C-P2 'u3 + 1' [u]", m)
    assert m["parse"] == "refused" and "unknown name" in m["msg"], m


def test_C_P2_kernel_fake_accepts_a_plain_goal(world, capsys):
    m = _kernel(capsys, "u + 1", "u", world)
    _show(capsys, "C-P2 'u + 1' prove --kernel (fake)", m)
    assert m.get("verdict") not in (None, "INPUT_REFUSED"), m
