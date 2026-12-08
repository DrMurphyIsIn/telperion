"""K-4 K4-0c: rule S, one size estimate over the parsed expression before sympy evaluates it (K4_0c_NOTE v0.3 6d814da0;
bb's reviews 4e1c3ea7 and cf10041e, h-1..h-4), with no Lean.

parse_goal now sizes the token-filtered text on Python's own parse tree (ast.parse, which does not evaluate), walked
with an explicit stack, before sympy sees it:
- a plain-digit int literal: its bit length; a digits.digits decimal: 4 bits per character; a name: 2 bits;
- unary + and -: the operand's; + and -: the SUM plus 1 (h-1: a bound on a rational's size); *, / and //: the sum;
- ** with an integer literal or a decimal literal exponent e (h-4: e rounded up): bits(base) x max(1, |e|);
- ** with any other exponent: bits(base) x 2^bits(exponent), refused at once above 20 bits of exponent;
- any node above CONST_BITS_MAX = 1,000,000 bits is refused; so is any node or literal form outside these rows (g-4:
  hex, binary, octal, exponent, underscore and complex literals, which the token filter admits as a number followed by a
  declared name; calls, comparisons, `not`, tuples).
If ast.parse itself fails, that failure is refused in parse_goal's try (h-2): nothing reaches sympy unsized.
S is an upper estimate argued to be safe, not a proof about sympy; K4-4's deadline is the backstop. The sympy parse is a
double here wherever a refusal is expected, so no test depends on timing (bb's g-1 nest did not return within 15 s).
Only Telperion's own words are pinned where Python's tokenizer or parser words a message (g-3: CI runs 3.11 and 3.14;
these probes ran on 3.14.6)."""
from __future__ import annotations

import ast
import hashlib
import json
import re
import tokenize
from collections import Counter
from pathlib import Path

import pytest
import sympy as sp
from sympy.parsing.sympy_parser import standard_transformations, stringify_expr

from telperion import cli
from telperion import parsing as parsing_mod
from telperion import prove as prove_mod
from telperion.parsing import ExpressionRefused, parse_goal

from k4_world import BatchWorld, gev

SIZE = "the expression: too large to evaluate, by an upper estimate of more than 1000000 bits (K4-0c): "
FORM = "the expression: a form the size estimate does not cover (K4-0c): "
ROOT = Path(__file__).resolve().parents[1]
A4 = Path(__file__).parent / "fixtures" / "k4_a4_goals.json"
A4_MD5 = "20d53af63dc987218e5d487129187ea7"


@pytest.fixture
def no_sympy(monkeypatch):
    """sympy's parse_expr as a double that records each call (and raises): a refused case must not reach it."""
    reached: list = []

    def double(text, *a, **kw):
        reached.append(text)
        raise LookupError("the sympy parse was reached")
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", double)
    return reached


def _refused(text, symbols):
    with pytest.raises(ExpressionRefused) as e:
        parse_goal(text, symbols)
    return str(e.value)


# ---------------------------------------------------------------- refused, before sympy
REFUSE = {"nine_tower": "9**9**9", "tower_2": "2**2**2**2**2**2", "big_exponent": "(2**10000)**10000",
          "nest_0u": "((((((0*u + 2)**64)**64)**64)**64)**64)**64",
          "nest_plain": "((((((2)**64)**64)**64)**64)**64)**64",
          "cancel_exponent": "(u - u + 2)**(u - u + 10**9)", "sym_power": "(u + 1)**1000000",
          "chain_6": "u**u**u**u**u**u"}


@pytest.mark.parametrize("case", list(REFUSE))
def test_s_refuses_before_sympy(case, no_sympy):
    msg = _refused(REFUSE[case], "u")
    assert msg.startswith(SIZE), msg[:160]
    assert no_sympy == []


# ---------------------------------------------------------------- accepted, as today
ACCEPT = {"u_pow_u": "u**u", "half_power": "u**(1/2)", "float_power": "u**2.0", "u64": "u**64", "u100": "u**100 + 1",
          "u1_1000": "(u + 1)**1000", "nest_3": "((2**64)**64)**64", "minus_65": "u**-65",
          "decimal_exponent": "u**12345.6"}


@pytest.mark.parametrize("case", list(ACCEPT))
def test_s_accepts(case):
    """Rule S accepts these. O-14b: rule V, after the parse, refuses a non-integer exponent on the prove doors by
    default (u**u, u**(1/2), u**2.0, u**12345.6); this test holds rule S alone, so it parses with powers="any"."""
    expr, _syms = parse_goal(ACCEPT[case], "u", powers="any")
    assert isinstance(expr, sp.Basic)


# ---------------------------------------------------------------- g-4 and h-3: every number form the filter admits
FORMS = {"plain_int": ("123456789012345678901234567890", "u", None),
         "plain_decimal": ("3.14159", "u", None),
         "hex": ("0x10", "x10", FORM), "binary": ("0b1", "b1", FORM), "octal": ("0o7", "o7", FORM),
         "exponent": ("1e5", "e5", FORM), "complex": ("2j", "j", FORM),
         # K4-5c: `_000` is refused as a symbol name (a leading underscore) before rule S is reached; rule S's own
         # refusal of the form is held by the direct check_size call in the test
         "underscore": ("1_000", "_000", "the symbols: "),
         "unicode_digit": ("٣", "u", "the expression")}


@pytest.mark.parametrize("case", list(FORMS))
def test_s_number_forms(case, monkeypatch):
    text, symbols, want = FORMS[case]
    if want is None:
        expr, _syms = parse_goal(text, symbols)
        assert isinstance(expr, sp.Basic)
        return
    reached: list = []

    def double(t, *a, **kw):
        reached.append(t)
        raise LookupError("the sympy parse was reached")
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", double)
    msg = _refused(text, symbols)
    assert msg.startswith(want), msg[:160]
    assert reached == []
    if case == "underscore":                            # K4-5c: the form at rule S itself
        with pytest.raises(ValueError) as e:
            parsing_mod.check_size(text, parsing_mod.CONST_BITS_MAX, parsing_mod.EXP_BITS_MAX)
        assert ("the expression: " + str(e.value)).startswith(FORM), str(e.value)[:160]


UNKNOWN = {"call": ("sqrt(u)", "sqrt,u"), "not_keyword": ("not u", "not,u"), "compare": ("u is not u", "is,not,u"),
           "empty_tuple": ("()", "u")}


@pytest.mark.parametrize("case", list(UNKNOWN))
def test_s_refuses_unknown_nodes(case, no_sympy):
    msg = _refused(*UNKNOWN[case])
    assert msg.startswith(FORM), msg[:160]
    assert no_sympy == []


# ---------------------------------------------------------------- the three prove doors
@pytest.fixture
def world(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


@pytest.mark.parametrize("door", ["one_goal", "goals", "plain"])
def test_s_refusal_through_the_doors(door, world, monkeypatch, tmp_path, capsys):
    real = parsing_mod.sp.parse_expr
    reached: list = []

    def double(text, *a, **kw):                          # only the tower is guarded; the other goals parse
        if "9**9**9" in text or "9**(9**9)" in text:
            reached.append(text)
            raise LookupError("the sympy parse was reached")
        return real(text, *a, **kw)
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", double)
    if door == "one_goal":
        rc = cli.main(["prove", "9**9**9", "--symbols", "u", "--name", "ga", "--kernel", "--json"])
        j = json.loads(capsys.readouterr().out)
        assert rc == 10 and j["verdict"] == "INPUT_REFUSED" and j["detail"].startswith(SIZE)
    elif door == "goals":
        f = tmp_path / "goals.jsonl"
        f.write_text("".join(json.dumps({"expression": e, "symbols": "u", "name": n}) + "\n"
                             for n, e in (("ga", "1 + u"), ("gb", "9**9**9"), ("gc", "1 + u"))), encoding="utf-8")
        rc = cli.main(["prove", "--kernel", "--goals", str(f), "--json"])
        lines = [json.loads(x) for x in capsys.readouterr().out.splitlines()]
        assert [j["verdict"] for j in lines] == ["KERNEL_CHECKED", "INPUT_REFUSED", "KERNEL_CHECKED"] and rc == 10
        assert lines[1]["detail"].startswith(SIZE)
    else:
        rc = cli.main(["prove", "9**9**9", "--symbols", "u"])
        o = capsys.readouterr()
        assert rc == 10 and o.out == "" and SIZE.rstrip(": ") in o.err
    assert reached == []


# ---------------------------------------------------------------- g-2: no estimate depends on the recursion limit
def test_s_walk_has_no_recursion_limit():
    """A 100,000-deep left-nested sum 1 + 1 + ..., built as a tree (not parsed): the explicit-stack walk returns its
    estimate, 1 + 2 * 100000 bits by the + row (the sum plus 1), with no RecursionError. Each literal points at the
    source text "1", so its plain-digit form is read as in a parsed tree."""
    def one():
        return ast.Constant(1, lineno=1, col_offset=0, end_lineno=1, end_col_offset=1)
    node = one()
    for _ in range(100_000):
        node = ast.BinOp(node, ast.Add(), one())
    assert parsing_mod._estimate(node, "1") == 1 + 2 * 100_000


# ---------------------------------------------------------------- the control (bb Q-3, Q-5) and g-5
_OK_NODES = (ast.Expression, ast.BinOp, ast.UnaryOp, ast.Name, ast.Constant, ast.Load, ast.Add, ast.Sub, ast.Mult,
             ast.Div, ast.FloorDiv, ast.Pow, ast.UAdd, ast.USub)


def _control_set() -> dict:
    """{text: symbols}: the 17 A-4 goals and every string constant in tests/ (but this file) and examples/ (Python and
    JSON) that passes the token filter with its own names as symbols, holds an operator, and parses to a tree of the
    table's nodes and plain number forms only."""
    cands: dict = {g: s for g, s in json.loads(A4.read_text(encoding="utf-8"))["goals"]}
    for d in ("tests", "examples"):
        for f in sorted((ROOT / d).rglob("*.py")):
            if f.name == Path(__file__).name:
                continue
            for n in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
                if isinstance(n, ast.Constant) and isinstance(n.value, str):
                    cands.setdefault(n.value, None)
    for f in sorted((ROOT / "examples").rglob("*.json")):
        stack = [json.loads(f.read_text(encoding="utf-8"))]
        while stack:
            x = stack.pop()
            if isinstance(x, str):
                cands.setdefault(x, None)
            elif isinstance(x, (list, dict)):
                stack.extend(x.values() if isinstance(x, dict) else x)
    out = {}
    for t, syms in cands.items():
        t2 = t.strip()
        names = sorted(set(re.findall(r"[A-Za-z_]\w*", t2)))
        if not t2 or len(t2) > 20000 or not re.search(r"[-+*/^()]", t2):
            continue
        try:
            parsing_mod._check_tokens(t2, [sp.Symbol(n) for n in names])
            tree = ast.parse(t2.replace("^", "**"), mode="eval")
        except (ValueError, SyntaxError, RecursionError, MemoryError):
            continue
        src = t2.replace("^", "**")
        plain = all(not isinstance(n, ast.Constant) or (type(n.value) in (int, float) and re.fullmatch(
            r"[0-9]+(\.[0-9]+)?", ast.get_source_segment(src, n) or "")) for n in ast.walk(tree))
        if plain and all(isinstance(n, _OK_NODES) for n in ast.walk(tree)):
            out[t2] = syms if syms else ",".join(names or ["u"])
    return out


def test_control_expressions_pass_s():
    """Nothing in the control is refused by S. The control is 638 distinct strings at 0f71ee8, all 17 A-4 goals among
    them; the floor is 620. (bb Q-3 agreed 662 and a floor of 640, but 662 was the lane's probe count, which counted a
    string once per occurrence and kept the 1e-8-style literals that the form rule refuses; the floor keeps Q-3's
    margin.) The largest estimate is 302 bits after h-1 (104 before it)."""
    ctl = _control_set()
    assert len(ctl) >= 620
    refused = []
    for t in ctl:
        try:
            parsing_mod.check_size(t)
        except ValueError as exc:
            refused.append((t[:60], str(exc)[:80]))
    assert refused == []


def _ops_and_numbers(tree, sympy_code: bool) -> Counter:
    out: Counter = Counter()
    for n in ast.walk(tree):
        if isinstance(n, ast.BinOp):
            out[type(n.op).__name__] += 1
        elif isinstance(n, ast.UnaryOp):
            out["U" + type(n.op).__name__] += 1
        elif not sympy_code and isinstance(n, ast.Constant) and not isinstance(n.value, str):
            out[repr(n.value)] += 1
        elif sympy_code and isinstance(n, ast.Call) and getattr(n.func, "id", None) in ("Integer", "Float") and n.args:
            v = n.args[0].value
            out[repr(int(v)) if n.func.id == "Integer" else repr(float(v))] += 1
    return out


def test_control_python_tree_is_sympys_tree():
    """g-5: on filtered text Python's parse tree is the tree sympy evaluates: the same operators and numbers as in the
    code sympy's standard transformations produce, on every control string. The claim holds because the filter admits
    no character those transformations act on; the literal forms where Python and the filter part ways are refused by
    S (test_s_number_forms)."""
    differ = []
    for t in _control_set():
        names = sorted(set(re.findall(r"[A-Za-z_]\w*", t)))
        code = stringify_expr(t.replace("^", "**"), {n: sp.Symbol(n) for n in names}, {}, standard_transformations)
        a = _ops_and_numbers(ast.parse(t.replace("^", "**"), mode="eval"), False)
        b = _ops_and_numbers(ast.parse(code, mode="eval"), True)
        if a != b:
            differ.append(t[:60])
    assert differ == []


def test_a4_fixture_md5():
    assert hashlib.md5(A4.read_bytes()).hexdigest() == A4_MD5
    d = json.loads(A4.read_text(encoding="utf-8"))
    assert d["source_md5"] == "bb9651286221e7418207b742eb62ca27" and len(d["goals"]) == 17


def test_a4_goals_parse():
    for e, s in json.loads(A4.read_text(encoding="utf-8"))["goals"]:
        expr, _syms = parse_goal(e, s)
        assert isinstance(expr, sp.Basic), e


# ---------------------------------------------------------------- the named branches on every Python (g-3), h-2
def test_token_error_is_still_named(monkeypatch):
    def raise_token_error(*a, **kw):
        raise tokenize.TokenError("planted", (1, 0))
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", raise_token_error)
    assert _refused("1 + u", "u").startswith("the expression: TokenError")


def test_recursion_error_is_still_named(monkeypatch):
    def raise_recursion(*a, **kw):
        raise RecursionError("planted")
    monkeypatch.setattr(parsing_mod.sp, "parse_expr", raise_recursion)
    assert _refused("1 + u", "u").startswith("the expression: RecursionError")


def test_an_ast_parse_failure_is_refused_not_stepped_around(monkeypatch, no_sympy):
    """h-2: S never steps aside. ast.parse failing on a text sympy would accept is refused in parse_goal's try, and
    sympy is not reached."""
    real = ast.parse

    def planted(source, *a, **kw):
        if source == "1 + u":
            raise SyntaxError("planted: ast.parse failed")
        return real(source, *a, **kw)
    monkeypatch.setattr(ast, "parse", planted)
    assert _refused("1 + u", "u").startswith("the expression: planted: ast.parse failed")
    assert no_sympy == []
