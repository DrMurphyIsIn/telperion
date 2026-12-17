"""R1C C-5 (F-1): ONE strict converter, before any library call, for every target and symbol sequence.

The read is the note: arch/r2/r1c/STRICTCONV_READ_v0.1_scratch.md (53e9079b). bb's FIT for RED:
REVIEW_R1C_STRICTCONV_READ_v0.1_bb.md (30aa1df8), s-1 to s-5. The finding (bb's classing 654adc2c, the Lead's probe
1efbc629): a target that is not a str is handed on as it is by discharge version 1 (tactic.py :121-125) and by
discharge_json, and reaches the library's loose converter (sympify through together, in polya_certify), which
evaluates the text inside a container.

The rows:
- s-1: the converter is the FIRST statement of each leaf (polya_certify, prove_goal, kernel_rungs): nothing precedes
  it but the docstring.
- The converter itself (parsing.strict_expression, strict_symbols, NotAnExpressionError(TypeError)): a sympy
  expression passes unchanged; everything else is refused by TYPE, and a str is never parsed (bb's Q-1: a library
  expression only, no Python number).
- s-3: the SAME refusal at every depth: at the wire (discharge_json), at discharge and at each leaf, each kind gives
  NotAnExpressionError, and no plant's marker is written.
- s-2: a names sequence gives the string path's result for the same goal (an ordinary name; a constant's name; a
  function's name; a native target over the string path's Symbols with the names as a sequence). Today's results are
  measured at RED, not assumed.
- Q-3: ONE constructor for a name (parsing.nonnegative_symbol), used by both of discharge's paths.
- Controls: honest inputs behave as today.

Every plant's only act is a marker file in the row's own tmp_path (the cache item's R-6 form). No Lean; no child
process. Each marker row runs the call FIRST and then reads what happened, so today's behaviour is measured.
"""
from __future__ import annotations

import ast
import importlib
import inspect
import json
import textwrap
from pathlib import Path

import pytest
import sympy as sp

P = importlib.import_module("telperion.parsing")
PROVE = importlib.import_module("telperion.prove")
# the MODULE: under C-4's lazy init, `telperion.certify` the attribute is the function
CERT = importlib.import_module("telperion.certify")
TACTIC = importlib.import_module("telperion.tactic")

u = sp.Symbol("u", nonnegative=True)        # the Symbol the string path makes for "u" (tactic._resolve_symbols)


def _plant(tmp_path: Path) -> tuple[str, Path]:
    marker = tmp_path / "marker"
    return f"Integer(__import__('pathlib').Path(r'{marker}').write_text('m'))", marker


def _attempt(fn):
    """Run fn; the exception it raised, or None."""
    try:
        fn()
    except Exception as exc:  # noqa: BLE001 - the row reads which
        return exc
    return None


def _assert_refused_by_type(exc, marker: Path) -> None:
    assert not marker.exists(), "the plant ran: its marker was written"
    assert exc is not None, "nothing was refused"
    assert type(exc).__name__ == "NotAnExpressionError" and isinstance(exc, TypeError), \
        f"{type(exc).__name__}: {str(exc)[:160]}"


def _kinds(text: str) -> dict:
    """Each non-expression kind, holding the plant's text where the kind can hold text."""
    return {
        "str": text,
        "bytes": text.encode(),
        "list": [text],
        "tuple": (text,),
        "dict": {text: 1},
        "set": {text},
        "sympy_tuple": sp.Tuple(u, 1),
        "relation": u < 1,
    }


LEAF_KINDS = ["str", "bytes", "list", "tuple", "dict", "set", "sympy_tuple", "relation"]


# ---------------------------------------------------------------- s-1: the converter is each leaf's first statement
def _first_statement(fn):
    node = ast.parse(textwrap.dedent(inspect.getsource(fn))).body[0]
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(getattr(body[0], "value", None), ast.Constant) \
            and isinstance(body[0].value.value, str):
        body = body[1:]
    return body[0]


def _called_names(node) -> set:
    out = set()
    for n in ast.walk(node):
        if isinstance(n, ast.Call):
            f = n.func
            out.add(f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else "")
    return out


@pytest.mark.parametrize("leaf", ["polya_certify", "prove_goal", "kernel_rungs"])
def test_s1_the_converter_is_the_first_statement_of_the_leaf(leaf):
    fn = {"polya_certify": CERT.polya_certify, "prove_goal": PROVE.prove_goal,
          "kernel_rungs": PROVE.kernel_rungs}[leaf]
    first = _first_statement(fn)
    names = _called_names(first)
    assert {"strict_expression", "strict_symbols"} <= names, (leaf, ast.unparse(first)[:160])


# ---------------------------------------------------------------- the converter itself (bb's Q-1, Q-2)
def test_converter_accepts_an_expression_unchanged():
    e = 1 + u
    assert P.strict_expression(e) is e
    assert P.strict_expression(sp.Integer(2)) == sp.Integer(2)
    assert issubclass(P.NotAnExpressionError, TypeError) and not issubclass(P.NotAnExpressionError, ValueError)


@pytest.mark.parametrize("kind", LEAF_KINDS + ["int", "float", "bool", "none"])
def test_converter_refuses_by_type(tmp_path, kind):
    text, marker = _plant(tmp_path)
    value = dict(_kinds(text), int=2, float=0.5, bool=True, none=None)[kind]
    exc = _attempt(lambda: P.strict_expression(value))
    _assert_refused_by_type(exc, marker)


def test_strict_symbols_accepts_symbols_only():
    assert P.strict_symbols((u,)) == (u,) and P.strict_symbols([u]) == (u,) and P.strict_symbols(()) == ()
    for bad in (("u",), [1], "u", (u, "u")):
        exc = _attempt(lambda: P.strict_symbols(bad))
        assert exc is not None and type(exc).__name__ == "NotAnExpressionError", (bad, exc)


# ---------------------------------------------------------------- s-3: the same refusal at every depth
WIRE_KINDS = ["list", "dict", "int", "float", "bool", "null"]


@pytest.mark.parametrize("kind", WIRE_KINDS)
def test_s3_at_the_wire(tmp_path, kind):
    text, marker = _plant(tmp_path)
    target = {"list": [text], "dict": {text: 1}, "int": 5, "float": 0.5, "bool": True, "null": None}[kind]
    exc = _attempt(lambda: TACTIC.discharge_json(json.dumps({"target": target, "symbols": "u"})))
    _assert_refused_by_type(exc, marker)


@pytest.mark.parametrize("kind", ["bytes", "list", "tuple", "dict", "set"])
def test_s3_at_discharge(tmp_path, kind):
    text, marker = _plant(tmp_path)
    value = _kinds(text)[kind]
    exc = _attempt(lambda: TACTIC.discharge(value, "u"))
    _assert_refused_by_type(exc, marker)


def _leaf_call(leaf: str, value):
    if leaf == "prove_goal":
        return lambda: PROVE.prove_goal(value, ())
    if leaf == "polya_certify":
        return lambda: CERT.polya_certify(value, ())
    return lambda: list(PROVE.kernel_rungs(value, (), name="goal")(("TelperionK.goal",)))


@pytest.mark.parametrize("kind", LEAF_KINDS)
@pytest.mark.parametrize("leaf", ["prove_goal", "polya_certify", "kernel_rungs"])
def test_s3_at_each_leaf(tmp_path, leaf, kind):
    text, marker = _plant(tmp_path)
    exc = _attempt(_leaf_call(leaf, _kinds(text)[kind]))
    _assert_refused_by_type(exc, marker)


# ---------------------------------------------------------------- s-2: a names sequence, measured
def _result(fn):
    try:
        return ("returned", fn())
    except Exception as exc:  # noqa: BLE001 - the row compares what happened
        return ("raised", type(exc).__name__, str(exc))


S2 = {   # kind: (the string path's target and names, the sequence form's target and names)
    "ordinary_name": (("1 + u", "u"), ("1 + u", ["u"])),
    "a_constant_name": (("1 + E", "E"), ("1 + E", ["E"])),
    "a_function_name": (("1 + gamma", "gamma"), ("1 + gamma", ["gamma"])),
    "native_target_names_sequence": (("1 + u", "u"), (1 + u, ["u"])),
}


@pytest.mark.parametrize("kind", list(S2))
def test_s2_a_names_sequence_gives_the_string_paths_result(kind):
    (st, sn), (qt, qn) = S2[kind]
    want = _result(lambda: TACTIC.discharge(st, sn))
    got = _result(lambda: TACTIC.discharge(qt, qn))
    assert got == want, {"string path": str(want)[:300], "names sequence today": str(got)[:300]}


def test_q3_one_constructor_for_a_name_on_both_paths():
    assert P.nonnegative_symbol("u") == sp.Symbol("u", nonnegative=True)
    src = inspect.getsource(TACTIC._resolve_symbols)
    assert src.count("nonnegative_symbol(") >= 2, src


# ---------------------------------------------------------------- two reads disagreed: measured (bb's class 46546ba0)
def _outcome_text(fn) -> str:
    r = _result(fn)
    if r[0] == "raised":
        return f"raised {r[1]}: {r[2]}"
    v = r[1]
    if hasattr(v, "verdict"):
        return f"returned verdict {v.verdict}; gate_errors {list(v.gate_errors)}; refusals {list(v.refusals)}"
    return f"returned {v!r}"


def test_measured_polya_certify_with_a_str_name():
    """polya_certify(1 + u, ["u"]): GREEN refuses the str name at the leaf (strict_symbols); today's outcome is
    recorded by this row's failure, exactly."""
    exc = _attempt(lambda: CERT.polya_certify(1 + u, ["u"]))
    assert exc is not None and type(exc).__name__ == "NotAnExpressionError", \
        "today: " + _outcome_text(lambda: CERT.polya_certify(1 + u, ["u"]))


def test_measured_prove_goal_with_a_str_name():
    """prove_goal(u**2, ["u"]): the same, through the routes."""
    exc = _attempt(lambda: PROVE.prove_goal(u ** 2, ["u"]))
    assert exc is not None and type(exc).__name__ == "NotAnExpressionError", \
        "today: " + _outcome_text(lambda: PROVE.prove_goal(u ** 2, ["u"]))


# ---------------------------------------------------------------- two probes of the LIBRARY (not of the fix)
#: The library's measured outcome per sympy version: (marker written, "raised" and the class, or "returned" and the
#: value's repr). Where a version has no record, each probe SKIPS by name with its measured outcome. sympy 1.14.0 is
#: recorded from the RED run (console STRICTCONV_RED_console.txt 24bd73bf, both real environments, the same outcome),
#: as bb's read of it (b33622af) directs: from GREEN on, the probes ASSERT at that version. CI's sympy 1.12 job reports
#: its own outcomes in its skip reasons.
LIBRARY_PROBE_RECORD: dict = {
    "sympy 1.14.0": {
        "plus": (True, "raised", "TypeError"),      # the marker IS written: the operator converts the tuple's text
        "equals": (False, "returned", "False"),     # the marker is NOT written: equality returns False unconverted
    },
}


def _library_probe(tmp_path, op: str) -> tuple:
    text, marker = _plant(tmp_path)
    s = sp.Symbol("s")
    holder = (text,)
    if op == "plus":
        r = _result(lambda: s + holder)
    else:
        r = _result(lambda: s == holder)
    shape = (r[0], r[1]) if r[0] == "raised" else (r[0], repr(r[1]))
    return (marker.exists(),) + shape


def _check_library_probe(tmp_path, op):
    """bb: a library symbol PLUS, and compared for EQUALITY with, a tuple holding the plant: does the library evaluate
    the text? A measurement of the library, keyed by its version: it asserts the outcome equals the record for this
    version, and skips by name, reporting the outcome, where there is no record."""
    got = _library_probe(tmp_path, op)
    key = f"sympy {sp.__version__}"
    want = LIBRARY_PROBE_RECORD.get(key, {}).get(op)
    if want is None:
        row = {"plus": "symbol_plus_a_tuple_holding_text", "equals": "symbol_equals_a_tuple_holding_text"}[op]
        pytest.skip(f"library probe {row}, {key}, no record yet: MEASURED marker written {got[0]}; "
                    f"{got[1]} {got[2]}")
    assert got == want, (key, op, got)


def test_library_probe_symbol_plus_a_tuple_holding_text(tmp_path):
    _check_library_probe(tmp_path, "plus")


def test_library_probe_symbol_equals_a_tuple_holding_text(tmp_path):
    _check_library_probe(tmp_path, "equals")


# ---------------------------------------------------------------- controls: honest inputs, as today
def test_control_an_honest_string_at_the_wire_proves():
    resp = json.loads(TACTIC.discharge_json(json.dumps({"target": "1 + u", "symbols": "u"})))
    assert resp["verdict"] == "PROVED"


def test_control_an_honest_string_at_discharge_proves():
    assert TACTIC.discharge("1 + u", "u")["verdict"] == "PROVED"


def test_control_a_string_plant_at_discharge_is_refused_by_the_token_filter(tmp_path):
    text, marker = _plant(tmp_path)
    exc = _attempt(lambda: TACTIC.discharge(text, "u"))
    assert not marker.exists() and isinstance(exc, P.ExpressionRefused), exc


def test_control_prove_goal_on_an_expression():
    assert PROVE.prove_goal(1 + u, (u,)).verdict == "PROVED"


def test_control_polya_certify_on_an_expression():
    cert = CERT.polya_certify((1 + u) / (2 + u), (u,))
    assert cert.numerator == 1 + u


def test_control_discharge_on_a_library_integer():
    assert TACTIC.discharge(sp.Integer(2), ())["verdict"] == "PROVED"


def test_control_kernel_rungs_on_an_expression():
    events = list(PROVE.kernel_rungs(1 + u, (u,), name="goal")(("TelperionK.goal",)))
    assert any(e.lean is not None for e in events), events


# ---------------------------------------------------------------- GREEN's rows: one per rule, so each plant is seen
# Added at GREEN (WORD R1C-A56), each with its own RED on the base tree: a guard that another guard stands behind
# (the wire's and discharge's, behind prove_goal's) is held here by an input only it refuses first.
WIRE_FIELDS = {
    "symbols_array": {"target": "1 + u", "symbols": ["u"]},
    "symbols_number": {"target": "1 + u", "symbols": 5},
    "aux_name_number": {"target": "1 + u", "symbols": "u", "aux_name": 5},
    "aux_name_null": {"target": "1 + u", "symbols": "u", "aux_name": None},
}


@pytest.mark.parametrize("case", list(WIRE_FIELDS))
def test_t1_the_wire_takes_strings_for_symbols_and_aux_name(case):
    exc = _attempt(lambda: TACTIC.discharge_json(json.dumps(WIRE_FIELDS[case])))
    assert type(exc).__name__ == "NotAnExpressionError" and str(exc).startswith("discharge_json takes the wire form"), \
        "today: " + _outcome_text(lambda: TACTIC.discharge_json(json.dumps(WIRE_FIELDS[case])))[:300]


@pytest.mark.parametrize("request_text", ['["1 + u"]', '"1 + u"', "5", '{"symbols": "u"}'],
                         ids=["array", "string", "number", "no_target"])
def test_t1_the_wire_takes_an_object_with_a_target(request_text):
    exc = _attempt(lambda: TACTIC.discharge_json(request_text))
    assert type(exc).__name__ == "NotAnExpressionError" and str(exc).startswith("discharge_json takes the wire form"), \
        f"{type(exc).__name__}: {str(exc)[:200]}"


def test_t2_discharge_refuses_the_target_before_its_symbols(tmp_path):
    """A container target with a bad symbol string: discharge's own check refuses the TARGET first (prove_goal's,
    behind it, would never be reached: the symbols are refused before it)."""
    text, marker = _plant(tmp_path)
    exc = _attempt(lambda: TACTIC.discharge([text], "u,u"))
    _assert_refused_by_type(exc, marker)


@pytest.mark.parametrize("kind", ["set", "dict", "generator"])
def test_t2_discharge_takes_a_tuple_or_list_of_symbols_only(kind):
    def symbols():
        return {"set": {"u"}, "dict": {"u": 1}, "generator": (n for n in ["u"])}[kind]
    exc = _attempt(lambda: TACTIC.discharge("1 + u", symbols()))
    assert type(exc).__name__ == "NotAnExpressionError", "today: " + _outcome_text(
        lambda: TACTIC.discharge("1 + u", symbols()))[:200]


@pytest.mark.parametrize("kind", ["set", "dict", "generator", "sympy_tuple"])
def test_strict_symbols_takes_a_tuple_or_list_only(kind):
    value = {"set": {u}, "dict": {u: 1}, "generator": (s for s in [u]), "sympy_tuple": sp.Tuple(u)}[kind]
    exc = _attempt(lambda: P.strict_symbols(value))
    assert exc is not None and type(exc).__name__ == "NotAnExpressionError", (kind, exc)


@pytest.mark.parametrize("value", [2, 0.5, __import__("fractions").Fraction(1, 3)], ids=["int", "float", "fraction"])
def test_converter_says_to_wrap_a_plain_number(value):
    exc = _attempt(lambda: P.strict_expression(value))
    assert type(exc).__name__ == "NotAnExpressionError" and "wrap a number" in str(exc), exc


def test_q3_parse_goal_uses_the_one_constructor():
    assert "nonnegative_symbol(" in inspect.getsource(P.parse_goal)
