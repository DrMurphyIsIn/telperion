"""a-4 c3, the guard (R2_1A_A4_NOTE v0.2, 4a2bb56b, section 3.4; bb's addendum 003934e5 and review 37c88bcd, n-2):
one `_check` that every public operation of interval_ops_v2 calls first, before any import or other work.

- IV-10, IV-11: a scale or an endpoint whose type is not exactly `int` is refused (a float, a bool, a fixed-width
  integer from another library, a sympy Integer, a subclass of int);
- IV-12, IV-13: a box that is not a tuple or list of exactly two such integers is refused;
- IV-25: a scale or an endpoint over MAX_BITS = 4096 bits is refused, measured by bit length before any work;
- IV-26: the domain refusals come before mpmath is imported;
- one form: every refusal is ValueError("scaled_interval_eval REFUSED: ..."), never another type or a traceback.

RED first: each row prints what the call does today (a MEASURED line) and asserts what is wanted. Each row has its
control, an exact integer twin that passes before and after. The numpy row (G-3) runs only where numpy is
installed; its twin with a local subclass of int needs no library (bb n-2)."""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

from telperion import interval_ops_v2 as ops
from telperion.interval_ops_v2 import PI_D20_HI, PI_D20_LO, sie_inv, sie_log, sie_pi, sie_sqrt

FORM = "scaled_interval_eval REFUSED: "


def _call(fn, *args):
    try:
        return {"value": fn(*args)}
    except Exception as exc:                            # noqa: BLE001 -- the type is what the row measures
        return {"raised": type(exc).__name__, "msg": str(exc)[:160]}


def _show(capsys, row, measured):
    with capsys.disabled():
        print(f"\nMEASURED {row}: {measured}")


def _refused(m) -> bool:
    return m.get("raised") == "ValueError" and m.get("msg", "").startswith(FORM)


class _Int(int):
    """A local subclass of int: equal to an int, but not exactly one (bb n-2: G-3's twin needs no library)."""


# ---------------------------------------------------------------- G-1, G-2 (IV-10): floats
def test_G1_float_box_refused(capsys):
    m = _call(sie_inv, 10 ** 20, (3.0, 3.0))
    _show(capsys, "G-1 sie_inv(10**20, (3.0, 3.0))", m)
    assert _refused(m), m


def test_G1_control_int_box():
    assert sie_inv(10 ** 20, (3, 3)) == (int("3" * 40), int("3" * 40) + 1)


def test_G2_float_scale_refused(capsys):
    m = _call(sie_pi, 1e40)
    _show(capsys, "G-2 sie_pi(1e40)", m)
    assert _refused(m), m


def test_G2_control_int_scale():
    assert sie_pi(10 ** 40) == (PI_D20_LO * 10 ** 20, PI_D20_HI * 10 ** 20 + 1)


# ---------------------------------------------------------------- G-3 (IV-11): integers that are not exactly int
def test_G3_numpy_int64_refused(capsys):
    np = pytest.importorskip("numpy")
    m = _call(sie_inv, np.int64(10 ** 10), (np.int64(1), np.int64(1)))
    _show(capsys, "G-3 numpy sie_inv(int64(10**10), (int64(1), int64(1)))", m)
    assert _refused(m), m


def test_G3_twin_local_int_subclass_refused(capsys):
    m = _call(sie_inv, _Int(10 ** 10), (_Int(1), _Int(1)))
    _show(capsys, "G-3 twin sie_inv(_Int(10**10), (_Int(1), _Int(1)))", m)
    assert _refused(m), m


def test_G3_sympy_integer_refused(capsys):
    import sympy
    m = _call(sie_inv, sympy.Integer(10 ** 10), (1, 1))
    _show(capsys, "G-3 sympy sie_inv(Integer(10**10), (1, 1))", m)
    assert _refused(m), m


def test_G3_control_int():
    assert sie_inv(10 ** 10, (1, 1)) == (10 ** 20, 10 ** 20 + 1)


# ---------------------------------------------------------------- G-4 (IV-10): bools
@pytest.mark.parametrize("case", ["scale", "endpoint"])
def test_G4_bool_refused(case, capsys):
    m = _call(sie_inv, True, (1, 1)) if case == "scale" else _call(sie_sqrt, 100, (False, 1))
    _show(capsys, f"G-4 bool {case}", m)
    assert _refused(m), m


def test_G4_control_int():
    assert sie_inv(1, (1, 1)) == (1, 2)


# ---------------------------------------------------------------- G-5 (IV-12): a float box at sqrt
def test_G5_float_box_at_sqrt_refused(capsys):
    m = _call(sie_sqrt, 100, (2.0, 2.0))
    _show(capsys, "G-5 sie_sqrt(100, (2.0, 2.0))", m)
    assert _refused(m), m


def test_G5_control_int():
    assert sie_sqrt(100, (2, 2)) == (14, 15)


# ---------------------------------------------------------------- G-6 (IV-13): a box that is not a pair
NOT_A_PAIR = {"three": (1, 2, 3), "one": (1,), "an int": 5, "a string": "12", "a dict": {0: 1, 1: 2}}


@pytest.mark.parametrize("case", list(NOT_A_PAIR))
def test_G6_not_a_pair_refused(case, capsys):
    m = _call(sie_inv, 10, NOT_A_PAIR[case])
    _show(capsys, f"G-6 sie_inv(10, {case})", m)
    assert _refused(m) and "pair" in m["msg"], m


@pytest.mark.parametrize("box", [(1, 2), [1, 2]], ids=["tuple", "list"])
def test_G6_control_a_pair(box):
    assert sie_inv(10, box) == (50, 101)


# ---------------------------------------------------------------- G-7 (IV-25): the bit cap, before any work
BIG = {"log, scale and box of 10**5000": (sie_log, 10 ** 5000, (10 ** 5000, 10 ** 5000)),
       "inv, scale of 4097 bits": (sie_inv, 2 ** 4096, (1, 1)),
       "inv, endpoint of 4097 bits": (sie_inv, 10, (1, 2 ** 4096)),
       "sqrt, endpoint of 4097 bits": (sie_sqrt, 10, (0, 2 ** 4096)),
       "pi, scale of 4097 bits": (sie_pi, 2 ** 4096)}


@pytest.mark.parametrize("case", list(BIG))
def test_G7_over_4096_bits_refused_before_mpmath(case, capsys, monkeypatch):
    fn, *args = BIG[case]
    monkeypatch.setitem(sys.modules, "mpmath", None)     # an import of mpmath by the call would raise ImportError
    m = _call(fn, *args)
    _show(capsys, f"G-7 {case}", m)
    assert _refused(m) and "4096 bits" in m["msg"], m


def test_G7_control_4096_bits_accepted():
    assert (2 ** 4095).bit_length() == 4096
    assert sie_inv(2 ** 4095, (1, 1)) == (2 ** 8190, 2 ** 8190 + 1)


def test_G7_digit_estimate_is_never_below_the_digit_count():
    """sie_log's precision by bit length (est(n) = bit_length * 30103 // 100000 + 1) is never below len(str(n))."""
    est = ops._digits_est
    ns = [1, 2, 9, 10, 99, 100, 255, 256, 999, 1000]
    ns += [f(k) for k in range(1, 1234) for f in (lambda k: 10 ** k - 1, lambda k: 10 ** k)]
    ns += [f(k) for k in range(1, 4097) for f in (lambda k: 2 ** k - 1, lambda k: 2 ** k)]
    short = [n for n in ns if n.bit_length() <= 4096 and est(n) < len(str(n))]
    assert short == []


# ---------------------------------------------------------------- G-8 (IV-26): the domain refusal before the import
def test_G8_log_domain_refused_before_mpmath(capsys, monkeypatch):
    monkeypatch.setitem(sys.modules, "mpmath", None)
    m = _call(sie_log, 10, (0, 5))
    _show(capsys, "G-8 sie_log(10, (0, 5)) with mpmath blocked", m)
    assert _refused(m), m


def test_G8_control_log_with_mpmath():
    (A, B), _ = sie_log(10 ** 6, (7 * 10 ** 6, 7 * 10 ** 6))
    assert A <= B


# ---------------------------------------------------------------- G-9: one refusal form for every bad input
def _bad_inputs():
    out = [("G-1", sie_inv, (10 ** 20, (3.0, 3.0))), ("G-2", sie_pi, (1e40,)),
           ("G-3 twin", sie_inv, (_Int(10 ** 10), (_Int(1), _Int(1)))), ("G-4 scale", sie_inv, (True, (1, 1))),
           ("G-4 endpoint", sie_sqrt, (100, (False, 1))), ("G-5", sie_sqrt, (100, (2.0, 2.0))),
           ("G-8", sie_log, (10, (0, 5)))]
    out += [(f"G-6 {k}", sie_inv, (10, v)) for k, v in NOT_A_PAIR.items()]
    out += [(f"G-7 {k}", v[0], tuple(v[1:])) for k, v in BIG.items()]
    # the COVERED refusals (IV-2 to IV-4, IV-8, IV-9, IV-14, IV-19)
    out += [("IV-2", sie_inv, (10, (0, 5))), ("IV-3", sie_inv, (10, (-5, 5))), ("IV-4", sie_inv, (10, (-40, -20))),
            ("IV-8", sie_inv, (10, (5, 3))), ("IV-9", sie_pi, (0,)), ("IV-14", sie_sqrt, (100, (-1, 4))),
            ("IV-19", sie_log, (10, (0, 5)))]
    return out


@pytest.mark.parametrize("name,fn,args", _bad_inputs(), ids=[x[0] for x in _bad_inputs()])
def test_G9_every_refusal_is_one_form(name, fn, args):
    m = _call(fn, *args)
    assert _refused(m), (name, m)


# ---------------------------------------------------------------- G-10: the source read (public ops call _check first)
def guard_problems(source: str) -> list:
    """Each top-level public function (no leading `_`) whose first statement after its docstring is not a call to
    `_check`, or that has an import before that call."""
    problems = []
    for node in ast.parse(source).body:
        if not isinstance(node, ast.FunctionDef) or node.name.startswith("_"):
            continue
        body = list(node.body)
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) \
                and isinstance(body[0].value.value, str):
            body = body[1:]
        first = body[0] if body else None
        if isinstance(first, (ast.Import, ast.ImportFrom)):
            problems.append((node.name, "an import before _check"))
        elif not (isinstance(first, ast.Expr) and isinstance(first.value, ast.Call)
                  and isinstance(first.value.func, ast.Name) and first.value.func.id == "_check"):
            problems.append((node.name, "the first statement is not a call to _check"))
    return problems


def test_G10_every_public_op_calls_check_first(capsys):
    problems = guard_problems(Path(ops.__file__).read_text(encoding="utf-8"))
    _show(capsys, "G-10 public functions without _check first", problems)
    assert problems == [], problems


def test_G10_control_the_reader_finds_a_planted_function():
    planted = ('def _check(S, a=None, what=""):\n    pass\n\n\n'
               'def good(S):\n    """doc"""\n    _check(S)\n    return S\n\n\n'
               'def bad(S):\n    """doc"""\n    return S\n\n\n'
               'def late(S):\n    import math\n    _check(S)\n    return S\n')
    assert guard_problems(planted) == [("bad", "the first statement is not a call to _check"),
                                       ("late", "an import before _check")]
