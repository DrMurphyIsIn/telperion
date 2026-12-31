"""a-4 c4 (R2_1A_A4_NOTE v0.2, 4a2bb56b: sections 3.1, 3.3, 3.5, 3.6; v0.1's S-3 rows, 52f6a076; bb's review 37c88bcd,
n-1 and n-3; bb's ruling on c3's PL-6, REVIEW_A4_C3_STAGED_2c1627ca f34aeb46).

- S-3: exact-mirror rows in Lean's Int semantics (S3-3, S3-4, S3-8, S3-9, S3-11 to S3-17; S3-1, S3-2, S3-5 to S3-7 and
  S3-10 are W1a's own rows); sie_log_ok, a new pure mirror of RI.logOK (S3-16), behind the guard;
- the addendum's rows R-IV6, R-IV22 and R-IV23, pinning today's behaviour;
- w-3: the reference precision pinned per check (tests/a4_ref.py), W1a's tests without a global precision;
- PIN-1 and PIN-2: the prelude's statement text (with bb's n-1 context lines) and its whole Lean text, by sha256;
- c9: IDS, every identifier the prelude's code uses, pinned (bb's ruling on the b-1 read, 8a9b1262, (1)); PIN-2
  moves with mem_sqrt's new proof, PIN-1 holds;
- c10: mem_pi's RI.mem_ofRange application names x, and its digits equal RI.pi's body; PIN-2 moves again;
- PL-6's row: sie_log converts neither the scale nor an endpoint to a string, because the 4096-bit cap could be raised
  later, and then a conversion would meet the interpreter's 4300-digit limit again.
No entry-7 number (bb n-3): S3-17 uses generic round arguments of the same sizes."""
from __future__ import annotations

import ast
import hashlib
import random
import re
from math import isqrt
from pathlib import Path

import mpmath as mp
import pytest

from telperion import interval_ops_v2 as ops
from telperion import scaled_interval_v2_prelude as prelude
from telperion.interval_ops_v2 import PI_D20_HI, PI_D20_LO, sie_inv, sie_log, sie_pi, sie_sqrt

from a4_ref import ref_dps, reference

ROOT = Path(__file__).resolve().parents[1]
FORM = "scaled_interval_eval REFUSED: "


def _log_ok():
    """sie_log_ok, read when called, so that the other rows run while it does not exist (RED)."""
    return getattr(ops, "sie_log_ok")


# ---------------------------------------------------------------- S-3: exact mirrors (Lean's Int semantics)
def test_S3_3_inv_41_digit_quotients():
    hi = int("142857" * 7) // 10 + 1                   # floor(10**41 / 7) + 1, written independently
    assert sie_inv(10 ** 40, (7 * 10 ** 39, 10 ** 40)) == (10 ** 40, hi)


def test_S3_4_inv_the_largest_quotient_at_its_scale():
    assert sie_inv(10 ** 40, (1, 1)) == (10 ** 80, 10 ** 80 + 1)


def test_S3_8_sqrt_one_below_a_square_and_the_square():
    assert sie_sqrt(1, (99, 99)) == (9, 10)
    assert sie_sqrt(1, (100, 100)) == (10, 11)


def test_S3_9_sqrt_by_integer_isqrt_never_a_float():
    assert sie_sqrt(1, (10 ** 80 - 1, 10 ** 80)) == (10 ** 40 - 1, 10 ** 40 + 1)


def test_S3_11_pi_both_quotients_exact():
    assert sie_pi(10 ** 20) == (PI_D20_LO, PI_D20_HI + 1)


def test_S3_12_pi_at_the_smallest_scales():
    assert sie_pi(1) == (3, 4)
    assert sie_pi(7) == (21, 22)


def test_S3_13_pi_widens_past_the_proved_digits():
    """w-6: past 10**20 the box widens to Mathlib's d20 width and is not refused."""
    lo, hi = sie_pi(10 ** 40)
    assert (lo, hi) == (PI_D20_LO * 10 ** 20, PI_D20_HI * 10 ** 20 + 1) and hi - lo == 10 ** 20 + 1


def lean_div(a: int, b: int) -> int:
    """Lean 4's `/` on Int, Euclidean division (the note's S3-14): the remainder is in [0, |b|); x / 0 = 0."""
    if b == 0:
        return 0
    return (a // abs(b)) * (1 if b > 0 else -1)


def lean_int_sqrt(n: int) -> int:
    """Int.sqrt n = Nat.sqrt n.toNat: a negative n gives 0."""
    return isqrt(max(n, 0))


def test_S3_14_python_floor_division_and_lean_division_differ_at_a_negative_divisor():
    cases = [(-7, 2), (7, -2), (-7, -2)]
    assert [a // b for a, b in cases] == [-4, -4, 3]
    assert [lean_div(a, b) for a, b in cases] == [-4, -3, 4]


def _lean_inv(S, a):
    return (lean_div(S * S, a[1]), lean_div(S * S, a[0]) + 1)


def _lean_sqrt(S, a):
    return (lean_int_sqrt(S * a[0]), lean_int_sqrt(S * a[1]) + 1)


def _lean_pi(S):
    return (lean_div(S * PI_D20_LO, 10 ** 20), lean_div(S * PI_D20_HI, 10 ** 20) + 1)


def _accepted_inputs():
    """Every accepted input of S3-1 to S3-13 and a seeded random set at scales 1, 10**6 and 10**30."""
    inv = [(10, (5, 20)), (10, (3, 3)), (10 ** 40, (7 * 10 ** 39, 10 ** 40)), (10 ** 40, (1, 1)), (1, (1, 1)),
           (1, (3, 7))]
    sqrt = [(100, (0, 0)), (100, (4, 9)), (100, (5, 5)), (1, (99, 99)), (1, (100, 100)), (1, (10 ** 80 - 1, 10 ** 80))]
    pi = [10 ** 5, 10 ** 20, 1, 7, 10 ** 40]
    rng = random.Random(20261211)
    for S in (1, 10 ** 6, 10 ** 30):
        for _ in range(60):
            lo = rng.randrange(1, 10 ** 9) * max(1, S // 10 ** 6)
            hi = lo + rng.randrange(0, 10 ** 6)
            inv.append((S, (lo, hi)))
            sqrt.append((S, (lo - 1, hi)))
        pi.append(S)
    return inv, sqrt, pi


def test_S3_15_the_mirrors_equal_lean_semantics_on_every_accepted_input():
    """Every divisor the mirrors use is positive and every isqrt argument is >= 0, so `//` equals Lean's `/` and isqrt
    equals Int.sqrt there: on each accepted input the mirror's box equals the box computed by Lean's semantics."""
    inv, sqrt, pi = _accepted_inputs()
    for S, a in inv:
        assert a[0] > 0 and a[1] > 0 and sie_inv(S, a) == _lean_inv(S, a), (S, a)
    for S, a in sqrt:
        assert S * a[0] >= 0 and sie_sqrt(S, a) == _lean_sqrt(S, a), (S, a)
    for S in pi:
        assert sie_pi(S) == _lean_pi(S), S


# ---------------------------------------------------------------- S3-16: sie_log_ok, a pure mirror of RI.logOK
def _certified(S, x):
    """sie_log's own output on the point box x*S: the box and its two exp parameter triples."""
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, (x * S, x * S))
    return (x * S, x * S), A, B, ka, na, kb, nb, ra, rb


@pytest.mark.parametrize("S,x", [(10 ** 6, 7), (10 ** 30, 2), (10 ** 30, 6 * 10 ** 10)],
                         ids=["S=10**6 x=7", "S=10**30 x=2", "S=10**30 x=6e10"])
def test_S3_16_log_ok_true_on_sie_logs_own_output(S, x):
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, x)
    assert _log_ok()(S, a, A, B, ka, na, kb, nb, ra, rb) is True


def _floor_ceil_S_log(S, x):
    with reference(S, x * S):
        v = mp.log(x) * S
        return int(mp.floor(v)), int(mp.ceil(v))


@pytest.mark.parametrize("case", ["a: A above S*log x", "b: B below S*log x", "c: ka one smaller", "d: ra = 0"])
def test_S3_16_log_ok_false_when_one_part_fails(case):
    S, x = 10 ** 6, 7
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, x)
    fl, ce = _floor_ceil_S_log(S, x)
    assert ka >= 1                                      # so that ka - 1 is a natural number
    args = {"a": (S, a, fl + 1, B, ka, na, kb, nb, ra, rb), "b": (S, a, A, ce - 1, ka, na, kb, nb, ra, rb),
            "c": (S, a, A, B, ka - 1, na, kb, nb, ra, rb), "d": (S, a, A, B, ka, na, kb, nb, 0, rb)}[case[0]]
    assert _log_ok()(*args) is False


LOG_OK_BAD = {"ka above MAX_EXP_K": {"ka": 65}, "nb above MAX_EXP_N": {"nb": 401}, "ka negative": {"ka": -1},
              "kb a bool": {"kb": True}, "A a float": {"A": 1945910.0}, "rb of 4097 bits": {"rb": 2 ** 4096},
              "the box not a pair": {"a": (7 * 10 ** 6,)}}


@pytest.mark.parametrize("case", list(LOG_OK_BAD))
def test_S3_16g_log_ok_is_behind_the_guard(case):
    S = 10 ** 6
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, 7)
    kw = dict(S=S, a=a, A=A, B=B, ka=ka, na=na, kb=kb, nb=nb, ra=ra, rb=rb)
    kw.update(LOG_OK_BAD[case])
    with pytest.raises(ValueError) as e:
        _log_ok()(kw["S"], kw["a"], kw["A"], kw["B"], kw["ka"], kw["na"], kw["kb"], kw["nb"], kw["ra"], kw["rb"])
    assert type(e.value) is ValueError and str(e.value).startswith(FORM), e.value


def test_S3_16g_control_the_order_cap_itself_is_accepted():
    """na = nb = MAX_EXP_N (400) is accepted and decided. Not used here: ka or kb at MAX_EXP_K (64). Each of the k
    squarings doubles the box's relative width, so at k = 64 the integers grow past any size (c4's GREEN console)."""
    S = 10 ** 6
    a, A, B, ka, na, kb, nb, ra, rb = _certified(S, 7)
    assert _log_ok()(S, a, A, B, ka, 400, kb, 400, ra, rb) in (True, False)


# ---------------------------------------------------------------- S3-17: log at generic arguments (bb n-3)
#: generic round arguments of the same sizes as the budget's largest (12 digits and 5 digits); not entry 7's
S3_17_X = (6 * 10 ** 11, 30000)


@pytest.mark.parametrize("S", [10 ** 8, 10 ** 40], ids=["S=10**8", "S=10**40"])
@pytest.mark.parametrize("x", S3_17_X, ids=["x=6e11", "x=3e4"])
def test_S3_17_log_certifies_and_contains_at_generic_arguments(x, S):
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, (x * S, x * S))
    assert _log_ok()(S, (x * S, x * S), A, B, ka, na, kb, nb, ra, rb) is True
    with reference(S, x * S, A, B):
        v = mp.log(x) * S
        assert A <= v <= B


# ---------------------------------------------------------------- the addendum's rows: today's behaviour pinned
def test_R_IV6_inv_at_scale_one():
    assert sie_inv(1, (1, 1)) == (1, 2)
    assert sie_inv(1, (3, 7)) == (0, 1)


def test_R_IV6_control_scale_zero_refused():
    with pytest.raises(ValueError, match="REFUSED"):
        sie_inv(0, (1, 1))


#: measured at c3 (76a684f3) in c4's RED console and pinned here: a box, not a refusal
R_IV22 = ((-921034037197618273607491729778925035866297, -921034037197618273607196581873745683024056),
          ((7, 34, 1), (7, 34, 1)))


def test_R_IV22_log_of_ten_to_the_minus_forty():
    out = sie_log(10 ** 40, (1, 1))
    assert out == R_IV22 and out[0][1] - out[0][0] == 295147905179352842241


def test_R_IV22_control_the_box_contains_S_log_x():
    S = 10 ** 40
    (A, B), _ = sie_log(S, (1, 1))
    with reference(S, A, B):
        v = mp.log(mp.mpf(1) / S) * S
        assert A <= v <= B


def test_R_IV23_log_of_one():
    (A, B), _ = sie_log(10 ** 40, (10 ** 40, 10 ** 40))
    assert A <= 0 <= B


def test_R_IV23_control_log_of_two():
    S = 10 ** 40
    (A, B), _ = sie_log(S, (2 * S, 2 * S))
    with reference(S, 2 * S, A, B):
        assert A <= mp.log(2) * S <= B


# ---------------------------------------------------------------- w-3: the reference precision
W1A_TESTS = ROOT / "tests" / "test_interval_ops_v2.py"


def _is_precision_target(t) -> bool:
    """`mp.dps`, `mp.prec`, `mp.mp.dps`, `mpmath.mp.dps` and the like as an assignment target."""
    return isinstance(t, ast.Attribute) and t.attr in ("dps", "prec")


def test_W3_0_w1a_tests_set_no_global_precision():
    tree = ast.parse(W1A_TESTS.read_text(encoding="utf-8"))
    sets = [n.lineno for n in ast.walk(tree) if isinstance(n, (ast.Assign, ast.AugAssign, ast.AnnAssign))
            and any(_is_precision_target(t) for t in (n.targets if isinstance(n, ast.Assign) else [n.target]))]
    assert sets == [], sets


def _uses_outside_a_precision_block(func: ast.FunctionDef) -> list:
    """In a test function: each `mp.<name>` use and each `_contains(...)` call that is not inside a
    `with reference(...)` or `with mp.workdps(...)` block."""
    out = []

    def is_block(w):
        for item in w.items:
            c = item.context_expr
            if isinstance(c, ast.Call) and (getattr(c.func, "id", None) == "reference"
                                            or (isinstance(c.func, ast.Attribute) and c.func.attr == "workdps")):
                return True
        return False

    def visit(node, inside):
        if isinstance(node, ast.With) and is_block(node):
            inside = True
        if not inside:
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "mp":
                out.append((func.name, node.lineno, f"mp.{node.attr}"))
            if isinstance(node, ast.Call) and getattr(node.func, "id", None) == "_contains":
                out.append((func.name, node.lineno, "_contains"))
        for ch in ast.iter_child_nodes(node):
            visit(ch, inside)

    for stmt in func.body:
        visit(stmt, False)
    return out


def test_W3_0b_every_w1a_reference_check_runs_at_a_pinned_precision():
    tree = ast.parse(W1A_TESTS.read_text(encoding="utf-8"))
    bad = [u for f in tree.body if isinstance(f, ast.FunctionDef) and f.name.startswith("test_")
           for u in _uses_outside_a_precision_block(f)]
    assert bad == [], bad


def test_W3_0b_control_the_reader_finds_a_check_outside():
    planted = ast.parse("def test_x():\n    with reference(1, 2):\n        mp.log(2)\n    mp.sqrt(2)\n").body[0]
    assert _uses_outside_a_precision_block(planted) == [("test_x", 4, "mp.sqrt")]


def test_W3_1_a_precision_below_ref_dps_is_refused():
    S, v = 10 ** 40, 10 ** 80
    with pytest.raises(ValueError, match="below ref_dps"):
        with reference(S, v, dps=ref_dps(S, v) - 1):
            pass


def test_W3_1_control_exactly_ref_dps_runs():
    S, v = 10 ** 40, 10 ** 80
    with reference(S, v, dps=ref_dps(S, v)) as dps:
        assert mp.mp.dps == dps == ref_dps(S, v)


def s3_reference_verdicts() -> dict:
    """The reference containment of S3-3, S3-4, S3-8, S3-9, S3-11 to S3-13 and S3-17: each box holds S*f(x)."""
    out = {}

    def inv(name, S, a):
        b = sie_inv(S, a)
        with reference(S, *b, *a):
            out[name] = b[0] <= mp.mpf(S) * S / a[1] and mp.mpf(S) * S / a[0] <= b[1]

    def sqrt(name, S, a):
        b = sie_sqrt(S, a)
        with reference(S, *b, *a):
            out[name] = b[0] <= mp.sqrt(mp.mpf(S) * a[0]) and mp.sqrt(mp.mpf(S) * a[1]) <= b[1]

    def pi(name, S):
        b = sie_pi(S)
        with reference(S, *b):
            out[name] = b[0] <= mp.pi * S <= b[1]

    inv("S3-3", 10 ** 40, (7 * 10 ** 39, 10 ** 40))
    inv("S3-4", 10 ** 40, (1, 1))
    sqrt("S3-8 99", 1, (99, 99))
    sqrt("S3-8 100", 1, (100, 100))
    sqrt("S3-9", 1, (10 ** 80 - 1, 10 ** 80))
    pi("S3-11", 10 ** 20)
    pi("S3-12 1", 1)
    pi("S3-12 7", 7)
    pi("S3-13", 10 ** 40)
    for S in (10 ** 8, 10 ** 40):
        for x in S3_17_X:
            (A, B), _ = sie_log(S, (x * S, x * S))
            with reference(S, x * S, A, B):
                out[f"S3-17 S={S} x={x}"] = A <= mp.log(x) * S <= B
    return out


def test_W3_2_verdicts_do_not_depend_on_the_global_precision(monkeypatch):
    monkeypatch.setattr(mp.mp, "dps", 15)
    low = s3_reference_verdicts()
    monkeypatch.setattr(mp.mp, "dps", 60)
    high = s3_reference_verdicts()
    assert low == high and all(high.values()), (low, high)


# ---------------------------------------------------------------- PIN-1, PIN-2: the prelude's text (bb n-1, Q-B)
#: written in c4's RED console before code: the extraction of the statement text (the context lines import,
#: namespace, section and variable; each def; each theorem or lemma to its ` := by`; doc comments excluded; in file
#: order; joined by one newline) and the whole Lean text, at c3 (76a684f3). c9 changes mem_sqrt's PROOF only (bb's
#: ruling on the b-1 read, 8a9b1262, (1)): PIN-1 holds; PIN-2 moves from d1d09854… (c4) to the value below, written in
#: c9's RED console before the change. c10 changes mem_pi's PROOF only (bb's ruling on b-1's run 1, f8181f4e): PIN-1
#: holds; PIN-2 moves from 03a3ada1… (c9) to the value below, written in c10's RED console before the change.
PIN_1 = "53be7a53f0a66c2b945230643e6023cdcf8b274a9fce8e6de18a609953d1f6e1"
PIN_2 = "4d45c81bd17f743c5c3f851db8c333d687e15dabf21c335129d86aaa5b93f943"


def _blocks(lean=None) -> list:
    """The prelude module's extraction, read when called, so that the other rows run while it does not exist (RED)."""
    return getattr(prelude, "scaled_interval_v2_statement_blocks")(lean)


def _statement_text(lean=None) -> str:
    return "\n".join(_blocks(lean))


def test_PIN_1_the_statement_text():
    assert hashlib.sha256(_statement_text().encode("utf-8")).hexdigest() == PIN_1


def test_PIN_1_control_fifteen_blocks():
    """The eleven blocks of v0.1's 5.2 (six defs, five lemmas) and the four context lines of n-1, in file order."""
    blocks = _blocks()
    heads = [b.split("\n")[0].split(" ") for b in blocks]
    names = [h[1] if len(h) > 1 else "" for h in heads]
    kinds = [h[0] for h in heads]
    assert len(blocks) == 15 and all(b.strip() for b in blocks), len(blocks)
    assert kinds == ["import", "namespace", "def", "def", "def", "def", "def", "def", "section", "variable", "lemma",
                     "theorem", "theorem", "theorem", "theorem"], kinds
    assert names[2:8] == ["RI.inv", "RI.sqrt", "RI.pi", "RI.posOK", "RI.nonnegOK", "RI.logOK"], names
    assert names[10:] == ["RI.mem_point", "RI.mem_inv", "RI.mem_sqrt", "RI.mem_pi", "RI.mem_log"], names


def test_PIN_2_the_whole_lean_text():
    assert hashlib.sha256(prelude.scaled_interval_v2_prelude_lean().encode("utf-8")).hexdigest() == PIN_2


def test_PIN_2_control_a_proof_character_moves_pin_2_not_pin_1():
    lean = prelude.scaled_interval_v2_prelude_lean()
    assert lean.count("nlinarith [h1, hS'.le]") == 1
    copy = lean.replace("nlinarith [h1, hS'.le]", "nlinarith [h1,  hS'.le]")    # one character, in mem_sqrt's proof
    assert hashlib.sha256(copy.encode("utf-8")).hexdigest() != PIN_2
    assert hashlib.sha256(_statement_text(copy).encode("utf-8")).hexdigest() == PIN_1


# ---------------------------------------------------------------- IDS: every identifier the prelude's code uses (c9)
#: bb's ruling on the b-1 read (RULING_W1A_B1_READ_v0.1_bb.md 8a9b1262, (1)): the v2 prelude's occurrence table, every
#: identifier its code uses (comments stripped), pinned. It is the read's table (W1A_B1_READ_v0.1, 6.1: 143 identifiers)
#: less Int.sqrt_le_self_mul_self and Int.lt_succ_sqrt_mul (not at the pin), plus c9's route in mem_sqrt's proof:
#: Int.toNat_of_nonneg, Int.sqrt_natCast, Nat.sqrt_le, Nat.lt_succ_sqrt, Nat.succ_eq_add_one, and the locals n and hn.
#: Whether each name exists at the pin is not a row here (the suite has no trusted env): b-1's runner reads it.
PRELUDE_IDENTIFIERS = ("A", "B", "Bool", "Bool.and_eq_true", "EA", "EB", "Int.ediv_nonneg", "Int.sqrt",
                       "Int.sqrt_natCast", "Int.sqrt_nonneg", "Int.toNat_of_nonneg", "L", "Mem", "Nat.lt_succ_sqrt",
                       "Nat.sqrt_le", "Nat.succ_eq_add_one", "RI", "RI.expR", "RI.expRemOK", "RI.expSmallOK",
                       "RI.inv", "RI.logOK", "RI.mem_expR", "RI.mem_inv", "RI.mem_log", "RI.mem_ofRange", "RI.mem_pi",
                       "RI.mem_point", "RI.mem_sqrt", "RI.nonnegOK", "RI.ofRange", "RI.pi", "RI.posOK", "RI.sqrt",
                       "Real.exp", "Real.exp_pos", "Real.le_log_iff_exp_le", "Real.le_sqrt_of_sq_le", "Real.log",
                       "Real.log_le_iff_le_exp", "Real.pi", "Real.pi_gt_d20", "Real.pi_lt_d20", "Real.sqrt",
                       "Real.sqrt_le_left", "Real.sqrt_mul", "Real.sqrt_mul_self", "S", "ScaledInterval", "U", "_",
                       "a", "a.Mem", "a.hi", "a.lo", "apply", "at", "by", "calc", "constructor", "decide",
                       "decide_eq_true_eq", "def", "div_floor_bounds", "div_le_iff₀", "e", "end", "exact",
                       "exact_mod_cast", "field_simp", "h", "h1", "h2", "hA", "hB", "hS", "hS'", "hS'.le", "hS.le",
                       "hS.ne'", "hSx", "have", "hhi", "hhi.le", "hi", "hlo", "hlo'", "hlo.le", "hlt", "hn", "hnn",
                       "hok", "hra", "hrb", "hsa", "hsb", "hsq", "hx", "hx0", "hxA", "hxB", "import", "ka", "kb", "l",
                       "le_div_iff₀", "le_of_mul_le_mul_left", "le_trans", "lemma", "linarith", "lo",
                       "lt_of_lt_of_le", "mul_assoc", "mul_le_mul_of_nonneg_left", "mul_nonneg", "n", "na",
                       "namespace", "nb", "nhi", "nlinarith", "nlo", "norm_num", "obtain", "omega", "only",
                       "pos_of_mul_pos_right", "positivity", "push_cast", "p₁", "p₂", "q0", "q1", "ra", "rb", "rw",
                       "section", "show", "simp", "simpa", "theorem", "this", "trans", "true", "u", "using",
                       "variable", "x")
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'!?₀-₉]*)*")


def strip_lean_comments(lean: str) -> str:
    """The Lean text without its comments: nested `/- … -/` blocks (doc comments too) and `--` to the line's end.
    Newlines inside a block are kept, so line numbers stay."""
    out, i, depth, n = [], 0, 0, len(lean)
    while i < n:
        two = lean[i:i + 2]
        if depth:
            if two in ("/-", "-/"):
                depth += 1 if two == "/-" else -1
                i += 2
                continue
            if lean[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if two == "/-":
            depth, i = 1, i + 2
            continue
        if two == "--":
            j = lean.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(lean[i])
        i += 1
    return "".join(out)


def prelude_identifiers(lean=None) -> set:
    """Every identifier (dotted names whole) in the prelude's code, its comments stripped."""
    text = prelude.scaled_interval_v2_prelude_lean() if lean is None else lean
    return set(_IDENT.findall(strip_lean_comments(text)))


def test_IDS_the_prelude_uses_exactly_the_pinned_identifiers():
    got, pinned = prelude_identifiers(), set(PRELUDE_IDENTIFIERS)
    assert len(PRELUDE_IDENTIFIERS) == len(pinned) == 148
    assert got == pinned, (sorted(got - pinned), sorted(pinned - got))


def test_IDS_control_a_name_in_code_counts_and_in_a_comment_does_not():
    base = "theorem t : x = x := by\n  exact rfl -- Foo.bar\n/- Baz.qux /- nested -/ still -/\n"
    ids = prelude_identifiers(base)
    assert {"theorem", "t", "x", "by", "exact", "rfl"} == ids
    assert "Foo.bar" in prelude_identifiers(base.replace("exact rfl", "exact Foo.bar"))


# ---------------------------------------------------------------- c10: mem_pi's RI.mem_ofRange application
#: b-1's run 1 (run_20261213T191558Z) stopped at V2: mem_pi's `have h := RI.mem_ofRange …` gave no `x`, so its `l ≤ x`
#: and `x ≤ u` blocks ran against an unassigned metavariable (bb's ruling f8181f4e). These rows read the source only.


def _mem_pi_application(lean=None) -> str:
    """The text of mem_pi's RI.mem_ofRange application: from `RI.mem_ofRange` to the line before `simpa`."""
    text = prelude.scaled_interval_v2_prelude_lean() if lean is None else lean
    body = text[text.index("theorem RI.mem_pi "):]
    body = body[:body.index("\ntheorem ", 1)]
    return body[body.index("RI.mem_ofRange"):body.index("simpa")]


def test_C10_i_mem_pis_mem_ofRange_application_names_x():
    """(i) the application names `x` (Real.pi), so the two bound blocks are about π, not a metavariable."""
    app = _mem_pi_application()
    assert re.search(r"\(x := Real\.pi\)", app), app


def test_C10_ii_mem_pis_digits_and_denominators_equal_RI_pis_body():
    """(ii) the text-level half of the closing simpa: mem_pi's p₁ and p₂, the numerators of l and u, and every
    denominator (the two `0 < 10 ^ e`, and l's and u's) equal RI.pi's body `S * P1 / 10 ^ E1, S * P2 / 10 ^ E2`."""
    lean = prelude.scaled_interval_v2_prelude_lean()
    m = re.search(r"def RI\.pi \(S : ℤ\) : RI :=\n  ⟨S \* (\d+) / 10 \^ (\d+), S \* (\d+) / 10 \^ (\d+) \+ 1⟩", lean)
    assert m, "RI.pi's body"
    p1, e1, p2, e2 = m.groups()
    app = _mem_pi_application(lean)
    assert re.findall(r"\(p₁ := (\d+)\)", app) == [p1] and re.findall(r"\(p₂ := (\d+)\)", app) == [p2], app
    assert re.findall(r"\(l := \((\d+) : ℝ\) / \(10 \^ (\d+) : ℕ\)\)", app) == [(p1, e1)], app
    assert re.findall(r"\(u := \((\d+) : ℝ\) / \(10 \^ (\d+) : ℕ\)\)", app) == [(p2, e2)], app
    assert re.findall(r"0 < 10 \^ (\d+)\)", app) == [e1, e2], app


# ---------------------------------------------------------------- PL-6's row: sie_log puts no value in a string
_STRINGIFY = ("str", "repr", "format", "ascii")
_VALUES = ("S", "a", "lo", "hi")


def stringify_problems(source: str, fname: str) -> list:
    """In the function `fname`: each str/repr/format/ascii call, each `.format(...)` call, and each f-string field
    that is the scale or an endpoint (S, a, lo, hi)."""
    out = []
    fn = next(n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == fname)
    for node in ast.walk(fn):
        if isinstance(node, ast.Call):
            if getattr(node.func, "id", None) in _STRINGIFY:
                out.append((node.lineno, f"{node.func.id}()"))
            if isinstance(node.func, ast.Attribute) and node.func.attr == "format":
                out.append((node.lineno, ".format()"))
        if isinstance(node, ast.FormattedValue) and isinstance(node.value, ast.Name) and node.value.id in _VALUES:
            out.append((node.lineno, f"f-string field {node.value.id}"))
    return out


def test_PL6_sie_log_converts_no_scale_or_endpoint_to_a_string():
    """bb's ruling on c3's PL-6: the cap could be raised later, and then a conversion would meet the interpreter's
    4300-digit limit again (a ValueError not in the REFUSED form)."""
    problems = stringify_problems(Path(ops.__file__).read_text(encoding="utf-8"), "sie_log")
    assert problems == [], problems


def test_PL6_control_the_reader_finds_planted_conversions():
    planted = ('def sie_log(S, a):\n    lo, hi = a\n    d = len(str(S)) + len(repr(hi))\n'
               '    raise ValueError(f"bad {a}")\n')
    clean = 'def sie_log(S, a):\n    lo, hi = a\n    raise ValueError(f"bad box of {lo.bit_length()} bits")\n'
    assert stringify_problems(planted, "sie_log") == [(3, "str()"), (3, "repr()"), (4, "f-string field a")]
    assert stringify_problems(clean, "sie_log") == []
