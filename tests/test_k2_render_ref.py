"""K-2 K2-2 (K2_SHEET v0.3 §3): R2, kernel/render_ref.py. The statement `prove --kernel` asks the kernel about,
rendered from the PARSED sympy expression by a closed walk that shares nothing with the emitters but the parser and
the sympy object (K2-a). Every expected text here is hand-written from the node table and the sympy .args trees;
none is produced by the code under test."""
from __future__ import annotations

import pytest
import sympy as sp

from telperion.kernel.render_ref import RenderRefused, render_stmt
from telperion.parsing import safe_parse_expr


def nn(*names):
    return tuple(sp.Symbol(n, nonnegative=True) for n in names)


def parse(text, names):
    syms = nn(*names)
    return safe_parse_expr(text, syms), syms


# ---------------------------------------------------------------- one node kind at a time
U, = nn("u")


@pytest.mark.parametrize("expr,want", [
    (sp.Integer(3), "(3:ℝ)"),
    (sp.Integer(0), "(0:ℝ)"),
    (sp.Integer(-4), "(-4:ℝ)"),
    (sp.Rational(3, 4), "((3:ℝ) / (4:ℝ))"),
    (sp.Rational(-5, 3), "((-5:ℝ) / (3:ℝ))"),
    (U, "u"),
    (sp.Add(U, 1, evaluate=False), "(u + (1:ℝ))"),
    (sp.Mul(2, U, evaluate=False), "((2:ℝ) * u)"),
    (sp.Pow(U, 3, evaluate=False), "(u ^ (3:ℕ))"),
    (sp.Pow(U, -2, evaluate=False), "((1:ℝ) / (u ^ (2:ℕ)))"),
])
def test_each_node(expr, want):
    r = render_stmt(expr, (U,))
    assert r.expr_text == want
    assert r.prop == f"∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ {want}"


def test_n_ary_add_and_mul_keep_every_argument():
    x, y, z = nn("x", "y", "z")
    assert render_stmt(sp.Add(x, y, z, evaluate=False), (x, y, z)).expr_text == "(x + y + z)"
    assert render_stmt(sp.Mul(x, y, z, evaluate=False), (x, y, z)).expr_text == "(x * y * z)"


def test_binders_are_anonymous_and_in_declared_order():
    """n-1: no named hypotheses, so a symbol `hu` beside `u` shadows nothing."""
    u, hu = nn("u", "hu")
    r = render_stmt(u + hu, (u, hu))
    assert r.prop == "∀ (u hu : ℝ), 0 ≤ u → 0 ≤ hu → (0:ℝ) ≤ (hu + u)"
    assert r.symbols == ("u", "hu")


def test_a_declared_unused_symbol_is_still_bound():
    u, v = nn("u", "v")
    assert render_stmt(u, (u, v)).prop == "∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ u"


def test_zero_symbols_has_no_binders():
    """n-5: a constant expression."""
    r = render_stmt(sp.Rational(1, 2), ())
    assert r.prop == "(0:ℝ) ≤ ((1:ℝ) / (2:ℝ))"
    assert r.division_total is False


# ---------------------------------------------------------------- the K-0a goldens' inputs (sympy trees in the report)
GOLDENS = [
    ("(1 + u)/(u + 1) - 1/(u + 2)", ("u",),
     "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + ((-1:ℝ) * ((1:ℝ) / (((2:ℝ) + u) ^ (1:ℕ)))))", True),
    ("u - 1", ("u",), "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((-1:ℝ) + u)", False),
    ("(u - 1)**2", ("u",), "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (((-1:ℝ) + u) ^ (2:ℕ))", False),
    ("(u - 1)**2/(u + 1)", ("u",),
     "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (((1:ℝ) / (((1:ℝ) + u) ^ (1:ℕ))) * (((-1:ℝ) + u) ^ (2:ℕ)))", True),
    ("x**4*y**2 + x**2*y**4 + 1 - 3*x**2*y**2", ("x", "y"),
     "∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → (0:ℝ) ≤ ((1:ℝ) + ((x ^ (2:ℕ)) * (y ^ (4:ℕ))) + ((x ^ (4:ℕ)) * (y ^ (2:ℕ)))"
     " + ((-3:ℝ) * (x ^ (2:ℕ)) * (y ^ (2:ℕ))))", False),
    ("x**2 - x + 1", ("x",), "∀ (x : ℝ), 0 ≤ x → (0:ℝ) ≤ ((1:ℝ) + (x ^ (2:ℕ)) + ((-1:ℝ) * x))", False),
    ("1 + u", ("u",), "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)", False),
    ("3/4*u - 2", ("u",), "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((-2:ℝ) + (((3:ℝ) / (4:ℝ)) * u))", False),
]


@pytest.mark.parametrize("text,names,want,div", GOLDENS, ids=[g[0] for g in GOLDENS])
def test_golden_inputs(text, names, want, div):
    expr, syms = parse(text, names)
    r = render_stmt(expr, syms)
    assert r.prop == want
    assert r.division_total is div


def test_division_total_exactly_when_a_negative_power_is_present():
    u, = nn("u")
    assert render_stmt(sp.Rational(1, 3) * u, (u,)).division_total is False       # a rational is not division
    assert render_stmt(u ** 5 + 1, (u,)).division_total is False
    assert render_stmt(1 + 1 / (u + 1) ** 3, (u,)).division_total is True
    assert render_stmt((u + 1) ** -1, (u,)).division_total is True


# ---------------------------------------------------------------- refusals (INPUT_REFUSED upstream)
@pytest.mark.parametrize("make", [
    lambda u: sp.Float(1.5) * u,
    lambda u: sp.sin(u),
    lambda u: sp.sqrt(u),                                        # Pow with a non-integer exponent
    lambda u: u ** sp.Rational(3, 2),
    lambda u: u ** u,
    lambda u: sp.I * u,
    lambda u: sp.oo + u,
    lambda u: sp.nan,
    lambda u: sp.zoo,
    lambda u: sp.pi * u,
    lambda u: sp.E + u,
    lambda u: u + sp.Symbol("v", nonnegative=True),            # undeclared
    lambda u: sp.Abs(u - 1),
], ids=["float", "function", "sqrt", "pow-rational", "pow-symbolic", "I", "oo", "nan", "zoo", "pi", "E",
        "undeclared", "Abs"])
def test_refused_nodes(make):
    u, = nn("u")
    with pytest.raises(RenderRefused):
        render_stmt(make(u), (u,))


@pytest.mark.parametrize("syms", [
    (sp.Symbol("theorem", nonnegative=True),),                  # keyword
    (sp.Symbol("u", nonnegative=True), sp.Symbol("u", nonnegative=True)),   # duplicate
    (sp.Symbol("u", real=True),),                               # not the nonnegative domain
    (sp.Symbol("u"),),
    (sp.Symbol("a.b", nonnegative=True),),                      # a binder must be one component
    (sp.Symbol("u'", nonnegative=True),),
    (sp.Symbol("α", nonnegative=True),),
    (sp.Symbol("__X__", nonnegative=True),),
])
def test_refused_symbols(syms):
    with pytest.raises(RenderRefused):
        render_stmt(syms[0], syms)


def test_refusal_is_a_value_error():
    assert issubclass(RenderRefused, ValueError)
