"""K-3 K3-4: R2's witness, a function of the symbol count alone (K3_SHEET v0.2 F-8 and its step table; bb's K3-1
review n-2: one source, so the zoo's t_r2 row imports the product function).

kernel.render_ref.r2_witness(n) is `⟨0, …, 0, le_rfl, …, le_rfl, trivial⟩` (n zeros, n `le_rfl`, then `trivial`) for
n >= 1 symbols, and None for 0 (no antecedent, so no witness). It never carries user text: the same for every symbol
name and expression of an arity, from a fixed alphabet, and in none of the three module texts (Stmt, Cert, Tie): it
belongs to the vacuity check's own callback (K3-5 wires it), never to what the kernel checks. With no Lean."""
from __future__ import annotations

import pytest
import sympy as sp

import k3_zoo_v3 as z3
from telperion.kernel import render_ref
from telperion.kernel.assemble import assemble
from telperion.kernel.render_ref import r2_witness, render_stmt

CERT = """/- telperion 0.1.6 | family goal | input-hash d202b31cb207ecfd
   DO NOT EDIT BY HAND -/

import Mathlib
"""
TAC = "first\n  | (intro x1 h1; exact TelperionK.goal.goal x1 h1)"


@pytest.mark.parametrize("n,want", [(0, None), (1, "⟨0, le_rfl, trivial⟩"), (2, "⟨0, 0, le_rfl, le_rfl, trivial⟩"),
                                    (3, "⟨0, 0, 0, le_rfl, le_rfl, le_rfl, trivial⟩")])
def test_the_exact_texts(n, want):
    assert r2_witness(n) == want


@pytest.mark.parametrize("bad", [-1, True, 1.0, "2"])
def test_only_a_natural_count(bad):
    with pytest.raises(ValueError):
        r2_witness(bad)


def test_the_formula_and_the_alphabet():
    for n in range(1, 7):
        w = r2_witness(n)
        assert w == "⟨" + ", ".join(["0"] * n + ["le_rfl"] * n + ["trivial"]) + "⟩"
        assert set(w) <= set("⟨⟩0, le_rfl trivial"), w


def _syms(*names):
    return tuple(sp.Symbol(n, nonnegative=True) for n in names)


ARITY_CASES = {
    1: [(lambda u: u + 1, ("u",)), (lambda a: a ** 3 - 2 * a, ("a",)), (lambda hu: 1 / (hu + 2), ("hu",))],
    2: [(lambda u, v: u * v, ("u", "v")), (lambda x, y: x ** 2 + y ** 2 - x * y, ("x", "y")),
        (lambda p, q: (p + q) / (q + 1), ("p", "q"))],
    3: [(lambda u, v, w: u * v * w, ("u", "v", "w")), (lambda a, b, c: a + b + c - 1, ("a", "b", "c"))],
}


@pytest.mark.parametrize("n", sorted(ARITY_CASES))
def test_the_witness_depends_on_the_arity_alone(n):
    """F-8: the same text for every symbol name and expression of a given arity (the alphabet test keeps any symbol
    name out of it)."""
    got = set()
    for f, names in ARITY_CASES[n]:
        syms = _syms(*names)
        r = render_stmt(f(*syms), syms)
        assert len(r.symbols) == n
        w = r2_witness(len(r.symbols))
        got.add(w)
    assert got == {r2_witness(n)}


@pytest.mark.parametrize("n", [1, 2, 3])
def test_the_witness_is_in_no_module_text(n):
    """F-8: the witness is the vacuity check's, never in the Stmt, Cert or Tie text the kernel checks."""
    f, names = ARITY_CASES[n][0]
    syms = _syms(*names)
    m = assemble(render_stmt(f(*syms), syms).prop, CERT, TAC)
    w = r2_witness(n)
    assert all(w not in t for t in m.texts().values())
    assert all("le_rfl" not in t and "⟨0" not in t for t in m.texts().values())


def test_one_source():
    """bb n-2 (K3-1 review): the zoo's r2_witness is the product function itself."""
    assert z3.r2_witness is render_ref.r2_witness
