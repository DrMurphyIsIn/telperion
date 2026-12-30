"""R2 (K-2, K2_SHEET v0.3 section 3): the statement `prove --kernel` asks the kernel about, rendered from the PARSED
sympy expression by a closed walk over seven node kinds.

It shares nothing with the emitters but the parser and the sympy object (K2-a): its imports are sympy.core's classes
and trust.names, and tests/test_layers.py holds it to exactly that list. The domain is prove's: every symbol is a
nonnegative real, bound with an ANONYMOUS hypothesis (n-1), so a symbol named `hu` beside `u` cannot shadow one.

    ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ <expr>        (zero symbols: (0:ℝ) ≤ <expr>, no binders; n-5)

A negative power renders as `(1:ℝ) / ...`; Lean's `/` is total (x/0 = 0), so `division_total` is set and the
pipeline says so (n-4). Anything outside the table is refused (RenderRefused, INPUT_REFUSED upstream), and so is an
exponent beyond MAX_EXPONENT or an integer (or a rational's numerator or denominator) of more than MAX_INT_DIGITS
digits (bb p-1: refused at input, not left to the build).

A symbol declared positive (is_nonnegative is then True) is accepted and bound with `0 ≤ u`: the statement is then
over the closed domain, STRONGER than a positive domain asks, which is sound (bb p-2).

R2-1a a-1: `division_count` counts the negative powers rendered (the `rendered_operations` of a rendered provenance),
and RENDER_DIGEST pins R2's renderings of a fixed corpus (p-10): the sha256 of each corpus input's text, symbols,
prop and division_total, computed by tests/test_r2_1a_a1_render.py's `corpus_digest` over its CORPUS (the corpus is
text, which only the parser reads, and this module may import neither the parser nor hashlib: tests/test_layers.py).
A change to the renderings or to the corpus without the other fails that test; no version number is raised by hand."""
from sympy.core import Add, Expr, Integer, Mul, Pow, Rational, Symbol

from ..trust.names import check_name

MAX_EXPONENT = 10000
MAX_INT_DIGITS = 1000
_INT_LIMIT = 10 ** MAX_INT_DIGITS


class RenderRefused(ValueError):
    """The input is outside R2's grammar; nothing is rendered."""


#: R2's corpus digest (p-10; R2-1a a-1): see the module docstring
RENDER_DIGEST = "a10ab42b709b8bd6e6eb04341b758b3580e68ad4842c132ceb3e038a1c5de086"


class RenderedStmt:
    """`prop`: the text after `def stmt : Prop :=`; `expr_text`: the rendered expression; `symbols`: the binder
    names in declared order; `division_total`: a negative power (a Lean `/`) is present; `division_count` (R2-1a
    a-1): how many negative powers are rendered."""
    __slots__ = ("prop", "expr_text", "symbols", "division_total", "division_count")

    def __init__(self, prop: str, expr_text: str, symbols: tuple[str, ...], division_total: bool,
                 division_count: int = 0):
        self.prop, self.expr_text, self.symbols, self.division_total = prop, expr_text, symbols, division_total
        self.division_count = division_count

    def __repr__(self) -> str:
        return f"RenderedStmt({self.prop!r}, division_total={self.division_total})"


def _symbol_names(symbols) -> tuple[str, ...]:
    names = []
    for s in symbols:
        if type(s) is not Symbol:
            raise RenderRefused(f"not a plain symbol: {s!r}")
        if s.is_nonnegative is not True:
            raise RenderRefused(f"symbol {s.name!r} is not declared nonnegative (prove's domain)")
        try:
            parts = check_name(s.name)
        except ValueError as e:
            raise RenderRefused(f"symbol name refused: {e}") from None
        if len(parts) != 1:
            raise RenderRefused(f"symbol {s.name!r} is dotted; a binder is one component")
        if s.name in names:
            raise RenderRefused(f"symbol {s.name!r} is declared twice")
        names.append(s.name)
    return tuple(names)


def _render(e, declared: frozenset, neg: list) -> str:
    t = type(e)
    if isinstance(e, Rational):                                 # Integer (One, Zero, ...) is a Rational subclass
        if abs(int(e.p)) >= _INT_LIMIT or int(e.q) >= _INT_LIMIT:
            raise RenderRefused(f"an integer of more than {MAX_INT_DIGITS} digits")
        if isinstance(e, Integer):
            return f"({int(e)}:ℝ)"
        return f"(({int(e.p)}:ℝ) / ({int(e.q)}:ℝ))"
    if t is Symbol:
        if e not in declared:
            raise RenderRefused(f"undeclared symbol {e.name!r}")
        return e.name
    if t is Add:
        return "(" + " + ".join(_render(a, declared, neg) for a in e.args) + ")"
    if t is Mul:
        return "(" + " * ".join(_render(a, declared, neg) for a in e.args) + ")"
    if t is Pow:
        b, x = e.args
        if not isinstance(x, Integer):
            raise RenderRefused(f"exponent {x} is not an integer")
        n = int(x)
        if abs(n) > MAX_EXPONENT:
            raise RenderRefused(f"exponent {n} is beyond {MAX_EXPONENT}")
        if n >= 0:
            return f"({_render(b, declared, neg)} ^ ({n}:ℕ))"
        neg.append(True)
        return f"((1:ℝ) / ({_render(b, declared, neg)} ^ ({-n}:ℕ)))"
    raise RenderRefused(f"{t.__name__} is outside R2's grammar: {e}")


def render_stmt(expr: Expr, symbols) -> RenderedStmt:
    """R2's statement for `expr` over the declared nonnegative `symbols`; RenderRefused for anything outside it."""
    names = _symbol_names(symbols)
    neg: list = []
    body = _render(expr, frozenset(symbols), neg)
    if names:
        prop = (f"∀ ({' '.join(names)} : ℝ), " + "".join(f"0 ≤ {n} → " for n in names) + f"(0:ℝ) ≤ {body}")
    else:
        prop = f"(0:ℝ) ≤ {body}"
    return RenderedStmt(prop, body, names, bool(neg), len(neg))


def r2_witness(n: int) -> str | None:
    """K-3 K3-4 (K3_SHEET v0.2 F-8): the witness for R2's statement over `n` symbols, a function of the count alone:
    `⟨0, …, 0, le_rfl, …, le_rfl, trivial⟩` (n zeros, one `le_rfl` per `0 ≤ s` hypothesis, then `trivial`), None with
    no symbol (no antecedent, so no witness). It never carries a symbol name or the expression, and it belongs to the
    vacuity check's own callback, never to the Stmt, Cert or Tie text. ValueError unless `n` is a natural number."""
    if type(n) is not int or n < 0:
        raise ValueError(f"the symbol count must be a natural number, not {n!r}")
    if n == 0:
        return None
    return "⟨" + ", ".join(["0"] * n + ["le_rfl"] * n + ["trivial"]) + "⟩"
