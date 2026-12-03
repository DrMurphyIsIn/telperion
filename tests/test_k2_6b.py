"""K-2 K2-6b: bb's review of K2-0..K2-6 at 6d0ab46 (REVIEW_K2_0_6_6d0ab46_bb, 8f0cc216), G-1..G-3 and nits p-1, p-6.

- G-1: a name component begins with a LETTER (`_`, `__`, `_root_`, `_x` refused); the term words that cannot be
  binders are in LEAN_KEYWORDS.
- G-2: words that run code or reach the network at BUILD time are on validate's deny lists, refused anywhere
  (each planted at a line start and indented in a proof).
- G-3: `set_option maxHeartbeats N` / `maxRecDepth N` need 1 <= N <= the limit (0 means no limit).
- p-1: R2 refuses a huge exponent or integer at input, before any build.
- p-6: the re-assembly's header never holds an import line, so the first `import Mathlib` is ours."""
from __future__ import annotations

import pytest
import sympy as sp

from telperion.kernel.render_ref import MAX_EXPONENT, MAX_INT_DIGITS, RenderRefused, render_stmt
from telperion.kernel.validate import COMMAND_KEYWORDS, K1A_TOKENS, ModuleRefused, validate_module
from telperion.trust.names import LEAN_KEYWORDS, check_name

R = "0123456789abcdef"
NS = "TelperionK.goal"
CERT = """/- header -/

import Mathlib

namespace TelperionK.goal

theorem goal (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 + u := by
  have hkey : 1 + u = 1 + u := by
    ring
  rw [hkey]
  positivity

end TelperionK.goal
"""


def cert_ok(text):
    return validate_module(text, "cert", rand=R, namespace=NS)


# ---------------------------------------------------------------- G-1
@pytest.mark.parametrize("name", ["_", "__", "_root_", "_x", "a._b", "_root_.goal", "TelperionK._", "x.__y"])
def test_g1_a_component_must_begin_with_a_letter(name):
    with pytest.raises(ValueError):
        check_name(name)


@pytest.mark.parametrize("name", ["a_", "a__b", "x_1", "A.b_"])
def test_g1_underscores_after_the_first_letter_pass(name):
    assert check_name(name) == tuple(name.split("."))


TERM_WORDS = ("sorry admit calc for return try catch finally unless mut nomatch nofun suffices using extends omit "
              "include forall exists this").split()


@pytest.mark.parametrize("word", TERM_WORDS)
def test_g1_term_words_are_keywords(word):
    assert word in LEAN_KEYWORDS
    with pytest.raises(ValueError):
        check_name(word)
    with pytest.raises(ValueError):
        check_name(f"Foo.{word}")


@pytest.mark.parametrize("sym", ["_", "this", "sorry"])
def test_g1_reaches_r2_symbols(sym):
    with pytest.raises(RenderRefused):
        s = sp.Symbol(sym, nonnegative=True)
        render_stmt(s, (s,))


# ---------------------------------------------------------------- G-2
G2_TOKENS = ("native bv_decide ofReduceBool reduceBool reduceNat trustCompiler polyrith include_str simproc "
             "simproc_decl dsimproc dsimproc_decl builtin_simproc").split()
G2_COMMANDS = ("alias notation3 meta omit include binder_predicate unif_hint add_aesop_rules seal recall proof_wanted "
               "suppress_compilation compile_inductive library_note").split()


def test_g2_words_are_in_the_data_lists():
    assert set(G2_TOKENS) <= set(K1A_TOKENS)
    assert set(G2_COMMANDS) <= set(COMMAND_KEYWORDS)


@pytest.mark.parametrize("word", G2_TOKENS + G2_COMMANDS)
@pytest.mark.parametrize("where", ["indented", "line start"])
def test_g2_each_word_refused(word, where):
    line = f"{word} x"
    if where == "indented":
        text = CERT.replace("  rw [hkey]\n", f"  have : True := by {line}\n  rw [hkey]\n")
    else:
        text = CERT.replace("\nend TelperionK.goal", f"\n{line}\n\nend TelperionK.goal")
    with pytest.raises(ModuleRefused):
        cert_ok(text)


@pytest.mark.parametrize("line", ["decide +native", "decide (config := {native := true})", "exact Lean.ofReduceBool",
                                  "exact Lean.reduceBool true", "exact Lean.trustCompiler", "native_decide"])
def test_g2_the_native_forms_are_refused_as_components(line):
    with pytest.raises(ModuleRefused):
        cert_ok(CERT.replace("  rw [hkey]\n", f"  have : True := by {line}\n  rw [hkey]\n"))


@pytest.mark.parametrize("tok", ["nativeX", "Meta_ish", "aliasing", "includes", "seal_x"])
def test_g2_longer_tokens_are_not_the_words(tok):
    assert cert_ok(CERT.replace("  rw [hkey]\n", f"  have := {tok}\n  rw [hkey]\n")) == ("TelperionK.goal.goal",)


def test_g2_words_in_comments_pass():
    assert cert_ok(CERT.replace("/- header -/", "/- header: polyrith meta include_str native -/"))


# ---------------------------------------------------------------- G-3
@pytest.mark.parametrize("opt,good", [("maxHeartbeats 0", False), ("maxRecDepth 0", False), ("maxHeartbeats 1", True),
                                      ("maxRecDepth 1", True), ("maxHeartbeats 400000", True),
                                      ("maxHeartbeats 00", False), ("maxHeartbeats 0400000", True)])
def test_g3_option_value_between_one_and_the_limit(opt, good):
    text = CERT.replace("  rw [hkey]\n", f"  set_option {opt} in\n  rw [hkey]\n")
    if good:
        assert cert_ok(text)
    else:
        with pytest.raises(ModuleRefused):
            cert_ok(text)


# ---------------------------------------------------------------- p-1
U = sp.Symbol("u", nonnegative=True)


def test_p1_bounds_are_stated():
    assert MAX_EXPONENT == 10000 and MAX_INT_DIGITS == 1000


@pytest.mark.parametrize("expr", [
    sp.Pow(U, 10 ** 9, evaluate=False), sp.Pow(U, -(10 ** 9), evaluate=False), sp.Pow(U, MAX_EXPONENT + 1, evaluate=False),
    sp.Integer(10 ** 100000) * U, sp.Integer(-(10 ** 100000)) + U, sp.Rational(1, 10 ** 1000) * U,
    sp.Integer(10 ** MAX_INT_DIGITS) + U,
], ids=["exp-1e9", "exp-neg-1e9", "exp-limit+1", "int-1e5-digits", "int-neg", "rational-q", "int-limit"])
def test_p1_huge_exponent_or_integer_is_refused(expr):
    with pytest.raises(RenderRefused):
        render_stmt(expr, (U,))


def test_p1_the_limits_themselves_pass():
    assert render_stmt(sp.Pow(U, MAX_EXPONENT, evaluate=False), (U,)).expr_text == f"(u ^ ({MAX_EXPONENT}:ℕ))"
    big = 10 ** MAX_INT_DIGITS - 1
    assert render_stmt(sp.Integer(big) + U, (U,)).expr_text.startswith("((" + "9" * MAX_INT_DIGITS + ":ℝ)")


# ---------------------------------------------------------------- p-6
def test_p6_the_reassembly_header_holds_no_import_line(monkeypatch):
    from telperion.kernel import assemble as A
    monkeypatch.setattr(A, "draw_rand", lambda: R)
    m = A.assemble("(0:ℝ) ≤ (1:ℝ)", CERT, "first\n  | (exact le_of_le_of_eq TelperionK.goal.goal (by ring))")
    text, _block = A.reassemble(m, olean_sha256="a" * 64)
    header = text[:text.index("-/") + 2]
    assert not any(ln.lstrip().startswith("import") for ln in header.split("\n"))
    assert text.index("import Mathlib\n") > len(header)
