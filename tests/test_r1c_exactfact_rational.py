"""A rational side under an integer type is REFUSED (R1C, backlog row 68, F-1; bb's class 6fb2ac51 and review ed94efa5;
EXACTFACT_NOTE v0.1).

The finding: the package exports ExactFactEmitter and int_expr_lean (telperion/__init__.py) with the type ℤ as their
default, and int_expr_lean wrote a Rational as `((p : ℤ) / q)`: integer division in Lean. So a true rational fact was
written as an integer statement: 1/3 ≤ 1/2 became `((1 : ℤ) / 3) ≤ ((1 : ℤ) / 2)`, which is 0 ≤ 0, a statement Lean
accepts and that is not the claim. bb's rule: a rational side under ℤ is REFUSED, by name; a caller who means a
rational fact states ℚ. The default stays ℤ.

Rows (each through the package's public export):
- R1-R5: the five spellings the untyped lane measured (M1-M5), each true in ℚ, emitted with the defaults: refused.
- R6: int_expr_lean itself, with its default, refuses a Rational.
- R7: the same fact stated in ℚ is written as it was: `((1 : ℚ) / 3) ≤ ((1 : ℚ) / 2) := by norm_num`.
- R8: integer facts are written byte for byte as before: the crux of tests/test_identity_facts.py, and the ExactFact
  negative-control adapter's two twins, md5-equal to the census corpus (row 16).
- LIVENESS: the export's defaults are ℤ and norm_num (a changed default is seen here).
- CONTROLS: a Rational in a later factor, as a power's base, and under ℕ, is refused; integer sides pass unchanged;
  with the writer as it was before this item, the row sees the defect.

Limits: the rule reads a sympy Rational in the side's expression tree; a side spelled some other way (text, a float)
is not read here; Lean is not run (the twin, the ℚ text built and its false twin not, waits for a Lean block)."""
from __future__ import annotations

import hashlib

import pytest
import sympy as sp

from telperion import (
    ExactFactEmitter,
    GridSpec,
    InequalityFamily,
    LeanProfile,
    ValidationReport,
    certify,
    emit,
    fact_pow,
    int_expr_lean,
)

GREEN = ValidationReport(checks=(("stub", True),))
REFUSED = r"rational side under (ℤ|ℕ) refused"
R = sp.Rational
#: The untyped lane's five spellings (EXACTFACT_RATIONAL_READ v0.1, section 3), each true in ℚ:
#: id -> (lhs, rel, rhs, the certified target, the text the defaults wrote before this item).
SPELLINGS = {
    "M1": (sp.Add(R(1, 2), R(1, 2), evaluate=False), "=", sp.Integer(1), sp.Integer(0),
           "((1 : ℤ) / 2) + (1 / 2) = (1 : ℤ) := by norm_num"),
    "M2": (R(1, 3), "≤", R(1, 2), R(1, 6), "((1 : ℤ) / 3) ≤ ((1 : ℤ) / 2) := by norm_num"),
    "M3": (R(1, 3), "<", R(1, 2), R(1, 6), "((1 : ℤ) / 3) < ((1 : ℤ) / 2) := by norm_num"),
    "M4": (sp.Mul(R(3, 2), sp.Integer(2), evaluate=False), "=", sp.Integer(3), sp.Integer(0),
           "((3 : ℤ) / 2) * 2 = (3 : ℤ) := by norm_num"),
    "M5": (sp.Mul(sp.Integer(2), R(3, 2), evaluate=False), "=", sp.Integer(3), sp.Integer(0),
           "(2 : ℤ) * (3 / 2) = (3 : ℤ) := by norm_num"),
}
#: The census corpus's ExactFact twins (CORPUS.tsv e71eae30, row 16).
CORPUS_16 = {"true": "55241610d4d7c0f18bb52a204658bab6", "forged": "1dfb846ca3259faf0a8bf9312c298779"}


def _emit(lhs, rel, rhs, target, **kw) -> str:
    fam = InequalityFamily(name="Fact", symbols=(), grid=GridSpec([("i", [0])]), lean_name=lambda pt: "t",
                           target=lambda pt: target)
    res = emit(certify(fam), LeanProfile(), [ExactFactEmitter(spelling=lambda pt: (lhs, rel, rhs), **kw)], GREEN)
    return next(iter(res.files.values()))


# ---------------------------------------------------------------------------------------------- the rows
@pytest.mark.parametrize("mid", sorted(SPELLINGS))
def test_a_rational_side_under_an_integer_type_is_refused(mid):
    lhs, rel, rhs, target, _old = SPELLINGS[mid]
    with pytest.raises(ValueError, match=REFUSED):
        text = _emit(lhs, rel, rhs, target)
        print(f"{mid} emitted: {[ln for ln in text.splitlines() if ':= by' in ln]}")


def test_int_expr_lean_refuses_a_rational_under_its_default():
    with pytest.raises(ValueError, match=REFUSED):
        print(int_expr_lean(R(1, 3)))


def test_a_rational_fact_stated_in_Q_is_written_as_today():
    lhs, rel, rhs, target, _old = SPELLINGS["M2"]
    text = _emit(lhs, rel, rhs, target, type_ascription="ℚ")
    assert "theorem t : ((1 : ℚ) / 3) ≤ ((1 : ℚ) / 2) := by norm_num" in text


def test_integer_facts_are_written_byte_for_byte():
    lhs = sp.Mul(fact_pow(3, 317), fact_pow(2, 81), evaluate=False)
    rhs = fact_pow(23, 129)
    fam = InequalityFamily(name="Crux", symbols=(), grid=GridSpec([("i", [0])]), lean_name=lambda pt: "s_tail_crux",
                           target=lambda pt: rhs.doit() - lhs.doit())
    res = emit(certify(fam), LeanProfile(), [ExactFactEmitter(spelling=lambda pt: (lhs, "≤", rhs), tactic="decide")],
               GREEN)
    crux = next(iter(res.files.values()))
    assert "theorem s_tail_crux : (3 : ℤ) ^ 317 * 2 ^ 81 ≤ (23 : ℤ) ^ 129 := by decide" in crux
    import telperion.negctrl_adapters  # noqa: F401 - registers every adapter
    from telperion.negative_control import _splice_prelude
    from telperion.negative_control_harness import registered_adapters
    (ad,) = [a for a in registered_adapters().values() if a.emitter_name == "ExactFactEmitter"]
    got = {}
    for kind, make, thm in (("true", ad.make_true_cert, "negctrl_true_twin"),
                            ("forged", ad.make_false_cert, "negctrl_forged_false")):
        text = _splice_prelude(f"{ad.imports_line}\n{ad.emit_call(make(), thm)}\n", ad.prelude)
        got[kind] = hashlib.md5(text.encode("utf-8")).hexdigest()
    assert got == CORPUS_16


def test_liveness_the_export_defaults_are_Z_and_norm_num():
    import inspect
    e = ExactFactEmitter()
    assert (e.type_ascription, e.tactic) == ("ℤ", "norm_num")
    assert inspect.signature(int_expr_lean).parameters["type_ascription"].default == "ℤ"


# ---------------------------------------------------------------------------------------------- controls
def test_control_a_rational_in_a_later_factor_is_refused():
    with pytest.raises(ValueError, match=REFUSED):
        print(int_expr_lean(sp.Mul(sp.Integer(2), R(3, 2), evaluate=False)))


def test_control_a_rational_power_base_is_refused():
    with pytest.raises(ValueError, match=REFUSED):
        print(int_expr_lean(sp.Pow(R(1, 2), sp.Integer(2), evaluate=False)))


def test_control_a_rational_under_N_is_refused():
    with pytest.raises(ValueError, match=REFUSED):
        print(int_expr_lean(R(1, 3), "ℕ"))


def test_control_integer_sides_pass_unchanged():
    assert int_expr_lean(sp.Integer(-5)) == "(-5 : ℤ)"
    assert int_expr_lean(sp.Mul(fact_pow(2, 10), sp.Integer(3), evaluate=False)) == "(2 : ℤ) ^ 10 * 3"


def _old_int_expr_lean(e, type_ascription="ℤ"):
    """emit_facts.int_expr_lean as it was before this item (train4 a21e12b0, :108-130), verbatim but the name."""
    from telperion.expr import rat_lean

    def rec(e, top=False):
        if e.is_Integer:
            return f"({int(e)} : {type_ascription})" if top else str(int(e))
        if e.is_Rational:
            return f"(({e.p} : {type_ascription}) / {e.q})" if top else rat_lean(e)
        if e.is_Pow:
            base, exp = e.args
            if not (exp.is_Integer and exp >= 0):
                raise ValueError(f"non-natural exponent in fact: {e}")
            return f"{rec(base, top)} ^ {int(exp)}"
        if e.is_Mul:
            parts = [rec(a, top=(i == 0)) for i, a in enumerate(e.args)]
            return " * ".join(parts)
        if e.is_Add:
            return " + ".join(rec(a, top=(i == 0)) for i, a in enumerate(e.args))
        raise ValueError(f"unsupported node in exact fact: {e.func}")

    return rec(e, top=True)


def test_control_the_old_writer_is_seen(monkeypatch):
    """With the writer as it was, M2 is emitted as the measured ℤ text, not refused: the row sees the defect."""
    import telperion.emit_facts as ef
    monkeypatch.setattr(ef, "int_expr_lean", _old_int_expr_lean)
    lhs, rel, rhs, target, old = SPELLINGS["M2"]
    assert f"theorem t : {old}" in _emit(lhs, rel, rhs, target)
