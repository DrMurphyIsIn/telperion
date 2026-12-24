"""R1C untyped statements (F-1): every numeral-only side of an emitted statement carries its type.

The note: arch/r2/r1c/UNTYPED_NOTE_v0.2_scratch.md (52ad1d3d); bb's FIT: REVIEW_R1C_UNTYPED_NOTE_v0.2_bb.md (053252aa):
Q-1 the helper and the standing row in this item (the gate's refusal a second commit); Q-2 DirectPolya's constant case
its own skeleton; Q-3 the six types; Q-4 the integrality gate's copy fixed in place, with a row that the two copies
write the same shape; Q-5 every flagged emitter named, the unread ones a list; Q-6 the base, C-2c's tip.

The finding (measured by the Lead): `prove '1/2' --json` returns PROVED with `0 ≤ (1) / (2)`, which Lean reads in the
natural numbers, so the check of it is empty.

The rows:
- the closed rule (tests/r1c_untyped_samples.py), with its controls;
- t-4, the standing row: no numeral typed by nothing in any emitter's sample statement (the 58 negative-control
  adapters' true twins and the six built samples); the emitters with no sample are the list NOT_READ, and a row holds
  the list exact; and every PRELUDE (bb's ruling 1 on the RED: a prelude is emitted text), found by the walk in
  r1c_untyped_samples.prelude_candidates, with ONE exception, named and pinned by the md5 of its exact text
  (EXCEPTIONS);
- x-1 and x-2 (bb's ruling on the addendum, (5)): the two further numeral-only templates (the root table's ramified
  face; the nat-root bracket's single-route facts), EXCEPTIONS pinned by the md5 of the template's source text, each
  met by a sample; the ramified one requires the certificate's refusal of every input that would truncate it;
- bb's (4) and S-1: the two refutation-registry patterns this item moves match their new lines and not the old ones;
- the next Lean block's three named samples (U12, U22, U25), each making exactly its appendix-A text;
- t-3, the identity row: every statement recorded as typed on the base tree stays byte-equal;
- t-2: every statement recorded as untyped now carries its emitter's stated type;
- t-5: the door's text for a constant goal carries the ascription; the door's words stay "certificate emitted, not
  kernel-checked"; a negative constant is refused with nothing emitted; zero is refused at the non-vacuity gate with
  nothing emitted, before and after (bb's ruling 2: zero stays out of this item);
- Q-4: ValuationFact's and the integrality gate's statements have one shape;
- the helper (expr.typed_side) and DirectPolya's constant skeleton (polya_nonneg_const).
No Lean is run: whether the new texts BUILD is the next Lean block's (its rows are registered in the RED console)."""
from __future__ import annotations

import hashlib
import importlib
import json
import re
from pathlib import Path

import pytest
import sympy as sp

import r1c_untyped_samples as S

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "tests" / "fixtures" / "r1c_untyped" / "statements_at_6bf69b75.json"
RECORD_MD5 = "00bd199b17b60d4a7a44fd40cb76a717"
#: bb's Q-3: the type each emitter's claim is about (the note's section 2)
STATED_TYPE = {"DirectPolyaEmitter": "ℝ", "IdentityEmitter": "ℝ", "SpacingTailBoundEmitter": "ℚ",
               "PadicValuationEmitter": "ℤ", "AffineLedgerEmitter": "ℝ", "FiniteDecideEmitter": "ℤ",
               "IntegralityGateEmitter": "ℤ"}
#: bb's Q-5: the emitters of emitter_sensitivity.REGISTRY with NO sample here (no negative-control adapter, not
#: built below): the standing row does not read them. An emitter that gains a sample leaves this list (the row below).
NOT_READ = (
    "AchievabilityClosureEmitter", "AdmissibleTupleEmitter", "AffineParamEndpointEmitter", "AlgebraicBracketEmitter",
    "AnnulusCountEmitter", "ArgumentPrincipleEmitter", "AutocorrSupportEmitter", "BCDerivReEmitter", "BCSplitEmitter",
    "BaezDuarteEmitter", "BagchiRecurrenceEmitter", "BernsteinEmitter", "BilinearBoxEmitter",
    "BilinearCornerBoxEmitter", "BoxLocalizationEmitter", "BoxResidueSumEmitter", "BoxRobustEmitter",
    "BraggAmplitudeEmitter", "CaseDispatchAssemblyEmitter", "CauchyDerivBoundEmitter", "CauchySchwarzEmitter",
    "CavityExchangeEmitter", "CoefficientMassEmitter", "ComparabilityEnvelopeEmitter", "ContinuousBarrierEmitter",
    "CustomAssemblyEmitter", "DefectWitnessEmitter", "DichotomyGlueEmitter", "DiscreteMomentEmitter",
    "DiskCoordBoundsEmitter", "EnclosureIntervalFoldEmitter", "EndpointGeomCapEmitter", "EntirePartBoundEmitter",
    "FarPoleSumEmitter", "FinitePrefixAbsorptionEmitter", "FullArgumentPrincipleEmitter", "GevreyMajorantEmitter",
    "GradedConvolutionEmitter", "HalfPlaneDiskEmitter", "HerglotzLowerEmitter", "HyperbolicityEmitter",
    "InterlacingEmitter", "IntervalBracketEmitter", "JensenPolynomialHyperbolicityEmitter", "JensenZeroCountEmitter",
    "LFunctionProductEmitter", "LatticeBoxEmitter", "LeakageDictionaryEmitter", "LeeYangStablePairEmitter",
    "LehmerPairEmitter", "LogConcaveSinglePointEmitter", "LogConvexInterpEmitter", "LogDerivRegionCoreEmitter",
    "LogEpsOptimizeEmitter", "LogProductBoundEmitter", "LowOrderTailEmitter", "MagnitudeSplitBoundEmitter",
    "MaxModulusEmitter", "MonomialLadderEmitter", "MultilinearPerturbationEmitter", "PSDFormEmitter",
    "ParametricHolomorphyEmitter", "PartitionCompositionEmitter", "PerSizeDominanceSweepEmitter",
    "PolyExpAbsorptionEmitter", "PolyGeomClosureEmitter", "PolyaZerosEmitter", "PolytopeMaxMonotoneEmitter",
    "PolytopeMomentEmitter", "PowerTowerEmitter", "PseudoExpectationDualityEmitter", "QuadraticIrrationalEmitter",
    "RankTraceScalarEmitter", "RatioTelescopeEmitter", "RayleighGramEmitter", "RectArgumentPrincipleEmitter",
    "RectWindingEmitter", "RecursionClosureEmitter", "ReflectionHalvingEmitter", "RegularWordEmitter",
    "ReparamAdapterEmitter", "RobinGrowthEmitter", "RpowBudgetEmitter", "ScaleInvarianceEmitter",
    "SelfInversiveRigidityEmitter", "SeparableConvexExtremumEmitter", "SlitLoopWindingZeroEmitter",
    "SphereBoundEmitter", "SqrtRootEliminationEmitter", "SturmPositiveEmitter", "SubdivisionGlueEmitter",
    "SymmetricQuadFormEmitter", "TailNatEmitter", "TangentSumEmitter", "TightCapEnclosureEmitter",
    "TwoPointMomentEmitter", "TwoRowSolveEmitter", "TwoScaleSeparationEmitter", "UnimodalMaxEmitter",
    "UnitModulusSOSEmitter", "VarMapAdapterEmitter", "WindingBoxZeroEmitter", "WindingCountEmitter",
    "XiLineZerosEmitter", "Xor3MomentPSDEmitter", "_TuringBandEmitter",
)
#: bb's ruling 1 on the RED: a prelude statement whose numerals are MEANT as another type than the one an emitter states
#: is not ascribed; its entry states the type intended and is pinned to the md5 of the declaration's exact text
#: (r1c_untyped_samples.declaration_text): a lemma that changes loses its exception and must be read again.
EXCEPTIONS = {
    "isWitness_two_two_other_conjuncts": {
        "where": "emit_quadratic_order_root_table.py, the ported prelude (built at the pin, census)",
        "md5": "2e4180d17ebbe12ce31ec4852c3644e5",
        "type": "ℕ",
        "why": "natural numbers intended: every numeral in it is meant as a natural number (IsWitness is over ℕ), "
               "and Lean's default gives exactly that; an ascription would change measured bytes for no change of "
               "meaning",
    },
}

_SAMPLES: dict = {}


def samples() -> dict:
    if not _SAMPLES:
        _SAMPLES.update(S.all_samples())
    return _SAMPLES


def record() -> dict:
    return json.loads(RECORD.read_text(encoding="utf-8"))["statements"]


SAMPLE_NAMES = sorted(json.loads(RECORD.read_text(encoding="utf-8"))["statements"])


# ---------------------------------------------------------------- the closed rule and its controls
CAUGHT = {
    "constant_polya": "theorem t (u : ℝ) (hu : 0 ≤ u) :\n    0 ≤ (1) / (2) := by\n  positivity\n",
    "identity": "theorem t : (1 / 2) = (1 / 2) := by norm_num\n",
    "valuation": "theorem t : (9 ∣ 18) ∧ ¬ (27 ∣ 18) := by decide\n",
    "under_a_binder": "theorem t : ∀ v ∈ T, 3 ≤ 5 := by decide\n",
    "example": "example : 2 + 2 = 4 := rfl\n",
}
PASSES = {
    "ascribed": "theorem t (u : ℝ) (hu : 0 ≤ u) :\n    0 ≤ ((1) / (2) : ℝ) := by norm_num\n",
    "a_symbol": "theorem t (u : ℝ) (hu : 0 ≤ u) :\n    0 ≤ 1 + u := by positivity\n",
    "a_function": "theorem t : Real.log (7 / 16) ≤ (-8 / 10) := by norm_num\n",
    "a_bound_variable": "theorem t : ∀ v ∈ T, v ≤ 5 := by decide\n",
    "a_predicate": "theorem t : Nat.Prime 2 := by norm_num\n",
    "zero_ascribed": "theorem t : (0:ℝ) ≤ 1 := by norm_num\n",
    "in_a_comment": ("-- theorem fake : 0 ≤ 1 := by simp\n/- lemma fake2 : 1 = 1 -/\n"
                     "theorem t (x : ℝ) : 0 ≤ x ^ 2 := by positivity\n"),
}


@pytest.mark.parametrize("case", sorted(CAUGHT))
def test_rule_control_a_numeral_only_statement_is_caught(case):
    assert S.untyped(CAUGHT[case]) != []


@pytest.mark.parametrize("case", sorted(PASSES))
def test_rule_control_a_typed_statement_passes(case):
    assert S.untyped(PASSES[case]) == []


# ---------------------------------------------------------------- t-4 the standing row
@pytest.mark.parametrize("emitter", SAMPLE_NAMES)
def test_t4_no_numeral_typed_by_nothing(emitter):
    found = S.untyped(samples()[emitter])
    assert found == [], f"{emitter}: {found[:3]}"


def test_t4_the_unread_list_is_exact():
    """bb's Q-5: the gap is a list: every emitter of the registry is either sampled here or named in NOT_READ."""
    from telperion.emitter_sensitivity import REGISTRY
    assert not set(NOT_READ) & set(SAMPLE_NAMES), sorted(set(NOT_READ) & set(SAMPLE_NAMES))
    want = set(REGISTRY) - set(SAMPLE_NAMES)
    assert set(NOT_READ) == want, sorted(set(NOT_READ) ^ want)
    assert set(SAMPLE_NAMES) == set(samples())


def prelude_hits(text: str) -> list[tuple[str, str]]:
    """The closed rule over a prelude, less an EXCEPTION whose declaration's exact text has its pinned md5."""
    out = []
    for name, atom in S.untyped(text):
        ex = EXCEPTIONS.get(name)
        decl = S.declaration_text(text, name) if ex else None
        if ex and decl is not None and hashlib.md5(decl.encode("utf-8")).hexdigest() == ex["md5"]:
            continue
        out.append((name, atom))
    return out


PRELUDE_SOURCES = sorted(f"{m}:{n}" for m, n, _ in S.prelude_candidates())
_PRELUDES: dict = {}


def preludes() -> dict:
    if not _PRELUDES:
        _PRELUDES.update(S.prelude_texts()[0])
    return _PRELUDES


def _adapter_prelude_names() -> list[str]:
    import telperion.negctrl_adapters  # noqa: F401
    from telperion.negative_control_harness import registered_adapters
    return sorted(f"adapter:{n}" for n, a in registered_adapters().items() if a.prelude)


@pytest.mark.parametrize("source", PRELUDE_SOURCES + _adapter_prelude_names())
def test_t4_preludes_no_numeral_typed_by_nothing(source):
    texts = preludes()
    if source not in texts:
        pytest.skip("not text (the walk lists it; its value is not a string)")
    found = prelude_hits(texts[source])
    assert found == [], f"{source}: {found[:3]}"


def test_t4_the_prelude_exception_is_pinned_to_the_lemmas_exact_text():
    text = preludes()["telperion.emit_quadratic_order_root_table:_PRELUDE"]
    decl = S.declaration_text(text, "isWitness_two_two_other_conjuncts")
    assert decl is not None and hashlib.md5(decl.encode("utf-8")).hexdigest() == EXCEPTIONS[
        "isWitness_two_two_other_conjuncts"]["md5"]
    assert S.untyped(text) != [] and prelude_hits(text) == []
    assert sorted(EXCEPTIONS) == ["isWitness_two_two_other_conjuncts"]
    assert EXCEPTIONS["isWitness_two_two_other_conjuncts"]["type"] == "ℕ"


def test_t4_control_the_exceptions_text_changed_by_a_byte_loses_it():
    text = preludes()["telperion.emit_quadratic_order_root_table:_PRELUDE"]
    old = "0 * 0 ≤ 0 ^ 2 + 2 ∧"
    assert text.count(old) == 1
    assert prelude_hits(text.replace(old, "0 * 0 ≤ 0 ^ 2 + 3 ∧")) != []


def test_t4_the_walk_finds_the_preludes():
    """How the row finds them is the walk (r1c_untyped_samples); this holds it to the ones known today."""
    texts = preludes()
    for known in ("telperion.emit_quadratic_order_root_table:_PRELUDE", "telperion.emit_wz:WZ_PRELUDE",
                  "telperion.padic:SPLIT_LEMMA", "telperion.negative_control:FSTAR_PRELUDE",
                  "adapter:QuadraticOrderRootTableEmitter"):
        assert known in texts, known
    assert len(_adapter_prelude_names()) == 11


# ---------------------------------------------------------------- the two further numeral-only texts (bb, (5))
#: bb's ruling on the addendum, (5): two further numeral-only TEMPLATES, about natural numbers by their emitters' own
#: lemmas, are EXCEPTIONS as the prelude lemma is: named, the type stated, pinned by the md5 of the template's source
#: text (an f-string literal inside the named function, read from the module's source by the AST). A changed template
#: has no literal of the pinned md5 and loses its exception. x-1: each is LIVE, met by a sample
#: (r1c_untyped_samples.exception_samples). x-2: the ramified face's subtraction is the integer one only because the
#: certificate refuses the inputs that would truncate it, so that exception also REQUIRES the refusal.
TEMPLATE_EXCEPTIONS = {
    "ramified_face": {"module": "emit_quadratic_order_root_table", "function": "_face_statement",
                      "md5": "d7e16437011637f6e37f5069f1470128", "type": "ℕ", "samples": ("ramified",),
                      "requires": "x2_refusal",
                      "why": "the face is over t c : ℕ (the prelude's RAMIFIED face) and feeds D.ramified_of_dvd, a "
                             "lemma over naturals; t in {0, 1} and c >= 1 make 4 * c - t ^ 2 >= 3 (x-2)"},
    **{f"single_{i}": {"module": "emit_nat_root_bracket_table", "function": "_single_facts", "md5": m, "type": "ℕ",
                       "samples": s, "why": "the two ℕ facts exactly as the prelude lemmas' hypotheses state them "
                                            "(its docstring); the prelude lifts them to ℝ; only ^ and *, no subtraction"}
       for i, (m, s) in enumerate((
           ("244588472b4fd950ecdad5f558c5f9e4", ("single_int_neg",)),   # L^q * num^p ≤ S^q
           ("d686b4725e76a8a4fe97b1a86e1fe6de", ("single_int_neg",)),   # S^q ≤ U^q * num^p
           ("d72f90d67b53dda5494d09864d5ded2a", ("single_int_pos",)),   # L^q ≤ num^p * S^q
           ("1296fa0574ff1008a5e79e21bd24f35c", ("single_int_pos",)),   # num^p * S^q ≤ U^q
           ("ef67a616bf3565cb9d30ca706cd1e38c", ("single_rat_neg",)),   # L^q * num^p ≤ den^p * S^q
           ("48532388e9a61114244274fd7e506f24", ("single_rat_neg",)),   # den^p * S^q ≤ U^q * num^p
           ("524662fe45fa6fd3dc406b3edf6aef22", ("single_rat_pos",)),   # L^q * den^p ≤ num^p * S^q
           ("90e3afa77764238842ea8bd000f212e7", ("single_rat_pos",)),   # num^p * S^q ≤ U^q * den^p
       ), start=1)},
}
#: x-2: inputs whose ramified face would truncate in ℕ (t ^ 2 > 4 * c), each refused by the certificate
TRUNCATING = ((3, 1), (5, 6), (1, 0), (2, 0))
_EXCEPTION_SAMPLES: dict = {}


def exception_samples() -> dict:
    if not _EXCEPTION_SAMPLES:
        _EXCEPTION_SAMPLES.update(S.exception_samples())
    return _EXCEPTION_SAMPLES


def _template_literals(module: str, function: str) -> list[str]:
    import ast
    src = (ROOT / "src" / "telperion" / f"{module}.py").read_text(encoding="utf-8")
    fn = [n for n in ast.walk(ast.parse(src)) if isinstance(n, ast.FunctionDef) and n.name == function]
    assert len(fn) == 1, (module, function)
    return [ast.get_source_segment(src, n) for n in ast.walk(fn[0]) if isinstance(n, ast.JoinedStr)]


def _template_shape(literal: str) -> re.Pattern:
    """The atom shape of an f-string literal: its text with each {field} read as a natural numeral."""
    assert literal.startswith('f"') and literal.endswith('"'), literal
    return re.compile(re.sub(r"\\\{\w+\\\}", r"\\d+", re.escape(literal[2:-1])))


def _x2_refusal() -> bool:
    from telperion.emit_quadratic_order_root_table import quadratic_order_root_table_certificate
    for t, c in TRUNCATING:
        try:
            quadratic_order_root_table_certificate(t, c, [2])
        except ValueError as e:
            if "REFUSED" in str(e) and ("t must be" in str(e) or "c must be" in str(e)):
                continue
        return False
    return True


def _live_exceptions(pins: dict | None = None) -> dict:
    """{entry: shape} for each entry whose template literal of the pinned md5 is in its function's source today, and
    whose required refusal (x-2) holds."""
    out = {}
    for name, ex in (pins or TEMPLATE_EXCEPTIONS).items():
        lits = [x for x in _template_literals(ex["module"], ex["function"])
                if hashlib.md5(x.encode("utf-8")).hexdigest() == ex["md5"]]
        if len(lits) == 1 and (ex.get("requires") != "x2_refusal" or _x2_refusal()):
            out[name] = _template_shape(lits[0])
    return out


def template_hits(text: str, pins: dict | None = None) -> list[tuple[str, str]]:
    """The closed rule, less an atom whose shape is a live template exception's (one outer pair of parentheses aside)."""
    live = _live_exceptions(pins)
    out = []
    for name, atom in S.untyped(text):
        bare = atom[1:-1] if atom.startswith("(") and atom.endswith(")") else atom
        if not any(sh.fullmatch(bare) for sh in live.values()):
            out.append((name, atom))
    return out


def test_x1_the_template_exceptions_are_pinned_to_their_source_text():
    assert sorted(_live_exceptions()) == sorted(TEMPLATE_EXCEPTIONS) and len(TEMPLATE_EXCEPTIONS) == 9
    assert {ex["type"] for ex in TEMPLATE_EXCEPTIONS.values()} == {"ℕ"}


@pytest.mark.parametrize("entry", sorted(TEMPLATE_EXCEPTIONS))
def test_x1_the_standing_rule_meets_each_exception_and_the_exception_clears_it(entry):
    shape = _live_exceptions()[entry]
    for s in TEMPLATE_EXCEPTIONS[entry]["samples"]:
        text = exception_samples()[s]
        met = [a for _, a in S.untyped(text) if shape.fullmatch(a[1:-1] if a.startswith("(") and a.endswith(")") else a)]
        assert met, f"{entry}: the rule never meets this template in {s}"
        assert template_hits(text) == [], (s, template_hits(text)[:3])


def test_x1_control_a_template_changed_by_a_byte_loses_its_exception():
    pins = {k: dict(v, md5="0" * 32) if k == "ramified_face" else v for k, v in TEMPLATE_EXCEPTIONS.items()}
    assert template_hits(exception_samples()["ramified"], pins) != []
    assert sorted(_live_exceptions(pins)) == sorted(set(TEMPLATE_EXCEPTIONS) - {"ramified_face"})


def test_x2_the_certificate_refuses_every_input_that_would_truncate_the_ramified_face():
    from telperion.emit_quadratic_order_root_table import ALLOWED_T
    assert all(t * t > 4 * c for t, c in TRUNCATING)
    assert _x2_refusal()
    assert set(ALLOWED_T) == {0, 1} and min(4 * c - t * t for t in ALLOWED_T for c in range(1, 50)) == 3


def test_x2_control_without_the_refusal_the_ramified_exception_fails(monkeypatch):
    import telperion.emit_quadratic_order_root_table as Q
    text = exception_samples()["ramified"]          # built before the refusal is taken away
    monkeypatch.setattr(Q, "ALLOWED_T", (0, 1, 2, 3, 5))
    monkeypatch.setattr(Q, "quadratic_order_root_table_certificate",
                        lambda t, c, primes, **k: (t, c, primes))
    assert not _x2_refusal() and "ramified_face" not in _live_exceptions()
    assert template_hits(text) != []


# ---------------------------------------------------------------- t-3 the identity row and t-2 the stated type
def test_t3_the_record_is_pinned():
    assert hashlib.md5(RECORD.read_bytes()).hexdigest() == RECORD_MD5
    assert json.loads(RECORD.read_text(encoding="utf-8"))["made_at"].startswith("6bf69b75")


@pytest.mark.parametrize("emitter", SAMPLE_NAMES)
def test_t3_no_statement_typed_today_moves(emitter):
    live = S.statements(samples()[emitter])
    rec = record()[emitter]
    assert len(live) == len(rec), (len(live), len(rec))
    moved = [(r["name"], r["statement"], st) for r, (_, st) in zip(rec, live)
             if not r["untyped"] and st != r["statement"]]
    assert moved == [], moved[:2]


@pytest.mark.parametrize("emitter", sorted(STATED_TYPE))
def test_t2_each_statement_untyped_today_carries_its_stated_type(emitter):
    live = S.statements(samples()[emitter])
    rec = record()[emitter]
    was = [(r["name"], st) for r, (_, st) in zip(rec, live) if r["untyped"]]
    assert was, f"{emitter}: the record holds no untyped statement for it"
    missing = [(n, st) for n, st in was if f": {STATED_TYPE[emitter]})" not in st]
    assert missing == [], missing[:2]


# ---------------------------------------------------------------- t-5 the door for a constant goal
def _door(target: str) -> dict:
    from telperion import tactic
    return tactic.discharge(target, "u")


def test_t5_the_doors_text_for_a_constant_goal_carries_the_ascription():
    r = _door("1/2")
    assert r["aux_lemma"] and S.untyped(r["aux_lemma"]) == [], S.untyped(r["aux_lemma"] or "")
    assert "((1) / (2) : ℝ)" in r["aux_lemma"]


def test_t5_the_doors_words_for_a_constant_goal_stay_certificate_emitted_not_kernel_checked():
    """The plain door runs no Lean, so its words stay CERTIFICATE_EMITTED, not kernel-checked; the kernel door's
    KERNEL_CHECKED for this goal was measured in a local Lean block in the pinned environment (2026-12-24), not by
    this call."""
    r = _door("1/2")
    assert (r["verdict"], r["label"], r["certificate_emitted"], r["kernel_checked"], r["kernel_stage"]) == (
        "PROVED", "CERTIFICATE_EMITTED", True, False, "not_run")


def test_t5_a_negative_constant_is_refused_and_nothing_is_emitted():
    """bb's carry: the bound on the finding today; it passes at RED and stays."""
    r = _door("-1/2")
    assert r["proved"] is False and r["certificate_emitted"] is False and r["aux_lemma"] is None, r
    assert r["verdict"] == "FALSE", r["verdict"]
    from telperion.prove import prove_goal
    res = prove_goal(sp.Rational(-1, 2), ())
    assert res.proved is False and res.lean is None and res.verdict == "FALSE", (res.verdict, res.detail)


def test_t5_zero_is_refused_at_the_gate_and_nothing_is_emitted_before_and_after():
    """bb's ruling 2 on the RED: zero stays out of this item; the fix must not move it."""
    r = _door("0")
    assert (r["verdict"], r["proved"], r["certificate_emitted"], r["aux_lemma"]) == (
        "GATE_ERROR", False, False, None), (r["verdict"], r["detail"][:200])
    assert "NonVacuityError" in r["detail"], r["detail"][:200]


# ---------------------------------------------------------------- Q-4 the two copies of ValuationFact's shape
def _shape(statement: str) -> str:
    return re.sub(r"\d+", "N", statement)


def test_q4_valuationfact_and_the_integrality_gates_copy_write_one_shape():
    gate = [st for name, st in S.statements(samples()["IntegralityGateEmitter"]) if name.endswith("_valuation")]
    vf = [st for _, st in S.statements(samples()["PadicValuationEmitter"])]
    assert len(gate) == 1 and len(vf) == 1, (gate, vf)
    assert _shape(gate[0]) == _shape(vf[0]), (gate[0], vf[0])


# ---------------------------------------------------------------- the helper (bb's Q-1)
def _helper():
    return getattr(importlib.import_module("telperion.expr"), "typed_side")


def test_helper_ascribes_a_numeral_only_side_with_the_stated_type():
    assert _helper()("(1) / (2)", "ℝ", numeral_only=True) == "((1) / (2) : ℝ)"


def test_helper_leaves_a_side_with_a_symbol_byte_equal():
    assert _helper()("1 + u", "ℝ", numeral_only=False) == "1 + u"


def test_helper_refuses_a_numeral_only_side_with_no_stated_type():
    from telperion.lean import TemplateError
    with pytest.raises(TemplateError):
        _helper()("(1) / (2)", None, numeral_only=True)


# ---------------------------------------------------------------- Block 2's named samples (bb's (5) on its sheet)
#: The next Lean block's appendix-A rows whose NEW text had no call to make it (bb's first read of sheet v0.4b, (5)):
#: row id -> (the NEW statement, its tactic, the theorem's name where the row names one), byte for byte from the sheet.
APPENDIX_A = {
    "U12": ("((9 : ℤ) ∣ -18) ∧ ¬ ((27 : ℤ) ∣ -18)", "norm_num", None),
    "U22": ("((-3) : ℤ) ≤ 5", "decide", None),
    "U25": ("((23 : ℤ) ∣ 621) ∧ ¬ ((529 : ℤ) ∣ 621)", "decide", "v23_621"),
}


def test_block2_samples_are_the_three_rows():
    assert sorted(S.block2_samples()) == sorted(APPENDIX_A)


@pytest.mark.parametrize("row", sorted(APPENDIX_A))
def test_block2_sample_makes_exactly_its_appendix_a_text(row):
    text = S.block2_samples()[row]
    statement, tactic, name = APPENDIX_A[row]
    (thm,) = S.statements(text)
    assert thm[1] == statement and (name is None or thm[0] == name), thm
    assert f"theorem {thm[0]} : {statement} := by {tactic}\n" in text, text[-300:]
    assert S.untyped(text) == []


# ---------------------------------------------------------------- the two registry patterns moved (bb (4), S-1)
#: bb's ruling (4) and its ruling on S-1: two refutation-registry patterns anchored on a line this item changes move
#: with their lines, NARROWLY: each new pattern is the old one with exactly the added text. (row, module, the line's
#: new text, its old text): the pattern matches the new source and does NOT match the source with the old text back.
MOVED_PATTERNS = (
    (("IntegralityGateEmitter", "{base}_valuation"), "emit_integrality_gate",
     'f"({dk} ∣ {vf.n}) ∧ ¬ ({dk1} ∣ {vf.n}) := by norm_num', 'f"({pk} ∣ {vf.n}) ∧ ¬ ({pk1} ∣ {vf.n}) := by norm_num'),
    (("FiniteDecideEmitter", "{prefix}"), "emit_finite_decide",
     'return f"¬ {_lean_atom(node.body, prefix, typed)}"', 'return f"¬ {_lean_atom(node.body, prefix)}"'),
)


@pytest.mark.parametrize("row", MOVED_PATTERNS, ids=lambda r: r[0][0])
def test_a_moved_registry_pattern_matches_the_new_line_and_not_the_old(row):
    import telperion.emitter_sensitivity as es
    key, module, new, old = row
    (r,) = [r for r in es.REFUTATION_REGISTRY if (r.emitter, r.name_pattern) == key]
    src = (ROOT / "src" / "telperion" / f"{module}.py").read_text(encoding="utf-8")
    assert src.count(new) == 1 and re.search(r.template_regex, src), key
    assert re.search(r.template_regex, src.replace(new, old)) is None, (key, "the pattern also matches the old line")


# ---------------------------------------------------------------- DirectPolya's constant skeleton (bb's Q-2)
def test_const_skeleton_exists_and_closes_by_norm_num_with_no_rewrite():
    from telperion.emit import DirectPolyaEmitter
    from telperion.lean import DEFAULT_SKELETONS
    sk = DirectPolyaEmitter.CONST_SKELETON
    assert "0 ≤ «body»" in sk and "norm_num" in sk and "hkey" not in sk and "rw [" not in sk
    assert "polya_nonneg_const" not in DEFAULT_SKELETONS and sk not in DEFAULT_SKELETONS.values() and not [
        k for k in DEFAULT_SKELETONS if "const" in k]


def test_const_skeleton_is_what_a_constant_goal_emits():
    text = samples()["DirectPolyaEmitter"]
    assert "hkey" not in text and text.count("norm_num") >= 2, text[:400]


def test_a_goal_with_a_symbol_keeps_the_shared_skeleton():
    from telperion.certificates import polya_certify
    from telperion.emit import DirectPolyaEmitter
    u = sp.Symbol("u", nonnegative=True)
    text = S._one(DirectPolyaEmitter(), {"corners": (polya_certify((1 + u) / (u + 2), (u,)),)},
                  {"symbols": (u,)})
    assert "have hkey" in text and "positivity" in text and S.untyped(text) == []
