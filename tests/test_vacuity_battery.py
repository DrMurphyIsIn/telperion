"""Vacuity battery, S2 (Python side, no Lean): spec VACUITY_SPEC v0.11 (+ bb's amendments (a) and (b)).

Columns computed here: V1 (text audit), V2 (derived from the registry + the per-instance Gate B result), V5 and V8
(text checks), the SHAPE (head symbol of the elaborated conclusion, cross-checked with the refutation registry), V3
for a refutation (from its K3 record), V4 / V4' on a refutation, V9 for a prelude theorem (declared table only), and
the LABEL. Columns F, V3 (ordinary), V4, V6, V7 come from Lean-side probe records (S3); here they are inputs. The zoo
plants one case per column; a truth-table test pins the label rule R1 with an independent restatement.

The registry tests read the emitter TEMPLATES: every registry row's regex must match its emitter's source (anchored
by text, never by line number), and the REVERSE scan finds every theorem template whose statement carries False, ¬
(also as the escape \\u00ac) or ∉ at paren depth 0 and requires it to be a registry row or a reasoned allowlist entry.
"""
from __future__ import annotations

import ast
import itertools
import re
from pathlib import Path

import pytest

from telperion import emitter_sensitivity as es
from telperion.vacuity_battery import (
    LIMITS_TEXT,
    PRELUDE_V9_DECLARED,
    K3Record,
    Row,
    decide_shape,
    derive_v2,
    derive_v2_for,
    derive_v3,
    derive_v3_premises,
    derive_v4,
    derive_v4p,
    derive_v9_prelude,
    label,
    v1_text,
    v5_text,
    v8_text,
)

SRC = Path(es.__file__).resolve().parent

# ---------------------------------------------------------------- the zoo (one planted case per column)

REFLEXIVE = "theorem t_refl : (2 : ℕ) = 2 := rfl\n"
RING_IDENTITY = "theorem t_ring (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n"
EMPTY_DOMAIN = "theorem t_fin0 (f : Fin 0 → ℕ) : ∀ i : Fin 0, f i = 7 := fun i => i.elim0\n"
STUB_DEF = "def StubP : Prop := True\n\ntheorem t_stub : StubP := trivial\n"
GENUINE = "theorem t_gen (x : ℝ) (hx : 0 < x) : 0 < x ^ 2 := by positivity\n"


def test_V1_catches_reflexive():
    assert v1_text(REFLEXIVE) == {"t_refl": "VACUOUS[text]"}


def test_V1_text_misses_ring_identity_by_design():
    """TRUSTED_FLOOR Finding 1: the text check's located gap; V2/V7 are the columns that catch it."""
    assert v1_text(RING_IDENTITY) == {"t_ring": "PASS[text]"}


def test_V5_catches_empty_domain():
    assert v5_text(EMPTY_DOMAIN) == {"t_fin0": "VACUOUS[text]"}


def test_V5_genuine_is_pass_and_bounded_unknown_is_unchecked():
    assert v5_text(GENUINE) == {"t_gen": "PASS[text]"}          # no bounded or finite binder at all
    assert v5_text("theorem t_b (n : ℕ) : ∀ k ∈ Finset.range n, k < n := by simp\n") == {"t_b": "UNCHECKED[text]"}


@pytest.mark.parametrize("stmt", ["(f : Fin (k - k) → ℕ) : True", "∀ x ∈ Finset.Icc 5 3, x = 0",
                                  "∀ x : {n : ℕ // n < 0}, x.1 = 7", "∀ x ∈ (S : Set ℕ), x = 0"])
def test_B2_V5_unsettled_binders_are_unchecked_not_pass(stmt):
    """bb B-2: text cannot settle these; PASS means only 'no bounded or finite binder at all'."""
    assert v5_text(f"theorem t_u {stmt} := sorry\n") == {"t_u": "UNCHECKED[text]"}


def test_V8_catches_stub_definition():
    assert v8_text(STUB_DEF) == {"t_stub": "VACUOUS[text]"}
    assert v8_text(GENUINE) == {"t_gen": "UNCHECKED[text]"}      # bb B-2: text mode is VACUOUS or UNCHECKED only


@pytest.mark.parametrize("src", ["abbrev StubQ : Prop := True\n\ntheorem t_q : StubQ := trivial\n",
                                 "def StubR := True\n\ntheorem t_r : StubR := trivial\n"])
def test_B2_V8_other_stub_forms_caught_or_unchecked(src):
    out = list(v8_text(src).values())[0]
    assert out in ("VACUOUS[text]", "UNCHECKED[text]")


def test_V2_derived_from_registry():
    sens = next(n for n, s in es.REGISTRY.items()
                if s.stance == es.CERTIFICATE_SENSITIVE and s.neg_control.kind == es.NEG_CONTROL_ADAPTER)
    assert derive_v2(sens, True) == "PASS[gateB]"
    assert derive_v2(sens, False) == "VACUOUS[gateB]"
    assert derive_v2(sens, None) == "OPEN[gateB not run]"            # Gate B not run on this instance
    structural = next(n for n, s in es.REGISTRY.items() if s.stance == es.STRUCTURALLY_NONVACUOUS)
    assert derive_v2(structural, None).startswith("NOT_APPLICABLE(")
    assert derive_v2(None, None) == "NOT_APPLICABLE(no certificate)"  # vendored theorem (spec 2b)


def test_V2_open_for_declared_unwired():
    unwired = es.neg_control_unwired_emitters()
    if not unwired:
        pytest.skip("no DECLARED_UNWIRED emitter in the registry")
    assert derive_v2(unwired[0], True) == "OPEN[declared_unwired]"     # an adapter is possible but not built: never PASS


def test_V2_unknown_emitter_refused():
    with pytest.raises(KeyError):
        derive_v2("NoSuchEmitter", True)


# ---------------------------------------------------------------- the label (rule R1)

F_OK = "NOT_REFUTED[plausible, seed=271828]"
F_UNSEARCHED = "UNSEARCHED(no Testable instance)"
FULL = dict(F=F_OK, V1="PASS[elab]", V2="PASS[gateB]", V3="PROBE_ONLY", V4="WITNESSED", V5="PASS[elab]",
            V6="-", V7="-", V8="PASS[elab]", V9="UNCONDITIONAL",
            emitter="InfeasibilityEmitter")     # X-1: PASS[gateB] needs an emitter (no emitter = no Gate B)


def test_genuine_hypothesised_theorem_reaches_full_label():
    assert label(Row("t_gen", **FULL)) == "verified, non-vacuous | UNCONDITIONAL"


@pytest.mark.parametrize("f", ["REFUTED", "REFUTED(evaluated)", "REFUTED(kernel-checked)",
                               "REFUTED(evaluated; kernel check failed: timeout)"])
def test_refuted_outranks_everything(f):
    assert label(Row("t", **{**FULL, "F": f})).startswith("FALSE (refuted)")


@pytest.mark.parametrize("f", ["REFUTED(evaluated)", "REFUTED(kernel-checked)",
                               "REFUTED(evaluated; kernel check failed: F+: the value `x` of n does not parse)"])
@pytest.mark.parametrize("base", ["FULL", "REF"])
def test_H1_refuted_label_prints_the_f_value_in_full(f, base):
    """bb H-1 (S3 sheet v0.2 §2): the refuted label says WHICH REFUTED it is, on both shapes."""
    row = {"FULL": FULL, "REF": REF}[base]
    assert label(Row("t", **{**row, "F": f, "V9": "CONDITIONAL(GRH)"})) == f"FALSE (refuted) | F: {f} | CONDITIONAL(GRH)"


def test_conditional_always_printed():
    out = label(Row("t", **{**FULL, "V9": "CONDITIONAL(GRH; LLS Lemma 2.5)"}))
    assert out == "verified; non-vacuity CONDITIONAL on: GRH; LLS Lemma 2.5"   # bb B-1


def test_B1_undeclared_conditionality_blocks():
    out = label(Row("t", **{**FULL, "V9": "UNDECLARED"}))
    assert out.startswith("kernel-checked; open:") and "V9" in out


def test_flags_do_not_block_but_are_printed():
    out = label(Row("t", **{**FULL, "V6": "FLAG(conclusion provable alone)"}))
    assert out.startswith("verified, non-vacuous") and "V6=FLAG" in out


@pytest.mark.parametrize("col,val", [("V1", "VACUOUS"), ("V2", "OPEN"), ("V2", "VACUOUS"), ("V3", "VACUOUS"),
                                     ("V3", "inconclusive"), ("V3", "NOT_RUN"), ("V4", "PROBE_ONLY"),
                                     ("V5", "UNCHECKED[text]"), ("V5", "VACUOUS[text]"), ("V8", "VACUOUS[text]"),
                                     ("V8", "UNCHECKED[text]"), ("F", "NOT_RUN"), ("F", "inconclusive"),
                                     ("F", "ERROR"), ("V9", "UNDECLARED")])
def test_each_open_column_blocks_the_label(col, val):
    out = label(Row("t", **{**FULL, col: val}))
    assert out.startswith("kernel-checked; open:") and col in out


# ---------------------------------------------------------------- F values (spec v0.10 §2e)

def test_not_refuted_carries_its_method():
    """§2e: NOT_REFUTED carries its method. A bare NOT_REFUTED (no method) is not the clean value and stays open."""
    assert label(Row("t", **{**FULL, "F": "NOT_REFUTED[plausible, seed=7]"})) == \
        "verified, non-vacuous | UNCONDITIONAL"
    out = label(Row("t", **{**FULL, "F": "NOT_REFUTED"}))
    assert out.startswith("kernel-checked; open:") and "F=NOT_REFUTED" in out


def test_z_unsearched_is_non_gating_and_printed_inside_the_label():
    """§2e: UNSEARCHED never prints as NOT_REFUTED, does not block, and sits INSIDE the label text."""
    out = label(Row("z_unsearched", **{**FULL, "F": F_UNSEARCHED}))
    assert out == "verified, non-vacuous | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL"
    assert "NOT_REFUTED" not in out
    out = label(Row("z_unsearched", **{**FULL, "F": F_UNSEARCHED, "V9": "CONDITIONAL(GRH)"}))
    assert out == "verified; non-vacuity CONDITIONAL on: GRH | F: UNSEARCHED(no Testable instance)"
    out = label(Row("z_unsearched", **{**FULL, "F": F_UNSEARCHED, "V3": "NOT_RUN"}))
    assert out.startswith("kernel-checked; open: V3=NOT_RUN") and "F: UNSEARCHED(no Testable instance)" in out


# ---------------------------------------------------------------- the refutation registry (spec v0.11 §2f)

def test_refutation_shaped_set_is_gone():
    """bb B-1/B-2: the per-emitter set was wrong in unit and content; the registry by emitted theorem kind replaces it."""
    assert not hasattr(es, "REFUTATION_SHAPED")


def test_registry_rows_are_well_formed():
    keys = [(r.emitter, r.name_pattern) for r in es.REFUTATION_REGISTRY]
    assert len(keys) == len(set(keys)), "duplicate (emitter, name pattern) key"
    for r in es.REFUTATION_REGISTRY:
        assert r.value in (es.REFUTATION_ALWAYS, es.REFUTATION_NEVER, es.REFUTATION_DATA_DEPENDENT), r
        assert r.emitter in es.REGISTRY, (r, "emitter unknown to the sensitivity registry")
        assert r.module.startswith("emit_") and (SRC / f"{r.module}.py").is_file(), r
        if r.value == es.REFUTATION_ALWAYS:
            assert r.form in (es.FALSE_FORM, es.NOT_FORM), (r, "an ALWAYS row names its form")
        if r.value == es.REFUTATION_DATA_DEPENDENT:
            assert r.reason.strip(), (r, "a DATA_DEPENDENT row carries a reason")
            assert r.form is None
        if r.prelude:
            assert r.value == es.REFUTATION_ALWAYS and "{" not in r.name_pattern, (r, "prelude rows are fixed names")
            # U-1: a prelude row stores its EXACT qualified declaration name and matches only that
            assert r.lean_name and "{" not in r.lean_name and r.lean_name.endswith(r.name_pattern.split(".")[-1]), r
        elif r.lean_name is not None:
            assert "{" in r.lean_name, (r, "a non-prelude lean_name is a pattern (the file's namespace is a parameter)")


def test_registry_row_regexes_match_their_emitter_source():
    """Text-anchored, never by line number: each row's regex must match the template in that emitter's source file."""
    for r in es.REFUTATION_REGISTRY:
        text = (SRC / f"{r.module}.py").read_text(encoding="utf-8")
        assert re.search(r.template_regex, text), (r.emitter, r.name_pattern, "regex does not match the source")


def test_B1_real_nullstellensatz_is_registered_NEVER():
    row = es.refutation_row("RealNullstellensatzEmitter", "rn_7")
    assert row is not None and row.value == es.REFUTATION_NEVER
    assert decide_shape("Eq", "RealNullstellensatzEmitter", "rn_7") == "ordinary"
    assert decide_shape("False", "RealNullstellensatzEmitter", "rn_7").startswith("DISCREPANCY(")


def test_data_dependent_keys_are_pinned():
    assert es.data_dependent_keys() == {
        ("FiniteDecideEmitter", "{prefix}"),
        ("PreorderingMultiplierEmitter", "{name}"),
    }


def test_false_form_rows_are_the_three_certificate_refutations():
    false_form = {(r.emitter, r.name_pattern) for r in es.REFUTATION_REGISTRY
                  if r.value == es.REFUTATION_ALWAYS and r.form == es.FALSE_FORM and not r.prelude}
    assert false_form == {("InfeasibilityEmitter", "{inst.lean_name}"), ("SOSRefutationEmitter", "{inst.lean_name}"),
                          ("OrderBalanceEmitter", "{base}")}
    for emitter, _ in false_form:
        assert es.REGISTRY[emitter].stance == es.CERTIFICATE_SENSITIVE


PRELUDE_QUALIFIED = {   # U-1: the exact qualified names, as elaborated inside each prelude's namespaces
    "bd_neg_refutes": "bd_neg_refutes", "bagchi_recurrence_refutes": "bagchi_recurrence_refutes",
    "lehmer_neg_refutes": "lehmer_neg_refutes", "robin_neg_refutes": "robin_neg_refutes",
    "li_neg_refutes_rh": "li_neg_refutes_rh", "bragg_below_floor_refutes_rh": "bragg_below_floor_refutes_rh",
    "weil_negative_refutes_rh": "weil_negative_refutes_rh",
    "not_form_eq_prime": "QuadraticOrderRoot.not_form_eq_prime",
    "not_isWitness_two_two": "QuadraticOrderRoot.not_isWitness_two_two",
    "not_dvd_exponent": "QuadraticOrderRoot.QuadInt.not_dvd_exponent",
    "not_absNorm_eq_of_no_root": "QuadraticOrderRoot.not_absNorm_eq_of_no_root",
    "QuadInt.not_absNorm_eq_of_no_root": "QuadraticOrderRoot.QuadInt.not_absNorm_eq_of_no_root",
}


def test_prelude_rows_cover_the_survey():
    prelude = {r.name_pattern: r.lean_name for r in es.REFUTATION_REGISTRY if r.prelude}
    assert prelude == PRELUDE_QUALIFIED


# The Lean text each prelude row is read from (module, zero-argument function returning the text).
PRELUDE_TEXT_SOURCES = {
    "emit_baez_duarte": "baez_duarte_refutation_atom_lean", "emit_bagchi_recurrence": "bagchi_refutation_atom_lean",
    "emit_lehmer_pair": "lehmer_refutation_atom_lean", "emit_robin_growth": "robin_refutation_atom_lean",
    "emit_li_positivity": "li_refutation_atom_lean", "emit_bragg_floor": "bragg_below_floor_refutes_rh_lean",
    "emit_weil_form_enclosure": "weil_form_prelude_lean",
    "emit_quadratic_order_root_table": "quadratic_order_root_prelude_lean",
}
_NS = re.compile(r"^(namespace|end)\s+(\S+)\s*$", re.M)
_THM = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(?:theorem|lemma)\s+(\S+)", re.M)


def qualified_theorem_names(lean_text: str) -> set[str]:
    """Every theorem's fully qualified name in a Lean text, tracking `namespace X` / `end X` (sections do not qualify)."""
    events = sorted([(m.start(), "ns", m.group(1), m.group(2)) for m in _NS.finditer(lean_text)]
                    + [(m.start(), "thm", m.group(1), None) for m in _THM.finditer(lean_text)])
    stack: list[str] = []
    out: set[str] = set()
    for _, kind, a, b in events:
        if kind == "ns":
            if a == "namespace":
                stack.append(b)
            elif stack and stack[-1] == b:
                stack.pop()
        else:
            out.add(".".join(stack + [a]))
    return out


def test_U1_prelude_lean_names_are_read_from_the_prelude_text():
    """U-1 evidence: each prelude row's qualified name is a declaration of the prelude text, under its namespaces."""
    import importlib
    names_by_module = {mod: qualified_theorem_names(getattr(importlib.import_module(f"telperion.{mod}"), fn)())
                       for mod, fn in PRELUDE_TEXT_SOURCES.items()}
    assert "QuadraticOrderRoot.QuadInt.not_dvd_exponent" in names_by_module["emit_quadratic_order_root_table"]
    for r in es.REFUTATION_REGISTRY:
        if r.prelude:
            assert r.lean_name in names_by_module[r.module], (r.lean_name, "not a declaration of the prelude text")
            # and the unqualified or partly qualified spellings are NOT what the battery matches
            assert r.lean_name == PRELUDE_QUALIFIED[r.name_pattern]


def test_U2_prelude_includers_pinned_with_evidence():
    """U-2: PRELUDE_INCLUDERS {qualified prelude name -> includers} is pinned; each entry carries source evidence
    (a regex that must match the includer module's text). No emitter in src/telperion other than the owner writes or
    imports any of the seven preludes (only __init__ exports and the negative-control adapter), so it ships EMPTY."""
    assert es.PRELUDE_INCLUDERS == {}
    known = {r.lean_name for r in es.REFUTATION_REGISTRY if r.prelude}
    for name, includers in es.PRELUDE_INCLUDERS.items():
        assert name in known, name
        for inc in includers:
            assert inc.emitter in es.REGISTRY, inc
            text = (SRC / f"{inc.module}.py").read_text(encoding="utf-8")
            assert re.search(inc.evidence_regex, text), (inc, "no source evidence for this includer")


# ---- the REVERSE test: an independent reading of every emit_*.py template --------------------------------------
#
# A hit is a `theorem`/`lemma` header found in the string literals of an emit_*.py file (f-string placeholders kept
# as `{expr}`; escapes such as ¬ already decoded by the parser) whose statement (binders and type, up to `:=`)
# carries False, ¬ or ∉ at bracket depth 0. Bracket depth 0 keeps `(h : ¬ p)` hypotheses out and keeps `… → ¬ P`,
# `… → False`, `¬ (∀ …)`, `a ∉ s` and `A ∧ ¬ B` in. Limits (stated, not fixed): a statement assembled from a
# placeholder (`{guard}`, `{_lean_prop(prop, prefix)}`, `{stmt}`) or from a non-literal (`+ name +`) is read with the
# placeholder, so its False/¬ is invisible here; those kinds are registry rows anyway (RangeCompleteness bridge,
# FiniteDecide, PreorderingMultiplier obstruction). Templates outside src/telperion/emit_*.py (lean.py skeletons,
# ValuationFact.lean in emit_padic's helper) are out of scope.

_HDR = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(theorem|lemma)\s+(\S+)"
                  r"((?:(?!\n[ \t]*(?:theorem|lemma)\s).)*?):=", re.S | re.M)
_OPEN, _CLOSE = "([{⟨", ")]}⟩"
_KEYWORD_ONLY = re.compile(r"\s*(theorem|lemma)\s*")


def _string_nodes(tree: ast.AST) -> list[ast.AST]:
    nodes = [n for n in ast.walk(tree)
             if isinstance(n, ast.JoinedStr) or (isinstance(n, ast.Constant) and isinstance(n.value, str))]
    inner = {id(v) for n in nodes if isinstance(n, ast.JoinedStr) for v in ast.walk(n) if v is not n}
    nodes = [n for n in nodes if id(n) not in inner]
    # a bare "theorem" / "lemma" constant is a Python-side keyword check, not a template
    nodes = [n for n in nodes if not (isinstance(n, ast.Constant) and _KEYWORD_ONLY.fullmatch(n.value))]
    return sorted(nodes, key=lambda n: (n.lineno, n.col_offset))


def _text_of(node: ast.AST) -> str:
    if isinstance(node, ast.Constant):
        return node.value
    return "".join(v.value if isinstance(v, ast.Constant) else "{" + ast.unparse(v.value) + "}"
                   for v in node.values)


def _depth0_marks(s: str) -> set[str]:
    depth, found = 0, set()
    for i, ch in enumerate(s):
        if ch in _OPEN:
            depth += 1
        elif ch in _CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch in "¬∉":
                found.add(ch)
            elif s.startswith("False", i) and not (i and (s[i - 1].isalnum() or s[i - 1] == "_")) \
                    and not (i + 5 < len(s) and (s[i + 5].isalnum() or s[i + 5] == "_")):
                found.add("False")
    return found


def scan_refutation_templates() -> dict[tuple[str, str], set[str]]:
    """(module, theorem-name token) -> marks found at depth 0 in its statement, over every src/telperion/emit_*.py."""
    hits: dict[tuple[str, str], set[str]] = {}
    for path in sorted(SRC.glob("emit_*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        joined = "\n".join(_text_of(n) for n in _string_nodes(tree))
        for m in _HDR.finditer(joined):
            if len(m.group(3)) > 2000:          # a header runs to the next `:=`; this is not a statement
                continue
            marks = _depth0_marks(m.group(3))
            if marks:
                hits.setdefault((path.stem, m.group(2)), set()).update(marks)
    return hits


# Hits that are not emitted theorem kinds, each with its reason. Keyed like the scanner: (module, name token).
REVERSE_SCAN_ALLOWLIST: dict[tuple[str, str], str] = {
    ("emit_infeasible", "<name>"): "Python docstring sketch of the template (angle-bracket placeholder); the live "
                                   "template is the registry row (InfeasibilityEmitter, {inst.lean_name})",
    ("emit_sos_refutation", "<name>"): "docstring sketch; live template is (SOSRefutationEmitter, {inst.lean_name})",
    ("emit_integrality_gate", "<name>_valuation"): "docstring sketch of (IntegralityGateEmitter, {base}_valuation), "
                                                   "an ordinary `A ∧ ¬ B` (registered NEVER)",
    ("emit_padic", "<name>"): "docstring sketch of PadicValuationEmitter's `(p^k ∣ n) ∧ ¬ (p^(k+1) ∣ n)` (ordinary: "
                              "the ¬ sits under a top-level ∧); the live template is ValuationFact.lean, outside "
                              "emit_*.py",
    ("emit_preordering_multiplier", "<name>"): "docstring sketch of obstruction_refutation_lean; the live template "
                                               "is the DATA_DEPENDENT row (PreorderingMultiplierEmitter, {name})",
    ("emit_range_completeness", "<nm>"): "docstring sketch of the coverage theorem: `m ∉ <nm>_excl` is a PREMISE "
                                         "(`… → m ∉ excl → m ∈ list`), the conclusion `m ∈ list` is ordinary",
    ("emit_range_completeness", "<nm>_of_squarefree"): "docstring sketch of the consumer theorem; same premise "
                                                       "shape, ordinary conclusion",
    ("emit_single_crossing_ladder", "per"): "docstring prose (`theorem per pair, …`) that the scanner reads as a "
                                            "header; not a template",
}


def test_reverse_scan_every_template_with_False_Not_or_NotMem_is_registered_or_allowlisted():
    hits = scan_refutation_templates()
    # the scanner must actually see the templates (so an empty scan cannot pass vacuously)
    for anchor in [("emit_infeasible", "{inst.lean_name}"), ("emit_sos_refutation", "{inst.lean_name}"),
                   ("emit_order_balance", "{base}"), ("emit_twofreq_offline", "{name}"),
                   ("emit_box_localization", "hs1_PB"), ("emit_quadratic_order_root_table", "not_form_eq_prime"),
                   ("emit_leakage_dictionary", "{base}_not_completelyMultiplicative")]:
        assert anchor in hits, (anchor, "the reverse scan no longer sees this template")
    assert hits[("emit_twofreq_offline", "{name}")] == {"¬"}      # the ¬ escape is read as ¬
    registered = {(r.module, r.name_pattern) for r in es.REFUTATION_REGISTRY}
    uncovered = {k: sorted(v) for k, v in hits.items() if k not in registered and k not in REVERSE_SCAN_ALLOWLIST}
    assert not uncovered, f"templates with False/¬/∉ that are neither registry rows nor allowlisted: {uncovered}"
    for key, reason in REVERSE_SCAN_ALLOWLIST.items():
        assert reason.strip(), key
        assert key in hits, (key, "stale allowlist entry: the scanner no longer finds it")
    # every registry row that the scanner CAN see agrees with the scan on the form of the mark
    for r in es.REFUTATION_REGISTRY:
        marks = hits.get((r.module, r.name_pattern))
        if marks is None or r.value != es.REFUTATION_ALWAYS:
            continue
        assert ("False" in marks) == (r.form == es.FALSE_FORM), (r.emitter, r.name_pattern, marks, r.form)


# ---------------------------------------------------------------- shape (spec v0.11 §2f: head symbol + registry)

def test_decide_shape_head_symbol_rule():
    """The HEAD SYMBOL of the elaborated conclusion decides: False or Not count, nothing else (Ne does not)."""
    assert decide_shape("False", None) == "refutation(False-form)[elab only]"
    assert decide_shape("Not", None) == "refutation(Not-form)[elab only]"          # bb F-3: no emitter
    assert decide_shape("Ne", None) == "ordinary"                                    # z_ne: Ne is not unfolded
    assert decide_shape("Eq", None) == "ordinary"
    assert decide_shape("IsEmpty", None) == "ordinary"
    with pytest.raises(ValueError):
        decide_shape("", None)


def test_decide_shape_cross_checks_the_registry():
    assert decide_shape("False", "InfeasibilityEmitter", "inf_3") == "refutation(False-form)"
    assert decide_shape("False", "OrderBalanceEmitter", "ob_1") == "refutation(False-form)"
    assert decide_shape("Not", "SelfInversiveRigidityEmitter", "sir_p3_node") == "refutation(Not-form)"
    assert decide_shape("LE.le", "SOSEmitter", "sos_1") == "ordinary"                 # no rows: NEVER by default
    assert decide_shape("Eq", "InfeasibilityEmitter", "inf_3").startswith("DISCREPANCY(")
    assert decide_shape("False", "SOSEmitter", "sos_1").startswith("DISCREPANCY(")
    assert decide_shape("Not", "InfeasibilityEmitter", "inf_3").startswith("DISCREPANCY(")   # wrong FORM is a mismatch
    with pytest.raises(KeyError):
        decide_shape("False", "NoSuchEmitter", "t")
    with pytest.raises(ValueError):
        decide_shape("False", "InfeasibilityEmitter")              # rows exist for this emitter: the name is needed


def test_decide_shape_prefers_the_most_specific_name_pattern():
    """SelfInversive writes `{base}` (¬ …) beside `{base}_witness` (ordinary): the longer literal wins."""
    assert es.refutation_row("SelfInversiveRigidityEmitter", "sir_p3_witness").value == es.REFUTATION_NEVER
    assert es.refutation_row("SelfInversiveRigidityEmitter", "sir_p3_c1_eq").value == es.REFUTATION_NEVER
    assert es.refutation_row("SelfInversiveRigidityEmitter", "sir_p3").value == es.REFUTATION_ALWAYS
    assert decide_shape("Eq", "SelfInversiveRigidityEmitter", "sir_p3_witness") == "ordinary"
    assert decide_shape("Exists", "TwoFreqOfflineEmitter", "tf_2_offline_zero") == "ordinary"   # NEVER sibling
    assert decide_shape("Not", "TwoFreqOfflineEmitter", "tf_2_offline_zero").startswith("DISCREPANCY(")
    assert decide_shape("Not", "TwoFreqOfflineEmitter", "tf_2") == "refutation(Not-form)"
    assert es.refutation_row("RangeCompletenessEmitter", "rc_sound") is None            # unlisted sibling: NEVER
    assert es.refutation_row("RangeCompletenessEmitter", "rc_sqfBelow_of_squarefree").value == es.REFUTATION_ALWAYS


def test_decide_shape_data_dependent_uses_emit_metadata_or_says_so():
    assert decide_shape("Not", "FiniteDecideEmitter", "fd_1") == "refutation(Not-form)[elab; registry: data-dependent]"
    assert decide_shape("Eq", "FiniteDecideEmitter", "fd_1") == "ordinary[elab; registry: data-dependent]"
    assert decide_shape("Not", "FiniteDecideEmitter", "fd_1", emit_shape="Not-form") == "refutation(Not-form)"
    assert decide_shape("Eq", "FiniteDecideEmitter", "fd_1", emit_shape="ordinary") == "ordinary"
    assert decide_shape("Not", "FiniteDecideEmitter", "fd_1", emit_shape="ordinary").startswith("DISCREPANCY(")
    assert decide_shape("Eq", "FiniteDecideEmitter", "fd_1", emit_shape="Not-form").startswith("DISCREPANCY(")
    with pytest.raises(ValueError):
        decide_shape("Not", "FiniteDecideEmitter", "fd_1", emit_shape="refutation")       # not a shape word
    with pytest.raises(ValueError):
        decide_shape("False", "InfeasibilityEmitter", "inf_1", emit_shape="False-form")   # metadata only for DATA_DEPENDENT


def test_decide_shape_prelude_theorem_is_elab_only():
    """§2f: a library/prelude theorem in an emitted file prints [elab only]; the registry's form is still cross-checked."""
    assert decide_shape("Not", "BaezDuarteEmitter", "bd_neg_refutes") == "refutation(Not-form)[elab only]"
    assert decide_shape("False", "QuadraticOrderRootTableEmitter", "QuadraticOrderRoot.not_form_eq_prime") == \
        "refutation(False-form)[elab only]"
    assert decide_shape("False", "QuadraticOrderRootTableEmitter",
                        "QuadraticOrderRoot.QuadInt.not_absNorm_eq_of_no_root") == "refutation(False-form)[elab only]"
    assert decide_shape("Not", "QuadraticOrderRootTableEmitter", "QuadraticOrderRoot.QuadInt.not_dvd_exponent") == \
        "refutation(Not-form)[elab only]"
    # U-1: only the exact qualified name is the prelude theorem; other spellings fall to the emitter's own rows (none)
    for spelling in ("not_form_eq_prime", "QuadInt.not_dvd_exponent", "not_dvd_exponent", "X.QuadraticOrderRoot.not_form_eq_prime"):
        assert decide_shape("False", "QuadraticOrderRootTableEmitter", spelling) == \
            "DISCREPANCY(elab=refutation(False-form), registry=NEVER)", spelling
    assert decide_shape("Eq", "BaezDuarteEmitter", "bd_neg_refutes").startswith("DISCREPANCY(")
    assert decide_shape("LE.le", "BaezDuarteEmitter", "bd_7") == "ordinary"       # the emitter's own `{nm}` theorem


def test_z_notmem_is_not_form_and_z_ne_is_ordinary():
    """`1 ∉ s` elaborates to Not (head Not): refutation-shaped; `2 ≠ 3` is Ne: ordinary."""
    assert decide_shape("Not", "BoxLocalizationEmitter", "NoZerosInBox.hs1_PB") == "refutation(Not-form)"
    assert decide_shape("Not", "_TuringBandEmitter", "RHInBoxT_7.hs1PB") == "refutation(Not-form)"
    # the emitter writes `namespace {namespace}` first: the bare name is not what elaborates (no prefix matching)
    assert decide_shape("Not", "BoxLocalizationEmitter", "hs1_PB").startswith("DISCREPANCY(")
    assert decide_shape("Not", "BoxLocalizationEmitter", "NoZerosInBox.not_hs1_PB").startswith("DISCREPANCY(")
    assert decide_shape("Ne", None) == "ordinary"


# ---------------------------------------------------------------- V3 for a refutation (spec v0.9 / v0.11 §2f)

REC = K3Record(theorem="z_arrow", artifact_hash="a1b2c3", checker="lean4checker", exit_status=0)


def test_derive_v3_refutation_needs_a_k3_record_for_this_theorem_and_hash():
    v3 = derive_v3("refutation(False-form)", "PROBE_ONLY", "z_arrow", "a1b2c3", [REC])
    assert v3.V3 == "REFUTATION(kernel-checked)"
    assert v3.V3p == "PROBE_ONLY"                                   # the probe's own result, printed beside
    assert v3.K3 == "lean4checker exit 0 @ a1b2c3"                  # checker and exit status named
    assert derive_v3("refutation(False-form)", "PROBE_ONLY", "z_arrow", "a1b2c3", []).V3 == "OPEN(no kernel record)"
    assert derive_v3("refutation(False-form)", "PROBE_ONLY", "z_arrow", "ffffff", [REC]).V3 == "OPEN(no kernel record)"
    assert derive_v3("refutation(False-form)", "PROBE_ONLY", "other", "a1b2c3", [REC]).V3 == "OPEN(no kernel record)"
    failed = K3Record("z_arrow", "a1b2c3", "lean4checker", 1)
    assert derive_v3("refutation(False-form)", "PROBE_ONLY", "z_arrow", "a1b2c3", [failed]).V3 == \
        "OPEN(kernel record failed: lean4checker exit 1)"
    assert derive_v3("refutation(False-form)", "PROBE_ONLY", "z_arrow", "a1b2c3", [failed, REC]).V3 == \
        "OPEN(conflicting kernel records)"
    assert derive_v3("refutation(Not-form)[elab only]", "NOT_RUN", "z_arrow", "a1b2c3", [REC]).V3 == \
        "REFUTATION(kernel-checked)"


def test_derive_v3_ordinary_keeps_the_probe_value():
    v3 = derive_v3("ordinary", "VACUOUS", "t", "a1b2c3", [K3Record("t", "a1b2c3", "lean4checker", 0)])
    assert (v3.V3, v3.V3p, v3.K3) == ("VACUOUS", "-", "-")


def test_derive_v3_premises_decided_by_the_battery_from_the_telescope():
    """bb (a): N/A(no premises) when nothing precedes ¬Q; otherwise the premise probe's own value; Not-form only."""
    assert derive_v3_premises("refutation(Not-form)", has_premises=False, probe="NOT_RUN") == "N/A(no premises)"
    assert derive_v3_premises("refutation(Not-form)[elab only]", has_premises=True, probe="PROBE_ONLY") == "PROBE_ONLY"
    assert derive_v3_premises("refutation(Not-form)", has_premises=True, probe="VACUOUS") == "VACUOUS"
    assert derive_v3_premises("refutation(Not-form)", has_premises=True, probe="NOT_RUN") == "NOT_RUN"
    assert derive_v3_premises("refutation(False-form)", has_premises=True, probe="VACUOUS") == "-"
    assert derive_v3_premises("ordinary", has_premises=True, probe="PROBE_ONLY") == "-"


def test_v4_on_a_refutation_is_decided_by_the_battery():
    assert derive_v4("refutation(False-form)", "PROBE_ONLY") == "N/A(refutation)"
    assert derive_v4("refutation(Not-form)[elab only]", "WITNESSED") == "N/A(refutation)"
    assert derive_v4("ordinary", "PROBE_ONLY") == "PROBE_ONLY"
    assert derive_v4("ordinary", "N/A(refutation)") == "ERROR(N/A(refutation) on an ordinary shape)"


def test_N6_v4p_on_a_conditional_not_form_never_flags():
    flag = "FLAG(hypothesis hRH unsatisfiable alone)"
    assert derive_v4p("refutation(Not-form)[elab only]", "CONDITIONAL(RH)", flag) == "N/A(opaque Prop)"
    assert derive_v4p("refutation(Not-form)[elab only]", "CONDITIONAL(RH)", "UNSEARCHED") == "UNSEARCHED"
    assert derive_v4p("refutation(Not-form)", "UNCONDITIONAL", flag) == flag          # z_trivref keeps its FLAG
    assert derive_v4p("refutation(False-form)", "CONDITIONAL(RH)", flag) == flag
    assert derive_v4p("refutation(False-form)", "UNCONDITIONAL", "WITNESSED-EACH") == "WITNESSED-EACH"
    assert derive_v4p("ordinary", "UNCONDITIONAL", flag) == "-"


# ---------------------------------------------------------------- V9 for prelude theorems (declared table only)

def test_v9_prelude_from_the_declared_table_only():
    table = {"weil_negative_refutes_rh": "CONDITIONAL(Weil positivity direction hpos; RiemannHypothesis)",
             "not_isWitness_two_two": "UNCONDITIONAL"}
    assert derive_v9_prelude("weil_negative_refutes_rh", table) == \
        "CONDITIONAL(Weil positivity direction hpos; RiemannHypothesis)"
    assert derive_v9_prelude("not_isWitness_two_two", table) == "UNCONDITIONAL"
    assert derive_v9_prelude("bd_neg_refutes", table) == "UNDECLARED"
    # never inferred from hypothesis names: a statement with `hRH` is still UNDECLARED without a table entry
    assert derive_v9_prelude("bd_neg_refutes", table,
                             statement="{P : Prop} (hRH : P → dN2 < eps) (hbad : eps ≤ L) : ¬P") == "UNDECLARED"
    assert isinstance(PRELUDE_V9_DECLARED, dict)
    for v in PRELUDE_V9_DECLARED.values():
        assert v == "UNCONDITIONAL" or (v.startswith("CONDITIONAL(") and v.endswith(")"))


# ---------------------------------------------------------------- the refutation zoo (spec §2d, R6 additions)

REF = dict(F=F_OK, V1="PASS[elab]", V2="PASS[gateB]", V3="REFUTATION(kernel-checked)", V3p="PROBE_ONLY",
           V4="N/A(refutation)", V5="PASS[elab]", V6="-", V7="-", V8="PASS[elab]", V9="UNCONDITIONAL",
           shape="refutation(False-form)")
REF_NOT = {**REF, "shape": "refutation(Not-form)", "V3p": "-", "V3prem": "PROBE_ONLY"}


def test_z_infeas_reaches_verified_refutation():
    out = label(Row("z_infeas", **REF))
    assert out.startswith("verified refutation | UNCONDITIONAL") and "shape=refutation(False-form)" in out


def test_z_contra_ordinary_contradiction_stays_vacuous():
    out = label(Row("z_contra", **{**REF, "shape": "ordinary", "V3": "VACUOUS", "V3p": "-", "V4": "PROBE_ONLY"}))
    assert out.startswith("kernel-checked; open:") and "V3=VACUOUS" in out


def test_z_trivref_prints_the_v4p_flag_without_gating():
    out = label(Row("z_trivref", **REF, V4p="FLAG(hypothesis h unsatisfiable alone)"))
    assert out.startswith("verified refutation |") and "V4'=FLAG(hypothesis h unsatisfiable alone)" in out


def test_z_not_elab_only_with_no_certificate_reaches_the_label():
    out = label(Row("z_not", **{**REF_NOT, "shape": "refutation(Not-form)[elab only]",
                                "V2": "NOT_APPLICABLE(no certificate)", "V3prem": "N/A(no premises)"}))
    assert out.startswith("verified refutation |") and "[elab only]" in out and "V3[premises]=N/A(no premises)" in out


def test_z_noemit_prints_its_shape_elab_only():
    shape = decide_shape("False", None)
    out = label(Row("z_noemit", **{**REF, "shape": shape, "V2": "NOT_APPLICABLE(no certificate)"}))
    assert out.startswith("verified refutation |") and "shape=refutation(False-form)[elab only]" in out


def test_N3_elab_only_with_a_gate_b_pass_is_inconsistent_and_open():
    out = label(Row("t", **{**REF, "shape": "refutation(False-form)[elab only]"}))      # V2 = PASS[gateB], no emitter
    assert out.startswith("kernel-checked; open:") and "V2=PASS[gateB]" in out


def test_N2_v2_must_be_exactly_pass_gate_b():
    out = label(Row("t", **{**REF, "V2": "PASS[text]"}))
    assert out.startswith("kernel-checked; open:") and "V2=PASS[text]" in out
    out = label(Row("t", **{**REF, "V2": "NOT_APPLICABLE(no certificate)"}))             # emitter-produced: Gate B needed
    assert out.startswith("kernel-checked; open:") and "V2" in out


def test_z_arrow_k3_and_z_arrow_nok3():
    """The arrow-form refutation: WITH a K3 record for its current hash it reaches the label, its V3[probe] =
    PROBE_ONLY printed beside; WITHOUT the record it stays open on V3 = OPEN(no kernel record)."""
    shape = decide_shape("False", "InfeasibilityEmitter", "z_arrow")
    with_rec = derive_v3(shape, "PROBE_ONLY", "z_arrow", "a1b2c3", [REC])
    out = label(Row("z_arrow_k3", **{**REF, "shape": shape, "V3": with_rec.V3, "V3p": with_rec.V3p, "K3": with_rec.K3}))
    assert out.startswith("verified refutation | UNCONDITIONAL")
    assert "V3[probe]=PROBE_ONLY" in out and "K3=lean4checker exit 0 @ a1b2c3" in out
    no_rec = derive_v3(shape, "PROBE_ONLY", "z_arrow", "d4e5f6", [REC])
    out = label(Row("z_arrow_nok3", **{**REF, "shape": shape, "V3": no_rec.V3, "V3p": no_rec.V3p, "K3": no_rec.K3}))
    assert out.startswith("kernel-checked; open: V3=OPEN(no kernel record)") and "V3[probe]=PROBE_ONLY" in out


def test_v3_probe_never_gates_a_false_form_refutation():
    for probe in ("PROBE_ONLY", "VACUOUS", "NOT_RUN", "inconclusive"):
        out = label(Row("t", **{**REF, "V3p": probe}))
        assert out.startswith("verified refutation |") and f"V3[probe]={probe}" in out


def test_z_mismatch_whole_row_stays_open_on_shape():
    """An emitter registered refutation-shaped whose elaborated conclusion is not False, and the reverse."""
    for head, emitter, name in (("Eq", "InfeasibilityEmitter", "inf_1"), ("False", "SOSEmitter", "s_1")):
        shape = decide_shape(head, emitter, name)
        assert shape.startswith("DISCREPANCY(elab=")
        out = label(Row("z_mismatch", **{**REF, "shape": shape}))
        assert out.startswith("kernel-checked; open: shape=DISCREPANCY(") and "registry=" in out


def test_z_unsearched_refutation_carries_the_f_text():
    out = label(Row("z_unsearched", **{**REF, "F": F_UNSEARCHED}))
    assert out.startswith("verified refutation | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL")


def test_z_notform_contra_stays_open_on_the_premise_probe():
    """`(h1 : x < 0) (h2 : 0 < x) : ¬ Q`: the premises contradict each other before Q is assumed."""
    shape = decide_shape("Not", None)
    prem = derive_v3_premises(shape, has_premises=True, probe="VACUOUS")
    out = label(Row("z_notform_contra", **{**REF_NOT, "shape": shape, "V2": "NOT_APPLICABLE(no certificate)",
                                            "V3prem": prem}))
    assert out.startswith("kernel-checked; open: V3[premises]=VACUOUS")


@pytest.mark.parametrize("prem", ["NOT_RUN", "ERROR", "inconclusive", "VACUOUS"])
def test_z_notform_premise_probe_every_other_value_blocks(prem):
    """bb (a): PROBE_ONLY or N/A(no premises) are the only passing values; NOT_RUN stays open."""
    out = label(Row("z_notform", **{**REF_NOT, "V3prem": prem}))
    assert out.startswith("kernel-checked; open:") and f"V3[premises]={prem}" in out


def test_z_notform_with_premises_probed_reaches_the_label():
    out = label(Row("z_notform", **REF_NOT))
    assert out.startswith("verified refutation | UNCONDITIONAL") and "V3[premises]=PROBE_ONLY" in out


def test_z_notform_still_needs_the_k3_record():
    out = label(Row("z_notform", **{**REF_NOT, "V3": "OPEN(no kernel record)"}))
    assert out.startswith("kernel-checked; open: V3=OPEN(no kernel record)")


def test_z_notmem_reaches_the_label_as_not_form():
    shape = decide_shape("Not", "BoxLocalizationEmitter", "NoZerosInBox.hs1_PB")
    prem = derive_v3_premises(shape, has_premises=False, probe="NOT_RUN")
    out = label(Row("hs1_PB", **{**REF_NOT, "shape": shape, "V3prem": prem}))
    assert out.startswith("verified refutation | UNCONDITIONAL") and "V3[premises]=N/A(no premises)" in out


def test_z_cond_refutation():
    """A ¬RiemannHypothesis-style prelude theorem: declared V9 prints the N-1 wording; undeclared stays open on V9."""
    shape = decide_shape("Not", "WeilFormEnclosureEmitter", "weil_negative_refutes_rh")
    assert shape == "refutation(Not-form)[elab only]"
    table = {"weil_negative_refutes_rh": "CONDITIONAL(Weil positivity direction hpos; RiemannHypothesis)"}
    row = dict(REF_NOT, shape=shape, V2="NOT_APPLICABLE(no certificate)",
               V9=derive_v9_prelude("weil_negative_refutes_rh", table),
               V4p=derive_v4p(shape, derive_v9_prelude("weil_negative_refutes_rh", table),
                              "FLAG(hypothesis hpos unsatisfiable alone)"))
    out = label(Row("z_cond_refutation", **row))
    assert out.startswith("verified refutation; CONDITIONAL on: Weil positivity direction hpos; RiemannHypothesis")
    assert "V4'=N/A(opaque Prop)" in out and "FLAG" not in out
    out = label(Row("z_cond_refutation", **{**row, "V9": derive_v9_prelude("weil_negative_refutes_rh", {})}))
    assert out.startswith("kernel-checked; open: V9=UNDECLARED")


def test_refutation_F_still_runs_and_refuted_outranks():
    assert label(Row("t", **{**REF, "F": "REFUTED(evaluated)"})).startswith("FALSE (refuted)")
    out = label(Row("t", **{**REF, "F": "NOT_RUN"}))
    assert out.startswith("kernel-checked; open:") and "F=NOT_RUN" in out


def test_discrepancy_blocks():
    out = label(Row("t", **{**REF, "shape": "DISCREPANCY(elab=ordinary, registry=ALWAYS(False-form))"}))
    assert out.startswith("kernel-checked; open:") and "shape=DISCREPANCY" in out


def test_row_defaults_fail_closed():
    """N-5: a caller that forgets decide_shape gets an ordinary row with V3/V4 NOT_RUN: open, never a label."""
    assert Row("t").shape == "ordinary"
    assert label(Row("t")).startswith("kernel-checked; open:")


def test_limits_text_states_the_false_form_subset_limit():
    """bb (b): on the False-form no premise is distinguished; a contradictory proper subset of the premises is not
    detected (V4' sees single hypotheses only); the same theorem in Not-form gets the stronger check."""
    low = LIMITS_TEXT.lower()
    assert "named classes" in low and "cannot show that a statement means" in low
    assert "false-form" in low and "proper subset" in low and "not-form" in low


# ---------------------------------------------------------------- §2g: V2 for refutations, prelude V2, data-dependent labels

STRUCTURAL = "BoxLocalizationEmitter"          # STRUCTURALLY_NONVACUOUS; writes the Not-form `hs1_PB`
CERT_SENSITIVE = "InfeasibilityEmitter"        # CERTIFICATE_SENSITIVE; writes the False-form `{inst.lean_name}`
STRUCT_V2 = f"NOT_APPLICABLE({es.REGISTRY[STRUCTURAL].reason})"


def test_V3_derive_v2_prelude_row_decides_first():
    """§2g V-3: a prelude theorem's V2 comes from its OWN registry row (NOT_APPLICABLE(no certificate)), whatever
    emitter wrote the file; otherwise the emitter's stance decides, as before."""
    prelude = es.refutation_row("WeilFormEnclosureEmitter", "weil_negative_refutes_rh")
    assert prelude.prelude and es.REGISTRY["WeilFormEnclosureEmitter"].stance == es.CERTIFICATE_SENSITIVE
    assert derive_v2("WeilFormEnclosureEmitter", True, row=prelude) == "NOT_APPLICABLE(no certificate)"
    assert derive_v2("WeilFormEnclosureEmitter", True) == "PASS[gateB]"
    assert derive_v2_for("WeilFormEnclosureEmitter", "weil_negative_refutes_rh", True) == "NOT_APPLICABLE(no certificate)"
    # W-1: in another emitter's file the name is judged by THAT emitter's rows and stance, not by the prelude row
    assert derive_v2_for("InfeasibilityEmitter", "weil_negative_refutes_rh", True) == "PASS[gateB]"
    assert derive_v2_for(CERT_SENSITIVE, "inf_1", True) == "PASS[gateB]"
    assert derive_v2_for(CERT_SENSITIVE, "inf_1", None) == "OPEN[gateB not run]"
    assert derive_v2_for(STRUCTURAL, "NoZerosInBox.hs1_PB", None) == STRUCT_V2
    assert derive_v2_for(None, "vendored", None) == "NOT_APPLICABLE(no certificate)"
    with pytest.raises(KeyError):
        derive_v2_for("NoSuchEmitter", "t", True)


def test_z_prelude_v2():
    """A prelude theorem in a file written by a certificate-sensitive emitter: shape [elab only] and V2 from its own row."""
    shape = decide_shape("Not", "WeilFormEnclosureEmitter", "weil_negative_refutes_rh")
    v2 = derive_v2_for("WeilFormEnclosureEmitter", "weil_negative_refutes_rh", True)
    out = label(Row("weil_negative_refutes_rh", **{**REF_NOT, "shape": shape, "V2": v2, "V3prem": "PROBE_ONLY"},
                    emitter="WeilFormEnclosureEmitter"))
    assert out.startswith("verified refutation | UNCONDITIONAL") and "[elab only]" in out
    # W-1: the same name inside a file written by an emitter that does NOT include the prelude is judged by that
    # emitter's own rows: InfeasibilityEmitter's {inst.lean_name} is ALWAYS(False-form), so a Not head is a mismatch,
    # and V2 needs Gate B; the v0.13 behaviour (reaching the label) is gone.
    assert decide_shape("Not", "InfeasibilityEmitter", "weil_negative_refutes_rh") == \
        "DISCREPANCY(elab=refutation(Not-form), registry=ALWAYS(False-form))"
    assert derive_v2_for("InfeasibilityEmitter", "weil_negative_refutes_rh", None) == "OPEN[gateB not run]"
    out = label(Row("weil_negative_refutes_rh", **{**REF_NOT, "shape": shape, "V2": v2, "V3prem": "PROBE_ONLY"},
                    emitter="InfeasibilityEmitter"))
    # X-2: an [elab only] shape handed in with an emitter that does not include this prelude is inconsistent: open
    assert out.startswith("kernel-checked; open: shape=[elab only] inconsistent with emitter"), out
    # with the shape the battery actually decides for that file, the row is open
    out = label(Row("weil_negative_refutes_rh", **{**REF_NOT, "shape": decide_shape("Not", "InfeasibilityEmitter",
                                                                               "weil_negative_refutes_rh"),
                                                   "V2": v2, "V3prem": "PROBE_ONLY"}, emitter="InfeasibilityEmitter"))
    assert out.startswith("kernel-checked; open: shape=DISCREPANCY(")


def test_z_prelude_spoof():
    """W-1: an InfeasibilityEmitter instance named like a prelude theorem is judged by InfeasibilityEmitter's rows:
    strict False-form, V2 needs PASS[gateB]; NOT_APPLICABLE(no certificate) stays OPEN."""
    name = "QuadraticOrderRoot.not_form_eq_prime"
    shape = decide_shape("False", "InfeasibilityEmitter", name)
    assert shape == "refutation(False-form)"                      # not [elab only]
    assert derive_v2_for("InfeasibilityEmitter", name, True) == "PASS[gateB]"
    assert derive_v2_for("InfeasibilityEmitter", name, None) == "OPEN[gateB not run]"
    out = label(Row(name, **{**REF, "shape": shape, "V2": "NOT_APPLICABLE(no certificate)"}, emitter="InfeasibilityEmitter"))
    assert out.startswith("kernel-checked; open: V2=NOT_APPLICABLE(no certificate)"), out
    out = label(Row(name, **{**REF, "shape": shape, "V2": "PASS[gateB]"}, emitter="InfeasibilityEmitter"))
    assert out.startswith("verified refutation | UNCONDITIONAL")
    # and in its OWN emitter's file the prelude row applies by default
    assert decide_shape("False", "QuadraticOrderRootTableEmitter", name) == "refutation(False-form)[elab only]"
    assert derive_v2_for("QuadraticOrderRootTableEmitter", name, True) == "NOT_APPLICABLE(no certificate)"


def test_z_prelude_ambiguous(monkeypatch):
    """W-1: a name matching BOTH an included prelude row and a non-prelude row of the file's emitter is
    DISCREPANCY(ambiguous name) for the shape and OPEN[ambiguous name] for V2; never a silent choice."""
    name = "QuadraticOrderRoot.not_form_eq_prime"
    monkeypatch.setitem(es.PRELUDE_INCLUDERS, name,
                        (es.PreludeIncluder("InfeasibilityEmitter", "emit_infeasible", r"theorem \{inst\.lean_name\}"),))
    assert decide_shape("False", "InfeasibilityEmitter", name) == "DISCREPANCY(ambiguous name)"
    assert derive_v2_for("InfeasibilityEmitter", name, True) == "OPEN[ambiguous name]"
    out = label(Row(name, **{**REF, "shape": decide_shape("False", "InfeasibilityEmitter", name)},
                    emitter="InfeasibilityEmitter"))
    assert out.startswith("kernel-checked; open: shape=DISCREPANCY(ambiguous name)")


def test_W1_declared_includer_gets_the_prelude_row(monkeypatch):
    """W-1 positive case: an emitter listed in PRELUDE_INCLUDERS for a prelude (and with no catch-all row of its own)
    reads the prelude theorem as [elab only] with V2 NOT_APPLICABLE(no certificate)."""
    assert es.refutation_rows("SOSEmitter") == []
    assert decide_shape("Not", "SOSEmitter", "weil_negative_refutes_rh") == \
        "DISCREPANCY(elab=refutation(Not-form), registry=NEVER)"
    monkeypatch.setitem(es.PRELUDE_INCLUDERS, "weil_negative_refutes_rh",
                        (es.PreludeIncluder("SOSEmitter", "emit_sos", r"class SOSEmitter"),))
    assert decide_shape("Not", "SOSEmitter", "weil_negative_refutes_rh") == "refutation(Not-form)[elab only]"
    assert derive_v2_for("SOSEmitter", "weil_negative_refutes_rh", True) == "NOT_APPLICABLE(no certificate)"
    assert decide_shape("Not", "SOSEmitter", "bd_neg_refutes").startswith("DISCREPANCY(elab=")   # not included


def test_z_ordinary_v2_exact():
    """W-2: the ORDINARY label's V2 is exact: PASS[gateB]; exactly derive_v2's NOT_APPLICABLE text for the file's
    emitter; or NOT_APPLICABLE(no certificate) with no emitter. A caller-supplied NOT_APPLICABLE(any text) stays open."""
    for v2 in ("NOT_APPLICABLE(positivity shape)", "NOT_APPLICABLE(no certificate)", STRUCT_V2):
        out = label(Row("t", **{**FULL, "V2": v2, "emitter": CERT_SENSITIVE}))
        assert out.startswith(f"kernel-checked; open: V2={v2}"), out
    out = label(Row("t", **{**FULL, "V2": STRUCT_V2, "emitter": STRUCTURAL}))
    assert out == f"verified, non-vacuous | UNCONDITIONAL | V2={STRUCT_V2}"
    for v2 in ("NOT_APPLICABLE(other)", STRUCT_V2 + " ", "NOT_APPLICABLE(no certificate)"):
        assert label(Row("t", **{**FULL, "V2": v2, "emitter": STRUCTURAL})).startswith("kernel-checked; open: V2=")
    assert label(Row("t", **{**FULL, "V2": "NOT_APPLICABLE(no certificate)", "emitter": None})) == \
        "verified, non-vacuous | UNCONDITIONAL | V2=NOT_APPLICABLE(no certificate)"           # vendored
    for v2 in ("NOT_APPLICABLE(x)", STRUCT_V2, "PASS[gateB]"):                                   # X-1: no Gate B without an emitter
        assert label(Row("t", **{**FULL, "V2": v2, "emitter": None})).startswith(f"kernel-checked; open: V2={v2}")


def test_X1_ordinary_without_emitter_allows_only_no_certificate():
    """X-1: on the ORDINARY label with Row.emitter None the allowed V2 is {NOT_APPLICABLE(no certificate)} only."""
    base = {**FULL, "emitter": None}
    assert label(Row("vendored", **{**base, "V2": "NOT_APPLICABLE(no certificate)"})).startswith("verified, non-vacuous")
    out = label(Row("vendored", **{**base, "V2": "PASS[gateB]"}))
    assert out == "kernel-checked; open: V2=PASS[gateB] | UNCONDITIONAL"
    assert label(Row("t", **FULL)) == "verified, non-vacuous | UNCONDITIONAL"           # the same row WITH its emitter


def test_X2_elab_only_shape_needs_a_prelude_row_for_the_named_emitter():
    """X-2: an [elab only] shape on a row that names an emitter is consistent only if es.prelude_row(theorem, emitter)
    is a row (the emitter's own or a declared includer's prelude); otherwise the row is open on the shape."""
    base = {**REF_NOT, "shape": "refutation(Not-form)[elab only]", "V2": "NOT_APPLICABLE(no certificate)",
            "V3prem": "PROBE_ONLY"}
    out = label(Row("weil_negative_refutes_rh", **base, emitter="WeilFormEnclosureEmitter"))     # own prelude
    assert out.startswith("verified refutation | UNCONDITIONAL"), out
    out = label(Row("weil_negative_refutes_rh", **base, emitter="InfeasibilityEmitter"))         # not an includer
    assert out.startswith("kernel-checked; open: shape=[elab only] inconsistent with emitter"), out
    out = label(Row("inf_3", **base, emitter="InfeasibilityEmitter"))                           # not a prelude name
    assert out.startswith("kernel-checked; open: shape=[elab only] inconsistent with emitter"), out
    out = label(Row("not_form_eq_prime", **{**base, "shape": "refutation(False-form)[elab only]", "V3prem": "-"},
                    emitter="QuadraticOrderRootTableEmitter"))                                  # unqualified: not the prelude
    assert out.startswith("kernel-checked; open: shape=[elab only] inconsistent with emitter"), out
    out = label(Row("QuadraticOrderRoot.not_form_eq_prime",
                    **{**base, "shape": "refutation(False-form)[elab only]", "V3prem": "-"},
                    emitter="QuadraticOrderRootTableEmitter"))
    assert out.startswith("verified refutation | UNCONDITIONAL"), out
    assert label(Row("z_noemit", **base)).startswith("verified refutation | UNCONDITIONAL")      # no emitter: unchanged


def test_z_notform_structural():
    """§2g V-2: on the Not-form a STRUCTURALLY_NONVACUOUS emitter may have V2 = exactly derive_v2's NOT_APPLICABLE
    text, printed in full beside the label; the False-form stays strict at PASS[gateB]."""
    shape = decide_shape("Not", STRUCTURAL, "NoZerosInBox.hs1_PB")
    row = {**REF_NOT, "shape": shape, "V2": STRUCT_V2, "V3prem": "N/A(no premises)"}
    out = label(Row("hs1_PB", **row, emitter=STRUCTURAL))
    assert out.startswith("verified refutation | UNCONDITIONAL"), out
    assert f"V2={STRUCT_V2}" in out                                            # the reason, in full
    # the same V2 on a False-form theorem stays open on V2
    out = label(Row("t", **{**REF, "V2": STRUCT_V2}, emitter=STRUCTURAL))
    assert out.startswith("kernel-checked; open: V2=NOT_APPLICABLE("), out


@pytest.mark.parametrize("v2", ["NOT_APPLICABLE(other text)", "NOT_APPLICABLE(no certificate)", STRUCT_V2 + " ",
                                "NOT_APPLICABLE(" + es.REGISTRY[STRUCTURAL].reason.lower() + ")", "PASS[text]"])
def test_P2_caller_supplied_not_applicable_text_does_not_pass(v2):
    out = label(Row("hs1_PB", **{**REF_NOT, "shape": "refutation(Not-form)", "V2": v2, "V3prem": "N/A(no premises)"},
                    emitter=STRUCTURAL))
    assert out.startswith("kernel-checked; open: V2="), out


def test_V2_structural_text_needs_the_structural_emitter():
    """The allowed text is computed INSIDE the battery for the row's emitter: a certificate-sensitive emitter, or no
    emitter at all, does not get the structural exception."""
    row = {**REF_NOT, "shape": "refutation(Not-form)", "V2": STRUCT_V2, "V3prem": "N/A(no premises)"}
    assert label(Row("t", **row, emitter=CERT_SENSITIVE)).startswith("kernel-checked; open: V2=")
    assert label(Row("t", **row)).startswith("kernel-checked; open: V2=")
    assert label(Row("t", **{**row, "V2": "PASS[gateB]"}, emitter=CERT_SENSITIVE)).startswith("verified refutation |")


def test_V2_structural_exception_is_only_a_not_applicable_text(monkeypatch):
    """A structural emitter whose derived V2 is OPEN[...] (declared_unwired) gets no exception: OPEN never passes."""
    s = es.REGISTRY[STRUCTURAL]
    unwired = es.SensitivityStance(s.stance, s.reason, s.checked_in,
                                   es.NegControlStance(es.NEG_CONTROL_DECLARED_UNWIRED, "test"))
    monkeypatch.setitem(es.REGISTRY, STRUCTURAL, unwired)
    assert derive_v2(STRUCTURAL, None) == "OPEN[declared_unwired]"
    row = {**REF_NOT, "shape": "refutation(Not-form)", "V3prem": "N/A(no premises)"}
    for v2 in ("OPEN[declared_unwired]", STRUCT_V2):
        assert label(Row("t", **{**row, "V2": v2}, emitter=STRUCTURAL)).startswith("kernel-checked; open: V2=")


def test_z_datadep_nometa():
    """§2g V-4: a data-dependent refutation without per-instance metadata stays open on shape; with metadata the
    cross-check decides as for an ALWAYS row."""
    shape = decide_shape("Not", "PreorderingMultiplierEmitter", "pm_7")
    assert shape == "refutation(Not-form)[elab; registry: data-dependent]"
    out = label(Row("pm_7", **{**REF_NOT, "shape": shape, "V2": "PASS[gateB]"}, emitter="PreorderingMultiplierEmitter"))
    assert out.startswith("kernel-checked; open: shape=unconfirmed(data-dependent, no metadata)"), out
    assert "shape=refutation(Not-form)[elab; registry: data-dependent]" in out
    shape = decide_shape("Not", "PreorderingMultiplierEmitter", "pm_7", emit_shape="Not-form")
    assert shape == "refutation(Not-form)"
    out = label(Row("pm_7", **{**REF_NOT, "shape": shape, "V2": "PASS[gateB]"}, emitter="PreorderingMultiplierEmitter"))
    assert out.startswith("verified refutation | UNCONDITIONAL"), out


def test_z_datadep_ordinary():
    """§2g P-3: an ordinary head on a DATA_DEPENDENT kind without metadata gets the ordinary label with the suffix."""
    shape = decide_shape("LE.le", "PreorderingMultiplierEmitter", "pm_7")
    assert shape == "ordinary[elab; registry: data-dependent]"
    out = label(Row("pm_7", **{**FULL, "shape": shape, "emitter": "PreorderingMultiplierEmitter"}))
    assert out == "verified, non-vacuous | UNCONDITIONAL | shape=ordinary[elab; registry: data-dependent]"
    out = label(Row("pm_7", **{**FULL, "shape": shape, "V3": "VACUOUS", "emitter": "PreorderingMultiplierEmitter"}))
    assert out.startswith("kernel-checked; open: V3=VACUOUS") and "[elab; registry: data-dependent]" in out


def test_z_finitedecide():
    """FiniteDecide is data-dependent AND structural: without metadata the Not-form instance stays open on shape;
    with metadata "Not-form" V-2 decides (V2 = derive_v2's exact text) and it reaches the label with the reason in
    full; a caller-supplied NOT_APPLICABLE(other text) stays open."""
    fd_v2 = derive_v2_for("FiniteDecideEmitter", "fd_1", None)
    assert fd_v2 == f"NOT_APPLICABLE({es.REGISTRY['FiniteDecideEmitter'].reason})"
    nometa = decide_shape("Not", "FiniteDecideEmitter", "fd_1")
    base = {**REF_NOT, "V2": fd_v2, "V3prem": "N/A(no premises)"}
    out = label(Row("fd_1", **{**base, "shape": nometa}, emitter="FiniteDecideEmitter"))
    assert out.startswith("kernel-checked; open: shape=unconfirmed(data-dependent, no metadata)"), out
    meta = decide_shape("Not", "FiniteDecideEmitter", "fd_1", emit_shape="Not-form")
    out = label(Row("fd_1", **{**base, "shape": meta}, emitter="FiniteDecideEmitter"))
    assert out.startswith("verified refutation | UNCONDITIONAL") and f"V2={fd_v2}" in out, out
    out = label(Row("fd_1", **{**base, "shape": meta, "V2": "NOT_APPLICABLE(decided by decide)"},
                    emitter="FiniteDecideEmitter"))
    assert out.startswith("kernel-checked; open: V2=NOT_APPLICABLE(decided by decide)"), out


# ---------------------------------------------------------------- the truth table (R6) with an independent restatement

DD = "[elab; registry: data-dependent]"
VALUES = {
    "emitter": [None, CERT_SENSITIVE, STRUCTURAL],
    "F": [F_OK, "REFUTED(evaluated)", F_UNSEARCHED, "NOT_RUN"],          # W-3: the blocking non-refuted value stays
    "V1": ["PASS[elab]", "VACUOUS[text]"],
    "V2": ["PASS[gateB]", "OPEN[declared_unwired]", "NOT_APPLICABLE(x)", "NOT_APPLICABLE(no certificate)", STRUCT_V2],
    "V3": ["PROBE_ONLY", "NOT_RUN", "REFUTATION(kernel-checked)", "OPEN(no kernel record)"],
    "V3prem": ["-", "PROBE_ONLY", "N/A(no premises)", "NOT_RUN"],
    "V4": ["WITNESSED", "N/A(no hypotheses)", "N/A(refutation)"],
    "V5": ["PASS[elab]", "UNCHECKED[text]"],
    "V8": ["PASS[elab]", "VACUOUS[text]"],
    "V9": ["UNCONDITIONAL", "CONDITIONAL(GRH)", "UNDECLARED"],
    "shape": ["ordinary", "ordinary" + DD, "refutation(False-form)", "refutation(Not-form)",
              "refutation(False-form)[elab only]", "refutation(Not-form)[elab only]", "refutation(Not-form)" + DD,
              "DISCREPANCY(elab=refutation(False-form), registry=NEVER)"],
}

# The restatement is a DECISION TABLE of allowed values per column and shape family (spec §2d-2g, R1), written
# independently of the module's predicates: a row is open iff some column holds a value outside its allowed set.
_ALLOWED_COMMON = {
    "F": {F_OK, F_UNSEARCHED},
    "V1": {"PASS[elab]"}, "V5": {"PASS[elab]"}, "V8": {"PASS[elab]"},
    "V9": {"UNCONDITIONAL", "CONDITIONAL(GRH)"},
}
_ALLOWED_ORDINARY = {
    "V2": {"PASS[gateB]"},                           # W-2: exact; the structural / vendored values are added per emitter
    "V3": {"PROBE_ONLY"},
    "V4": {"WITNESSED", "N/A(no hypotheses)"},
    "V3prem": set(VALUES["V3prem"]),                 # not a column of an ordinary row
}
_ALLOWED_REFUTATION_EMITTER = {"V2": {"PASS[gateB]"}, "V3": {"REFUTATION(kernel-checked)"}, "V4": {"N/A(refutation)"}}
_ALLOWED_REFUTATION_ELAB_ONLY = {**_ALLOWED_REFUTATION_EMITTER, "V2": {"NOT_APPLICABLE(no certificate)"}}
_NOT_FORM_PREMISES = {"PROBE_ONLY", "N/A(no premises)"}


def _expected(r: dict) -> str:
    if r["F"].startswith("REFUTED"):
        return "FALSE"
    shape = r["shape"]
    if shape.startswith("DISCREPANCY"):
        return "OPEN"
    if shape.startswith("refutation") and shape.endswith(DD):
        return "OPEN"                                 # V-4: data-dependent, no metadata: open on shape
    if "[elab only]" in shape and r["emitter"] is not None:
        return "OPEN"                                 # X-2: theorem "t" is no prelude of any emitter
    allowed = dict(_ALLOWED_COMMON)
    if shape.startswith("refutation"):
        allowed.update(_ALLOWED_REFUTATION_ELAB_ONLY if "[elab only]" in shape else _ALLOWED_REFUTATION_EMITTER)
        if "(Not-form)" in shape and "[elab only]" not in shape and r["emitter"] == STRUCTURAL:
            allowed["V2"] = {"PASS[gateB]", STRUCT_V2}   # V-2: the structural exception, Not-form only
        allowed["V3prem"] = _NOT_FORM_PREMISES if "(Not-form)" in shape else set(VALUES["V3prem"])
    else:
        allowed.update(_ALLOWED_ORDINARY)
        if r["emitter"] == STRUCTURAL:
            allowed["V2"] = {"PASS[gateB]", STRUCT_V2}               # W-2: exactly derive_v2's text for this emitter
        elif r["emitter"] is None:
            allowed["V2"] = {"NOT_APPLICABLE(no certificate)"}      # X-1: vendored / no emitter: no Gate B exists
    if any(r[c] not in ok for c, ok in allowed.items()):
        return "OPEN"
    cond = r["V9"].startswith("CONDITIONAL")
    if shape.startswith("refutation"):
        return "REFUTATION_CONDITIONAL" if cond else "REFUTATION"
    return "CONDITIONAL" if cond else "VERIFIED"


_PREFIX = {
    "FALSE": "FALSE (refuted)",
    "VERIFIED": "verified, non-vacuous",
    "CONDITIONAL": "verified; non-vacuity CONDITIONAL on: GRH",
    "REFUTATION": "verified refutation",
    "REFUTATION_CONDITIONAL": "verified refutation; CONDITIONAL on: GRH",
    "OPEN": "kernel-checked; open:",
}


def test_label_truth_table():
    cols = list(VALUES)
    n = 0
    seen = set()
    structural_hits = 0
    for combo in itertools.product(*(VALUES[c] for c in cols)):
        r = dict(zip(cols, combo))
        out = label(Row("t", V6="-", V7="-", **r))
        exp = _expected(r)
        seen.add(exp)
        assert out.startswith(_PREFIX[exp]), (r, out, exp)
        if exp in ("REFUTATION", "VERIFIED") and r["F"] == F_UNSEARCHED:
            assert out.startswith(_PREFIX[exp] + " | F: UNSEARCHED(no Testable instance) | " + r["V9"]), (r, out)
        if exp in ("REFUTATION_CONDITIONAL", "CONDITIONAL") and r["F"] == F_UNSEARCHED:
            assert out.startswith(_PREFIX[exp] + " | F: UNSEARCHED(no Testable instance)"), (r, out)
        if exp not in ("FALSE", "OPEN"):
            assert "NOT_RUN" not in out and "VACUOUS" not in out and "OPEN[" not in out and "OPEN(" not in out, (r, out)
            if r["V2"] == STRUCT_V2:
                assert f"V2={STRUCT_V2}" in out, (r, out)          # V-2: the reason printed in full
                structural_hits += 1
            if r["shape"].endswith(DD):
                assert r["shape"] in out, (r, out)                 # P-3: the suffix is printed
        n += 1
    assert n == 3 * 4 * 2 * 5 * 4 * 4 * 3 * 2 * 2 * 3 * 8
    assert seen == set(_PREFIX)
    assert structural_hits > 0                                     # the structural exception was exercised


# Hand-written boundary rows (bb N-4): each is one clause of the label rule, stated as a full row.
BOUNDARY = [
    ({**FULL}, "verified, non-vacuous | UNCONDITIONAL"),
    ({**FULL, "V4": "N/A(no hypotheses)"}, "verified, non-vacuous | UNCONDITIONAL"),
    ({**FULL, "V4": "N/A(refutation)"},                                                   # never on an ordinary shape
     "kernel-checked; open: V4=N/A(refutation) | UNCONDITIONAL"),
    ({**FULL, "V2": STRUCT_V2, "emitter": STRUCTURAL},                                        # W-2
     f"verified, non-vacuous | UNCONDITIONAL | V2={STRUCT_V2}"),
    ({**FULL, "V2": "NOT_APPLICABLE(positivity shape)", "emitter": CERT_SENSITIVE},           # W-2: caller text
     "kernel-checked; open: V2=NOT_APPLICABLE(positivity shape) | UNCONDITIONAL | V2=NOT_APPLICABLE(positivity shape)"),
    ({**FULL, "V3": "REFUTATION(kernel-checked)"},
     "kernel-checked; open: V3=REFUTATION(kernel-checked) | UNCONDITIONAL"),
    ({**REF}, "verified refutation | UNCONDITIONAL | shape=refutation(False-form) | V3[probe]=PROBE_ONLY"),
    ({**REF, "V9": "CONDITIONAL(GRH)"},
     "verified refutation; CONDITIONAL on: GRH | shape=refutation(False-form) | V3[probe]=PROBE_ONLY"),
    ({**REF, "V3": "PROBE_ONLY"},                                                          # the probe is not the record
     "kernel-checked; open: V3=PROBE_ONLY | UNCONDITIONAL | shape=refutation(False-form) | V3[probe]=PROBE_ONLY"),
    ({**REF, "V4": "WITNESSED"},
     "kernel-checked; open: V4=WITNESSED | UNCONDITIONAL | shape=refutation(False-form) | V3[probe]=PROBE_ONLY"),
    ({**REF_NOT, "V3prem": "-"},                                                           # Not-form: the probe must run
     "kernel-checked; open: V3[premises]=- | UNCONDITIONAL | shape=refutation(Not-form)"),
    ({**REF_NOT, "shape": "refutation(Not-form)[elab only]", "V2": "NOT_APPLICABLE(no certificate)",
      "V3prem": "N/A(no premises)"},
     "verified refutation | UNCONDITIONAL | shape=refutation(Not-form)[elab only] | V3[premises]=N/A(no premises)"),
    ({**REF_NOT, "V2": STRUCT_V2, "V3prem": "N/A(no premises)", "emitter": STRUCTURAL},        # §2g V-2
     f"verified refutation | UNCONDITIONAL | shape=refutation(Not-form) | V3[premises]=N/A(no premises) | V2={STRUCT_V2}"),
    ({**REF_NOT, "shape": "refutation(Not-form)" + DD, "emitter": CERT_SENSITIVE},                # §2g V-4
     "kernel-checked; open: shape=unconfirmed(data-dependent, no metadata) | UNCONDITIONAL"
     " | shape=refutation(Not-form)[elab; registry: data-dependent] | V3[premises]=PROBE_ONLY"),
    ({**REF, "shape": "refutation(False-form)[elab only]", "V2": "NOT_APPLICABLE(no certificate)", "F": F_UNSEARCHED},
     "verified refutation | F: UNSEARCHED(no Testable instance) | UNCONDITIONAL | shape=refutation(False-form)[elab only]"
     " | V3[probe]=PROBE_ONLY"),
]


@pytest.mark.parametrize("row,expected", BOUNDARY)
def test_label_boundary_rows(row, expected):
    assert label(Row("t", **row)) == expected


def test_allow_waiver_is_not_witnessed():
    """An ALLOW line on V4 is a recorded waiver, not a witness: it blocks the full label (R1, R4)."""
    out = label(Row("t", **{**FULL, "V4": "ALLOW(no witness constructible, reviewer)"}))
    assert out.startswith("kernel-checked; open:") and "V4" in out


def test_note_V2_reason_printed_beside_label():
    """The NOT_APPLICABLE reason is printed in full beside the label, whether it passes (W-2 exact text) or not."""
    out = label(Row("t", **{**FULL, "V2": STRUCT_V2, "emitter": STRUCTURAL}))
    assert out.startswith("verified") and f"V2={STRUCT_V2}" in out
    out = label(Row("t", **{**FULL, "V2": "NOT_APPLICABLE(positivity shape)"}))
    assert out.startswith("kernel-checked; open:") and "V2=NOT_APPLICABLE(positivity shape)" in out


@pytest.mark.parametrize("f", ["UNSEARCHED(timeout)", "UNSEARCHED()", "UNSEARCHED(no Testable instance) ",
                               "UNSEARCHED(no testable instance)"])
def test_V1_only_the_exact_unsearched_value_is_non_gating(f):
    """bb V-1 (review 8196dbcc): the spec defines ONE non-gating value, UNSEARCHED(no Testable instance). Any other
    UNSEARCHED(...) text blocks, on the ordinary label and on the refutation label."""
    out = label(Row("t", **{**FULL, "F": f}))
    assert out.startswith("kernel-checked; open:") and "F=" in out, out
    out = label(Row("t", **{**REF, "F": f}))
    assert out.startswith("kernel-checked; open:") and "F=" in out, out
