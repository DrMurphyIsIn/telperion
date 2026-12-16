"""Round One C-9 (O12 [BC]; KERNEL_BRIDGE_ARCH v0.3 line 133): Lean text that bypassed the gates goes through one
gate, lean_lint.gated_text (check_lean_text's errors plus trust.scan.refusals). workflow.emit() puts its generated
bodies AND its profile prelude through it; every side-layer writer of Lean text outside an Emitter's emit_body returns
through it (the C-9 note's 49; bb's FIT 5ea11146: Q-1 to Q-4, G-2b, G-7, N-1). No Lean.
"""
from __future__ import annotations

import ast
import importlib
import importlib.util
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"


def _gate():
    from telperion.lean_lint import gated_text
    return gated_text


# ---------------------------------------------------------------- G-3 gated_text refuses each kind once

REFUSED = (
    ("sorry", "theorem t : (2:ℕ) + 2 = 4 := by\n  sorry\n"),
    ("admit", "theorem t : (2:ℕ) + 2 = 4 := by\n  admit\n"),
    ("native_decide", "theorem t : (2:ℕ) + 2 = 4 := by native_decide\n"),
    ("sorryAx", "theorem t : (2:ℕ) + 2 = 4 := sorryAx _ false\n"),
    ("Lean.ofReduceBool", "theorem t : True := by\n  have _h := @Lean.ofReduceBool\n  trivial\n"),
    ("Lean.trustCompiler", "theorem t : True := by\n  have _h := @Lean.trustCompiler\n  trivial\n"),
    ("axiom", "axiom cheat : False\n"),
    ("NO_ASCRIPTION", "theorem t := rfl\n"),
    ("EMPTY_TACTIC", "theorem t : (2:ℕ) + 2 = 4 := by\n"),
)


@pytest.mark.parametrize("what,text", REFUSED, ids=[w for w, _ in REFUSED])
def test_G3_gated_text_refuses_each_kind(what, text):
    gated_text = _gate()
    from telperion.lean_lint import LeanLintError
    with pytest.raises(LeanLintError) as ei:
        gated_text(text, path="planted")
    assert what in str(ei.value) and "planted" in str(ei.value)


def test_G3b_a_let_binding_inside_a_binder_is_not_a_missing_ascription():
    """The dependents found it (emit_box_localization.emit_empty_band_instantiation, whose hArb binder holds
    `let s := ...`): NO_ASCRIPTION must read the TOP-LEVEL `:=`, not the first one inside a binder. The control: a
    theorem with no top-level `:` before its top-level `:=` is still refused."""
    gated_text = _gate()
    from telperion.lean_lint import LeanLintError
    ok = ("theorem t (h : ∀ n : ℕ, let m := n + 1\n    m = n + 1) : (2:ℕ) + 2 = 4 := by\n  norm_num\n")
    assert gated_text(ok) == ok
    with pytest.raises(LeanLintError, match="NO_ASCRIPTION"):
        gated_text("theorem t (h : let m := 1\n    m = 1) := rfl\n")


def test_G3_control_tokens_in_comments_and_strings_pass_unchanged():
    gated_text = _gate()
    text = ('-- native_decide, sorry and axiom in a comment are not code\n'
            '/-- a doc comment naming Lean.ofReduceBool -/\n'
            'def s : String := "sorry"\n'
            'theorem t : (2:ℕ) + 2 = 4 := by norm_num\n')
    assert gated_text(text) == text


# ---------------------------------------------------------------- emit(): one enclosure-fold family, no Lean

def _ef_certified(use_native: bool = False):
    from telperion.certify import CertifiedFamily, _construction_guard
    from telperion.emit_enclosure_fold import certify_enclosure_interval_fold_point, enclosure_interval_fold_family
    from telperion.family import GridSpec
    spec = (10, 2, [(9, 11), (19, 21), (28, 32)]) + ((True,) if use_native else ())
    fam = enclosure_interval_fold_family("EF", GridSpec([("_", [0])]), lambda pt: "nearCUE_N4", spec=lambda pt: spec)
    inst, _ = certify_enclosure_interval_fold_point(fam, next(iter(fam.grid.points())), "nearCUE_N4")
    _construction_guard.open = True          # as tests/test_enclosure_fold.py builds it (the kind is not dispatched)
    try:
        return CertifiedFamily(family=fam, instances=(inst,), checks_passed=len(inst.payload.encl))
    finally:
        _construction_guard.open = False


def _emit(cf, prelude: str = ""):
    from telperion.emit_enclosure_fold import EnclosureIntervalFoldEmitter
    from telperion.lean import LeanProfile
    from telperion.workflow import ValidationReport, emit
    return emit(cf, LeanProfile(namespace=("G",), prelude=prelude), [EnclosureIntervalFoldEmitter()],
                ValidationReport(checks=(("g", True),)))


def test_G1_a_native_decide_prelude_is_refused_at_emit():
    """The ARCH's control: a planted native_decide in a prelude is refused. The same prelude with norm_num emits."""
    from telperion.lean_lint import LeanLintError
    cf = _ef_certified()
    assert _emit(cf, prelude="theorem p : (2:ℕ) + 2 = 4 := by norm_num").n_theorems == 1
    with pytest.raises(LeanLintError) as ei:
        _emit(cf, prelude="theorem p : (2:ℕ) + 2 = 4 := by native_decide")
    assert "native_decide" in str(ei.value)


def test_G2_a_native_decide_body_is_refused_at_emit(monkeypatch):
    from telperion.emit_enclosure_fold import EnclosureIntervalFoldEmitter
    from telperion.lean_lint import LeanLintError
    monkeypatch.setattr(EnclosureIntervalFoldEmitter, "emit_body",
                        lambda self, fam, profile: ("theorem planted_t : (2:ℕ) + 2 = 4 := by native_decide\n", 1))
    with pytest.raises(LeanLintError) as ei:
        _emit(_ef_certified())
    assert "native_decide" in str(ei.value)


def test_G2b_a_use_native_family_certifies_then_is_refused_at_emit():
    """bb's G-2b: certify accepts use_native=True as before; emit refuses it, naming the refused axiom."""
    from telperion.lean_lint import LeanLintError
    cf = _ef_certified(use_native=True)
    assert cf.instances[0].payload.use_native is True
    with pytest.raises(LeanLintError) as ei:
        _emit(cf)
    assert "native_decide" in str(ei.value) and "Lean.ofReduceBool" in str(ei.value)


# ---------------------------------------------------------------- G-4 the inventory of side-layer Lean writers

SIDE = re.compile(r"^(emit[^/]*|hinge|padic|gap_fill|negative_control|scaffold)\.py$")
LEAN = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|namespace|section|import|open|axiom)\b")

#: The 49 writers of the C-9 note (groups A to D), by module: each returns, or is defined, through gated_text.
GATED = {
    "emit_primality.py": ("primality_module", "primality_theorem"),
    "emit_bohr_mollerup_gamma_ratio.py": ("bohr_mollerup_prelude_lean", "bohr_mollerup_prelude_body"),
    "emit_dominated_integrability.py": ("emit_instance_lean", "emit_integrability_lemma"),
    "emit_preconnected_cover.py": ("emit_preconnected_lean",),
    "emit_zero_free_region.py": ("emit_zero_free_region_lean",),
    "emit_interval_gram_inertia.py": ("interval_gram_inertia_prelude_lean",),
    "emit_nat_root_bracket_table.py": ("nat_root_bracket_prelude_lean", "nat_root_bracket_prelude_body"),
    "emit_quadratic_order_root_table.py": ("quadratic_order_root_prelude_lean", "quadratic_order_root_prelude_body"),
    "emit_scaled_interval_eval.py": ("scaled_interval_prelude_lean", "scaled_interval_prelude_body"),
    "emit_weil_form_enclosure.py": ("weil_form_prelude_lean",),
    "emit_window_form_floor.py": ("window_form_floor_prelude_lean",),
    "emit_telescope.py": ("TELESCOPE_PRELUDE",),
    "emit_twofreq_offline.py": ("TWOFREQ_PRELUDE",),
    "emit_unimodal.py": ("UNIMODAL_PRELUDE",),
    "emit_winding_count.py": ("WINDING_COUNT_PRELUDE",),
    "emit_wz.py": ("WZ_PRELUDE",),
    "emit_xi_line_zeros.py": ("XI_LINE_ZEROS_PRELUDE",),
    "negative_control.py": ("FSTAR_PRELUDE", "log_combination_negative_control"),
    "padic.py": ("SPLIT_LEMMA", "TELESCOPE_LEMMA"),
    "emit_baez_duarte.py": ("baez_duarte_refutation_atom_lean",),
    "emit_bagchi_recurrence.py": ("bagchi_refutation_atom_lean",),
    "emit_bragg_floor.py": ("bragg_below_floor_refutes_rh_lean",),
    "emit_lehmer_pair.py": ("lehmer_lambda_bound_wip_lean", "lehmer_refutation_atom_lean"),
    "emit_li_positivity.py": ("li_refutation_atom_lean",),
    "emit_robin_growth.py": ("robin_refutation_atom_lean",),
    "emit_preordering_multiplier.py": ("obstruction_refutation_lean",),
    "emit_borel_caratheodory.py": ("emit_borel_caratheodory_cert",),
    "emit_box_localization.py": ("emit_per_box_instantiation", "emit_empty_band_instantiation"),
    "emit_domain_to_orthant.py": ("domain_to_orthant_cert",),
    "emit_jensen_polynomial_hyperbolicity.py": ("THEOREM_TEMPLATE",),
    "emit_mt_cosine.py": ("mt_cosine_cert_lean",),
    "emit_nonneg_orthant.py": ("nonneg_orthant_cert",),
    "emit_order_residue.py": ("emit_order_residue_cert",),
    "emit_reexport.py": ("reexport_cert",),
    "emit_spectral_factorization.py": ("emit_spectral_sos_cert",),
    "emit_dirichlet_repr.py": ("emit_zeta_trunc_statement",),
    "hinge.py": ("hinge_floor_theorem", "hinge_floor_module"),
    "gap_fill.py": ("fill_gap",),
}
#: Side-layer holders of Lean-looking text that are not writers, each with its reason.
EXCLUDED = {
    ("emit_gap_budget_multiplicity.py", "certify_gap_budget_multiplicity_point"):
        "an error message beginning 'instance'",
    ("emit_twopoint_moment.py", "twopoint_moment_certificate"): "an error message beginning 'instance'",
    ("emit_twopoint_moment.py", "certify_twopoint_moment_point"): "an error message beginning 'instance'",
    ("emit_xor3.py", "xor3_certificate"): "an error message beginning 'instance'",
    ("scaffold.py", "init_project"): "an error message beginning 'namespace'",
    ("emitter_sensitivity.py", "REGISTRY"): "data: descriptions of emitters",
    ("emitter_sensitivity.py", "REFUTATION_REGISTRY"): "data: regexes over emitted theorem headers",
    ("scaffold.py", "FAMILY_TEMPLATE"): "a Python template",
    ("scaffold.py", "GENERATE_TEMPLATE"): "a Python template",
    ("scaffold.py", "ROOT_LEAN_TEMPLATE"): "a library root file: imports only",
}


def _docstring_ids(tree):
    ids = set()
    for n in ast.walk(tree):
        if isinstance(n, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.body:
            b = n.body[0]
            if isinstance(b, ast.Expr) and isinstance(b.value, ast.Constant) and isinstance(b.value.value, str):
                ids.add(id(b.value))
    return ids


def _strings(node, docs):
    for n in ast.walk(node):
        if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in docs:
            yield n.value
        elif isinstance(n, ast.JoinedStr):
            yield "".join(v.value if isinstance(v, ast.Constant) else "{}" for v in n.values)


def _top(tree):
    """(name, node) for each top-level function and simply-named constant."""
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            yield node.name, node
        elif isinstance(node, (ast.Assign, ast.AnnAssign)):
            tgt = node.targets[0] if isinstance(node, ast.Assign) else node.target
            if isinstance(tgt, ast.Name):
                yield tgt.id, node


def side_lean_holders():
    """(file, name): every public top-level function or constant of a side-layer module whose string literals hold a
    line that starts a Lean command, and which no Emitter's emit_body or emit_units names (that path is emit()'s)."""
    out = []
    for p in sorted(SRC.glob("*.py")):
        if not SIDE.match(p.name):
            continue
        tree = ast.parse(p.read_text(encoding="utf-8"))
        docs = _docstring_ids(tree)
        in_emit = set()
        for cls in (n for n in tree.body if isinstance(n, ast.ClassDef)):
            for m in cls.body:
                if isinstance(m, ast.FunctionDef) and m.name in ("emit_body", "emit_units"):
                    in_emit |= {x.id for x in ast.walk(m) if isinstance(x, ast.Name)}
                    in_emit |= {x.attr for x in ast.walk(m) if isinstance(x, ast.Attribute)}
        for name, node in _top(tree):
            if name.startswith("_") or name in in_emit:
                continue
            if any(LEAN.search(s) for s in _strings(node, docs)):
                out.append((p.name, name))
    return out


def _calls_gate(node) -> bool:
    return any(isinstance(c, ast.Call) and (getattr(c.func, "id", None) == "gated_text"
                                           or getattr(c.func, "attr", None) == "gated_text")
               for c in ast.walk(node))


def test_G4_every_side_layer_lean_writer_is_gated_or_excluded():
    gated = {(f, n) for f, names in GATED.items() for n in names}
    assert len(gated) == 49
    unknown = [h for h in side_lean_holders() if h not in gated and h not in EXCLUDED]
    assert unknown == [], f"a side-layer Lean writer is neither gated nor excluded: {unknown}"
    ungated = []
    for f, names in sorted(GATED.items()):
        top = dict(_top(ast.parse((SRC / f).read_text(encoding="utf-8"))))
        for n in names:
            node = top.get(n)
            assert node is not None, (f, n)                          # no stale entry
            if not _calls_gate(node if isinstance(node, ast.FunctionDef) else node.value):
                ungated.append((f, n))
    assert ungated == [], f"{len(ungated)} writer(s) do not go through gated_text: {ungated}"


def test_G4_each_exclusion_still_exists():
    for (f, n), _reason in EXCLUDED.items():
        assert n in dict(_top(ast.parse((SRC / f).read_text(encoding="utf-8")))), (f, n)


# ---------------------------------------------------------------- G-5 the writers' outputs pass the gate

def _out(mod, name, *args):
    obj = getattr(importlib.import_module(f"telperion.{mod}"), name)
    return obj(*args) if callable(obj) else obj


WRITERS = (
    ("emit_primality", "primality_module", [5, 23]), ("emit_primality", "primality_theorem", 23),
    ("emit_bohr_mollerup_gamma_ratio", "bohr_mollerup_prelude_lean"),
    ("emit_bohr_mollerup_gamma_ratio", "bohr_mollerup_prelude_body"),
    ("emit_interval_gram_inertia", "interval_gram_inertia_prelude_lean"),
    ("emit_nat_root_bracket_table", "nat_root_bracket_prelude_lean"),
    ("emit_nat_root_bracket_table", "nat_root_bracket_prelude_body"),
    ("emit_quadratic_order_root_table", "quadratic_order_root_prelude_lean"),
    ("emit_quadratic_order_root_table", "quadratic_order_root_prelude_body"),
    ("emit_scaled_interval_eval", "scaled_interval_prelude_lean"),
    ("emit_scaled_interval_eval", "scaled_interval_prelude_body"),
    ("emit_weil_form_enclosure", "weil_form_prelude_lean"),
    ("emit_window_form_floor", "window_form_floor_prelude_lean"),
    ("emit_telescope", "TELESCOPE_PRELUDE"), ("emit_twofreq_offline", "TWOFREQ_PRELUDE"),
    ("emit_unimodal", "UNIMODAL_PRELUDE"), ("emit_winding_count", "WINDING_COUNT_PRELUDE"), ("emit_wz", "WZ_PRELUDE"),
    ("emit_xi_line_zeros", "XI_LINE_ZEROS_PRELUDE"), ("negative_control", "FSTAR_PRELUDE"),
    ("padic", "SPLIT_LEMMA"), ("padic", "TELESCOPE_LEMMA"),
    ("emit_baez_duarte", "baez_duarte_refutation_atom_lean"), ("emit_bagchi_recurrence", "bagchi_refutation_atom_lean"),
    ("emit_bragg_floor", "bragg_below_floor_refutes_rh_lean"), ("emit_lehmer_pair", "lehmer_lambda_bound_wip_lean"),
    ("emit_lehmer_pair", "lehmer_refutation_atom_lean"), ("emit_li_positivity", "li_refutation_atom_lean"),
    ("emit_robin_growth", "robin_refutation_atom_lean"), ("hinge", "hinge_floor_module", [2, 3]),
)


@pytest.mark.parametrize("w", WRITERS, ids=[f"{w[0]}.{w[1]}" for w in WRITERS])
def test_G5_a_writers_output_passes_the_gate_unchanged(w):
    """The writers that need no certificate input; the others' outputs pass through the gate in their own tests (the
    dependents)."""
    text = _out(*w)
    assert isinstance(text, str) and _gate()(text) == text


# ---------------------------------------------------------------- G-6 emit_zeta_trunc_statement (bb's Q-2 (b))

def test_G6_the_zeta_trunc_statement_is_a_prop_with_no_proof():
    from telperion.emit_dirichlet_repr import emit_zeta_trunc_statement
    text = emit_zeta_trunc_statement("zeta_trunc")
    assert "theorem" not in text and "sorry" not in text and "def zeta_trunc : Prop :=" in text
    assert "riemannZeta s" in text and "(N : ℂ) ^ (1 - s)" in text and "Int.fract" in text
    assert _gate()(text) == text


# ---------------------------------------------------------------- G-7 the examples that emit with a prelude

#: Re-read at RED (git grep "prelude=" over examples/*.py): every example whose build() calls emit() with a prelude.
PRELUDE_EXAMPLES = ("wz", "padic_valuation", "curvature_boundary", "log_combination", "gram_inertia")


@pytest.mark.parametrize("ex", PRELUDE_EXAMPLES)
def test_G7_an_example_that_emits_with_a_prelude_still_emits(ex):
    path = ROOT / "examples" / ex / "generate.py"
    spec = importlib.util.spec_from_file_location(f"r1c_o12_{ex}_generate", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    out = mod.build()
    text = out if isinstance(out, str) else "\n".join(out.files.values())
    assert "theorem" in text


# ---------------------------------------------------------------- N-1 the negctrl adapters' preludes (bb's Q-3)

NEGCTRL = (("adapter_disjoint_discs", "_PRELUDE"), ("adapter_li_positivity", "_PRELUDE"),
           ("adapter_weil_form_enclosure", "_PRELUDE"), ("adapter_window_form_floor", "_STANDIN_PRELUDE"),
           ("adapter_zero_sum_majorant", "_PRELUDE"))


@pytest.mark.parametrize("mod,name", NEGCTRL, ids=[m for m, _ in NEGCTRL])
def test_N1_a_negctrl_adapter_prelude_holds_no_native_decide_and_no_refused_axiom(mod, name):
    """Out of gated_text (their text is built to FAIL), but a control that reached native_decide or a refused axiom
    could fail or pass for the wrong reason."""
    from telperion.trust.policy import REFUSED_AXIOMS
    from telperion.trust.scan import refusals
    text = getattr(importlib.import_module(f"telperion.negctrl_adapters.{mod}"), name)
    assert isinstance(text, str)
    assert [r.what for r in refusals(text) if r.what in {"native_decide", *REFUSED_AXIOMS}] == []
