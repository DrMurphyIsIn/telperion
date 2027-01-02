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
#: A line that starts a Lean command. C-9 meets C-1 (bb's ruling on the meeting, Q-4): `example` and the `#` commands
#: (`#eval`, `#print`, ...) are commands too; without `example` the walk could not see a writer of bare `example` lines
#: (kernel/identity.py's statement_match_example).
LEAN = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|namespace|section|import|open|axiom|example"
                  r"|#[a-z][A-Za-z_]*)\b")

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



# ---------------------------------------------------------------- G-4w bb's ruling: every src writer, methods too

#: bb's ruling (WORD R1C-B11): O12's scope is every src function OR METHOD that returns or writes Lean text outside
#: emit()'s gate; R-24 (NOTE R1C-B13) adds the ASSEMBLED list and the NAME net below. Directories left out, with
#: their reasons:
EXCLUDED_DIRS_W = {
    "checks/": "checker-side: replay, probe and fingerprint text, governed by the replay checks (bb (f))",
    "trust/": "L0: the policy, lexer, scanner and claims hold Lean words only as data and patterns",
    "missions/": "missions' challenge, audit and statement text, checker-side by the ruling (bb (e))",
    "negctrl_adapters/": "negative controls built to FAIL in Lean: out of gated_text, held by N-1 (bb Q-3)",
}
#: C-9 meets C-1 (bb's ruling on the meeting, Q-2): kernel/ is no longer left out as a directory. C-1 (9be3ab9) moved
#: the syntactic cross-checks into kernel/identity.py, which the directory rule then covered for a reason not true of
#: it. Every module under kernel/ is walked, but those listed here by name, each with the gate that governs its text
#: and where that gate is read; a module that comes to kernel/ later is walked without a list edit.
KERNEL_LISTED = {
    "kernel/assemble.py": ("the Stmt, Cert and Tie texts assemble() returns each pass validate_module, and the Cert "
                           "require_cert_theorem, before any build (kernel/pipeline.py :782-785; a refusal is "
                           "GATE_ERROR, row 3); reassemble() joins those three validated and built texts under a "
                           "header comment"),
}


def _walked(rel: str) -> bool:
    """A module under src/telperion is walked unless its directory is left out or it is a listed kernel module."""
    return not rel.startswith(tuple(EXCLUDED_DIRS_W)) and rel not in KERNEL_LISTED


_MSG = "a message or help text: its line only begins with a Lean word"
_PARSE = "a parser or pattern over Lean text, not a writer of it"
_TERM = ("returns a Lean TERM, not a declaration or a module; a term reaches a file only spliced into a "
         "writer's text, and that text is gated where it is returned or at emit()")
#: bb's review of the meeting's staging (k-1): the five writers of the judge's own replay text, kind "replay". For each,
#: every value that goes into its text and the control it passed before it does: (what, path under src/telperion,
#: line, the text quoted from that line). Read in full (C9_MEETING_STAGED2 console, section 1): no value without one.
REPLAY_CONTROLS = {
    ("kernel/batch.py", "TiedSection.render"): (
        ("ns: a fixed vocabulary and an int (render_batch)", "kernel/batch.py", 109,
         'return f"{_BASE[section.key]}_{i}"'),
        ("ns: held again by the inner's as_section", "checks/lean_replay.py", 763,
         "if not _SECTION_NS_RE.fullmatch(ns):"),
        ("the tie's nonce: 32 lowercase hex characters", "kernel/batch.py", 166,
         'if not re.fullmatch(r"[0-9a-f]{32}", self.nonce):'),
        ("the inner section's text: its own renderer's controls (render_composite's entry)", "kernel/composite.py", 78,
         "if any(k not in KEYS for k in keys):"),
    ),
    ("kernel/batch.py", "render_batch"): (
        ("section keys: composite's plan check on every group", "kernel/batch.py", 121,
         "plan_of([s.inner if isinstance(s, TiedSection) else s for s in g])"),
        ("section keys: KEYS", "kernel/composite.py", 78, "if any(k not in KEYS for k in keys):"),
        ("ns: a fixed vocabulary and an int", "kernel/batch.py", 109, 'return f"{_BASE[section.key]}_{i}"'),
        ("heartbeats: an int", "kernel/batch.py", 138, 'WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats)))'),
    ),
    ("kernel/batch.py", "render_witnessed"): (
        ("the plan: tied witnessed S3 sections only", "kernel/batch.py", 209,
         "if not all(isinstance(s, TiedSection) and isinstance(s.inner, WitnessedS3Section) for s in sections):"),
        ("ns: S3W_ and an int", "kernel/batch.py", 223,
         'parts = [s.render(f"S3W_{i}") for i, s in enumerate(sections)]'),
        ("the witness: R2's own, a function of the symbol count", "kernel/sections.py", 171,
         "if r2_witness(n) is None or w != r2_witness(n):"),
        ("the theorem name: plain identifier components", "checks/negation_probe.py", 191,
         'if not _IDENT_RE.fullmatch(c) or any(ch in c for ch in "λΠΣ"):'),
        ("the theorem name: JSON-escaped string data", "checks/negation_probe.py", 198,
         "json.dumps(c, ensure_ascii=False) for c in name_components(name)"),
        ("heartbeats: an int", "kernel/batch.py", 225, 'WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats)))'),
    ),
    ("kernel/composite.py", "render_composite"): (
        ("section keys: KEYS", "kernel/composite.py", 78, "if any(k not in KEYS for k in keys):"),
        ("ns: a fixed vocabulary and an int", "kernel/composite.py", 66,
         'return {"AUDIT": "Audit", "TIE": "Tie", "FP": "Fingerprint", "PROBE": f"Probe{i}"'),
        ("heartbeats: an int", "kernel/composite.py", 107, '_WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats)))'),
        ("AUDIT's nonce: alphanumeric", "checks/audit.py", 313, 'if not re.fullmatch(r"[A-Za-z0-9]+", nonce):'),
        ("AUDIT's targets: each component string data", "checks/audit.py", 320, '"__TARGETS__": names(spec.targets),'),
        ("TIE's rand: 16 lowercase hex characters", "kernel/identity.py", 88,
         'if not re.fullmatch(r"[0-9a-f]{16}", rand or ""):'),
        ("FP's targets: identifiers or guillemet-quoted", "checks/fingerprint.py", 559,
         'return "[" + ", ".join(lean_name_literal(n) for n in names) + "]"'),
        ("FP's targets: no closing quote inside a quoted component", "checks/lean_text.py", 24, 'if "»" in p:'),
        ("FP's nonce: its one source on every src path (no check of its own; a note)", "kernel/sections.py", 51,
         "return nonce if nonce is not None else secrets.token_hex(16)"),
        ("PROBE's and S3's theorem: plain identifier components", "checks/negation_probe.py", 191,
         'if not _IDENT_RE.fullmatch(c) or any(ch in c for ch in "λΠΣ"):'),
        ("TELE's theorem: the name rule", "kernel/telescope.py", 404, "check_name(theorem)"),
    ),
    ("kernel/telescope.py", "render_tele_callback"): (
        ("the theorem name: the name rule", "kernel/telescope.py", 404, "check_name(theorem)"),
        ("the theorem name: string data", "kernel/telescope.py", 412, "negation_probe._lean_name_expr(theorem)"),
        ("the theorem name: an escaped string literal", "kernel/telescope.py", 413,
         "negation_probe._lean_string(theorem)"),
    ),
}
#: Names left out, each with its reason: G-4's ten, bb's (f) twelve check-kind functions, and the non-writers the
#: widened walker found (RED-W, C9_RED_W_console.txt).
EXCLUDED_W = {**{(f, n): r for (f, n), r in EXCLUDED.items()}, **{
    ("statement_match.py", "statement_match_check"): "check text compiled by the tie harness (bb (f))",
    ("statement_match.py", "def_identity_check"): "check text compiled by the tie harness (bb (f))",
    ("signature_gate.py", "check_signatures"): "signature guard text compiled by the gate's own check (bb (f))",
    # C-9 meets C-1 (bb's ruling on the meeting, Q-2): the syntactic cross-checks C-1 moved to kernel/identity.py, by
    # name, with their own reasons; each compiles its text with the runner its caller passes, and the only callers are
    # the aliases statement_match.py and signature_gate.py, which pass the dev-loop runner verify.verify_lean
    ("kernel/identity.py", "build_sig_guards"): (
        "the guard block (`theorem <name>__sig_guard : <type> := <name>`), compiled only by check_signatures: check "
        "text, not a proof handed on"),
    ("kernel/identity.py", "check_signatures"): ("builds the guard file and compiles it with the runner its caller "
                                                 "passes (signature_gate.py's alias: verify_lean): check text"),
    ("kernel/identity.py", "def_identity_check"): ("builds one `example ... := Iff.rfl` check and compiles it with the "
                                                   "runner its caller passes (statement_match.py's alias): check text"),
    ("kernel/identity.py", "statement_match_check"): (
        "builds `theorem __sigmatch_...` checks and compiles them with the runner its caller passes "
        "(statement_match.py's alias): check text"),
    # the kernel modules now walked (bb's ruling on the meeting, Q-2); the judge's own replay text is kind "replay",
    # each entry with its own controls (REPLAY_CONTROLS, bb's review k-1)
    **{k: "the judge's own replay text, which the kernel path writes and runs; " + "; ".join(c[0] for c in ctl)
       for k, ctl in REPLAY_CONTROLS.items()},
    ("kernel/batch.py", "goal_facts"): _MSG + " ('section RAISED')",
    ("kernel/sections.py", "view_of"): _MSG + " ('section RAISED')",
    ("kernel/verdict.py", "composite_facts"): _MSG + " ('section RAISED')",
    ("kernel/verdict.py", "judge"): _MSG + " ('open')",
    ("kernel/validate.py", "validate_input"): _MSG + " ('theorem name')",
    ("kernel/composite.py", "split_sections"): _PARSE + " (the replay's section lines)",
    ("kernel/validate.py", "require_cert_theorem"): _PARSE + " (the Cert text's theorem)",
    ("kernel/validate.py", "validate_module"): _PARSE + " (the deny-list fence over GIVEN module text)",
    # the `#` commands (Q-4): one newly seen holder, not Lean
    ("source_mining_challenges.py", "parse_challenge_config"): _MSG + " ('#challenge:' is a tag of posted text)",
    ("verify.py", "verify_lean"): "the dev-loop compile of given text plus #print axioms lines (bb (f))",
    ("cert_meta.py", "measure_heartbeats"): "a measurement file compiled once (bb (f))",
    ("kernel_vacuity.py", "row_text"): "vacuity probe text, holds sorry on purpose (bb (f))",
    ("metacircular.py", "structural_accepts"): "a probe, holds sorry on purpose (bb (f))",
    ("lean_server.py", "LeanServer.probe"): "a probe sent to a running Lean server (bb (f))",
    ("closure_audit.py", "render_audit_script"): "the closure-audit script, a check (bb (f))",
    ("repair.py", "repair_lean"): "a rewriter of given Lean text, whose result is re-verified (bb (f))",
    ("certify.py", "profile_report"): _MSG + " ('instance(s) in ...')",
    ("circularity.py", "circularity_check"): _MSG + " ('lemma vs goal')",
    ("cli.py", "cmd_certify"): _MSG + " ('instance(s), ...')",
    ("cli.py", "cmd_package"): _MSG + " ('instance(s), hash ...')",
    ("cli.py", "cmd_p2m_triage"): _MSG + " ('theorem')",
    ("cli.py", "cmd_mission_audit_crosscheck"): _MSG + " ('theorem(s) agree ...')",
    ("cli.py", "cmd_mission_rejudge_record"): _MSG + " ('open')",
    ("cli.py", "cmd_fingerprint"): _MSG + " ('theorem')",
    ("cli.py", "main"): _MSG + " (the subcommand 'open-leaves')",
    ("latex.py", "latex_appendix"): "LaTeX table text ('instance & grid point ...'), not Lean",
    ("mcp_server.py", "mission_open_leaves"): _MSG + " (the tool name 'open-leaves')",
    ("prove2me/triage.py", "triage"): _MSG + " (the label 'open')",
    ("tie_regime.py", "envelope_tail_case"): "returns a case label ('open'), not Lean",
    ("kernel_vacuity.py", "vacuity_outcome"): "a dict key 'theorem' in a result record, not Lean",
    ("boundary.py", "lab_imports"): _PARSE + " (import lines)",
    ("door_b_names.py", "qualified_names"): _PARSE + " (namespace lines)",
    ("islands.py", "parse_overlay"): _PARSE,
    ("islands.py", "overlay_problems"): _MSG + " (a problem report)",
    ("islands.py", "upstream_problems"): _MSG + " (a problem report)",
    ("islands.py", "evaluate_replay"): _MSG + " (a problem report)",
    ("islands.py", "island_table_problem"): _MSG + " (a problem report)",
    ("islands.py", "evaluate_check_replay"): _MSG + " (a problem report)",
    ("islands.py", "read_inner"): _PARSE,
    ("port_match.py", "decl_kind"): _PARSE,
    ("port_match.py", "statement_text"): _PARSE,
    ("scaled_interval_v2_prelude.py", "scaled_interval_v2_statement_blocks"):
        _PARSE + " (the prelude's statement blocks, PIN-1)",
    ("lean_lint.py", "lint_lean_text"): _PARSE + " (its issue messages; it holds 'sorry' as a pattern)",
    ("cilog.py", "CATALOG"): "data: notes of CI lessons, prose",
    ("vacuity_probes.py", "ZOO"): "data: probe statements compiled by the vacuity harness (holds sorry on purpose)",
    ("lean.py", "LeanProfile.file_shell"):
        "emit()'s own assembly step: the prelude and bodies it joins are gated in emit()",
    ("prove2me/workspace.py", "Workspace.scratch_project"):
        "a project root file of imports only (as ROOT_LEAN_TEMPLATE)",
    # bb's ruling on the name net's 18 (WORD R1C-B15)
    **{k: _TERM for k in (
        ("emit_enclosure_tree.py", "lean_expr"), ("emit_facts.py", "int_expr_lean"),
        ("emit_gap_budget_multiplicity.py", "lean_poly"), ("emit_mobius_tangent_cell.py", "F_lean"),
        ("emit_mobius_tangent_cell.py", "sympy_to_lean"),
        ("emit_range_completeness.py", "SquarefreeSurrogate.real_lean"),
        ("expr.py", "den_lean"), ("expr.py", "expr_lean"), ("expr.py", "poly_lean"), ("expr.py", "poly_positive_lean"),
        ("expr.py", "rat_lean"))},
    ("cli.py", "cmd_lint_lean"): "reads GIVEN Lean files and reports lint issues; writes no Lean",
    ("mcp_server.py", "audit_lean"): "an MCP tool that audits GIVEN Lean text; returns a report, writes no Lean",
    ("normalize.py", "normalize_lean"): ("rewrites GIVEN Lean cosmetically; its output goes to a comparison of two "
                                         "texts, not to a file"),
    ("metacircular.py", "Probe.lean"): "a probe's own text, checker-side (as structural_accepts)",
    ("hub_objective.py", "hub_dom_cert"): "returns (ok, a certificate dict); no Lean text",
    ("prove2me/workspace.py", "Workspace.scaffold_lift"): (
        "writes a Python family.py stub and, as DATA (formal_statement.txt), the platform's Lean statement verbatim; "
        "that text is built only by the attempt, the foreign-Lean row's subject (bb's ruling on the meeting, Q-6)"),
    ("vacuity_battery.py", "derive_v9_prelude"): "derives a probe prelude for the vacuity harness, checker-side",
}}
#: Public Lean text reached only through emit(): each held by a caller read (the row below), not gated.
REACHED_VIA_EMIT = {
    ("lean.py", "DEFAULT_SKELETONS"): ("read by LeanProfile.skeleton(), whose callers are Emitter methods (emit.py) "
                                       "and provenance.family_hash (a hash, not a write)"),
    # bb's ruling on the meeting, Q-5 (its earlier reason "check text compiled by the tie harness" was wrong here)
    ("kernel/identity.py", "statement_match_example"): (
        "its `example` line is returned by Emitter.emit_gate (workflow.py) alone, whose every call is in an Emitter "
        "method: the line goes into a generated body, which emit() puts through gated_text (workflow.py :305-309); "
        "the call-site row below"),
}
#: bb's ruling (WORD R1C-B15): each exclusion's kind. writer-excluded: it writes Lean, left out with its reason;
#: term: it returns a Lean TERM (the row below holds that its own literals hold no declaration); reader: it reads or
#: rewrites GIVEN Lean; none: it holds no Lean text (messages, data, Python); replay (bb's review k-1): the judge's
#: own replay text, which the kernel path writes and RUNS, each entry with the controls of what goes into it.
KINDS = ("writer-excluded", "term", "reader", "none", "replay")
_WRITER_EXCLUDED = {
    ("scaffold.py", "ROOT_LEAN_TEMPLATE"), ("statement_match.py", "statement_match_check"),
    ("statement_match.py", "def_identity_check"),
    ("signature_gate.py", "check_signatures"), ("verify.py", "verify_lean"),
    ("kernel/identity.py", "build_sig_guards"), ("kernel/identity.py", "check_signatures"),
    ("kernel/identity.py", "def_identity_check"), ("kernel/identity.py", "statement_match_check"),
    ("prove2me/workspace.py", "Workspace.scaffold_lift"),
    ("cert_meta.py", "measure_heartbeats"), ("kernel_vacuity.py", "row_text"),
    ("metacircular.py", "structural_accepts"),
    ("lean_server.py", "LeanServer.probe"), ("closure_audit.py", "render_audit_script"), ("vacuity_probes.py", "ZOO"),
    ("lean.py", "LeanProfile.file_shell"), ("prove2me/workspace.py", "Workspace.scratch_project"),
    ("metacircular.py", "Probe.lean"), ("vacuity_battery.py", "derive_v9_prelude"),
}
_READER = {
    ("emitter_sensitivity.py", "REFUTATION_REGISTRY"), ("repair.py", "repair_lean"), ("boundary.py", "lab_imports"),
    ("door_b_names.py", "qualified_names"), ("islands.py", "parse_overlay"), ("islands.py", "read_inner"),
    ("port_match.py", "decl_kind"), ("port_match.py", "statement_text"), ("lean_lint.py", "lint_lean_text"),
    ("cli.py", "cmd_lint_lean"), ("mcp_server.py", "audit_lean"), ("normalize.py", "normalize_lean"),
    ("kernel/composite.py", "split_sections"), ("kernel/validate.py", "require_cert_theorem"),
    ("kernel/validate.py", "validate_module"), ("scaled_interval_v2_prelude.py", "scaled_interval_v2_statement_blocks"),
}
KIND_W = {k: ("term" if r == _TERM else "replay" if k in REPLAY_CONTROLS else "writer-excluded" if k in _WRITER_EXCLUDED
              else "reader" if k in _READER else "none") for k, r in EXCLUDED_W.items()}


#: bb's R-24, the by-name net: writers that assemble Lean only from other returns, so they hold no Lean literal of
#: their own and the literal walker cannot see them. Each must call gated_text (the row below).
ASSEMBLED = {
    ("padic.py", "valuation_facts_lean"), ("flag_discharge.py", "FlagDischargeCertificate.lean"),
    ("comparator.py", "render_challenge_scaffold"), ("comparator.py", "render_sharded_challenge_scaffolds"),
    ("emit_turing_band.py", "emit_turing_band_instantiation"),   # NOTE R1C-B17: no literal, a name no pattern held
    ("emit_bohr_mollerup_gamma_ratio.py", "bohr_mollerup_prelude_lean"),
    ("emit_interval_gram_inertia.py", "interval_gram_inertia_prelude_lean"),
    ("emit_nat_root_bracket_table.py", "nat_root_bracket_prelude_lean"),
    ("emit_quadratic_order_root_table.py", "quadratic_order_root_prelude_lean"),
    ("emit_scaled_interval_eval.py", "scaled_interval_prelude_lean"),
}
#: bb's R-24, the NAME net: writer-like names (`*_lean`, `lean_*`, a method named `lean` or `lean_module`,
#: `*_prelude*`, `*_module`, `*scaffold*`, `*_cert`).
NAME_NET = re.compile(r"(_lean$|^lean_|^lean$|_prelude|_module$|scaffold|_cert$)")


def _is_emitter(cls) -> bool:
    return any((getattr(b, "id", None) or getattr(b, "attr", "")).endswith("Emitter") for b in cls.bases)


def _public_defs():
    """(path under src/telperion, qualified name, node, docstring ids): every public top-level function or constant,
    and every public method of a class that is not an Emitter, in every module _walked() admits (not
    under EXCLUDED_DIRS_W, not in KERNEL_LISTED)."""
    for p in sorted(SRC.rglob("*.py")):
        rel = p.relative_to(SRC).as_posix()
        if not _walked(rel):
            continue
        tree = ast.parse(p.read_text(encoding="utf-8"))
        docs = _docstring_ids(tree)
        cands = list(_top(tree))
        for cls in (n for n in tree.body if isinstance(n, ast.ClassDef) and not _is_emitter(n)):
            cands += [(f"{cls.name}.{m.name}", m) for m in cls.body if isinstance(m, ast.FunctionDef)]
        for name, node in cands:
            if name.rsplit(".", 1)[-1].startswith("_") or getattr(node, "value", 0) is None:
                continue
            yield rel, name, node, docs


def src_lean_writers():
    """The literal walker: (path, qualified name, node) for each public def of _public_defs() whose string literals
    (docstrings excepted) hold a line that starts a Lean command. An Emitter's methods are emit()'s path; a private
    name is a helper of a public one.

    THE LIMIT (bb's R-24): a writer that assembles Lean only from other returns holds no Lean literal, so this walker
    does not see it. Two nets cover that: ASSEMBLED (by name) and NAME_NET (by a writer-like name); the private
    walk (bb's R-31) sees a private holder of Lean literals and holds its public callers. What is still unseen is
    a writer that assembles Lean only from other PUBLIC returns, under a name outside the patterns.
    A Lean TERM (kind "term") is gated where it is spliced: in the writer's text that holds it, or at emit()."""
    return [(rel, name, node) for rel, name, node, docs in _public_defs()
            if any(LEAN.search(s) for s in _strings(node, docs))]


def _gated(node) -> bool:
    return _calls_gate(node if isinstance(node, ast.FunctionDef) else node.value)


def test_G4w_every_src_lean_writer_or_method_is_gated_or_excluded():
    # a kind-"term" exclusion is left out of the NAME net only: if it ever holds a declaration literal, this walker
    # flags it as a writer (bb's ruling, WORD R1C-B15)
    excluded = {k for k, kind in KIND_W.items() if kind != "term"}
    ungated = [f"{rel}:{name}" for rel, name, node in src_lean_writers()
               if (rel, name) not in excluded and (rel, name) not in REACHED_VIA_EMIT and not _gated(node)]
    assert ungated == [], f"{len(ungated)} src Lean writer(s) neither gated nor excluded: {ungated}"


def _defines(body, name: str) -> bool:
    """bb's x-1: `name` (dotted) is defined in `body`: each part a def, a class or an assignment at its level."""
    head, _, rest = name.partition(".")
    for n in body:
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.name == head:
            return not rest or (isinstance(n, ast.ClassDef) and _defines(n.body, rest))
        targets = n.targets if isinstance(n, ast.Assign) else [n.target] if isinstance(n, ast.AnnAssign) else []
        if not rest and any(isinstance(tg, ast.Name) and tg.id == head for tg in targets):
            return True
    return False


def test_G4w_each_exclusion_names_something_that_exists():
    """bb's R-24, in the form of bb's x-1 (C-9's third commit): by the name EXISTING, read from its module's SOURCE by
    ast, not by the walker seeing it. It imports none of the named modules, so it gives the same answer in every CI
    job: mcp_server.py, which exits at import without the optional mcp package, is read like any other file."""
    missing = [f"{rel}:{name}" for rel, name in [*EXCLUDED_W, *REACHED_VIA_EMIT, *ASSEMBLED]
               if not _defines(ast.parse((SRC / rel).read_text(encoding="utf-8")).body, name)]
    assert missing == [], missing


def test_G4w_control_a_name_that_does_not_exist_is_missing():
    body = ast.parse("class C:\n    def m(self):\n        pass\n\nX = 1\n\ndef f():\n    pass\n").body
    assert [n for n in ("C", "C.m", "X", "f") if not _defines(body, n)] == []
    assert [n for n in ("C.x", "Y", "f.m", "X.m") if _defines(body, n)] == []


def test_G4w_each_assembled_writer_calls_gated_text():
    defs = {(rel, name): node for rel, name, node, _ in _public_defs()}
    ungated = sorted(f"{rel}:{name}" for rel, name in ASSEMBLED if not _gated(defs[(rel, name)]))
    assert ungated == [], f"{len(ungated)} assembled writer(s) do not call gated_text: {ungated}"


#: bb's R-31/R-32 (WORDs R1C-B18, B19): two more patterns. `emit_*`: every PUBLIC top-level function so named in an
#: emit_* module (not an Emitter method); `*_instantiation`.
INST_NET = re.compile(r"_instantiation$")


def _name_net(rel: str, name: str) -> bool:
    last = name.rsplit(".", 1)[-1]
    emit_fn = "." not in name and rel.rsplit("/", 1)[-1].startswith("emit_") and name.startswith("emit_")
    return bool(NAME_NET.search(last) or INST_NET.search(last) or emit_fn)


def test_G4w_the_name_net_finds_no_unlisted_writer_like_name():
    seen = {(rel, name) for rel, name, _ in src_lean_writers()}
    caught = sorted(f"{rel}:{name}" for rel, name, node, _ in _public_defs()
                    if _name_net(rel, name) and (rel, name) not in seen
                    and (rel, name) not in ASSEMBLED and (rel, name) not in EXCLUDED_W
                    and (rel, name) not in REACHED_VIA_EMIT and not _gated(node))
    assert caught == [], f"{len(caught)} writer-like name(s) on no list: {caught}"


def test_G4w_default_skeletons_reach_a_file_only_through_emit():
    """REACHED_VIA_EMIT's caller read: every `.skeleton(` call and every DEFAULT_SKELETONS reference in src sits in an
    Emitter's method, in LeanProfile (lean.py), or in provenance.family_hash."""
    stray = []
    for p in sorted(SRC.rglob("*.py")):
        rel = p.relative_to(SRC).as_posix()
        tree = ast.parse(p.read_text(encoding="utf-8"))
        allowed = set()
        for cls in (n for n in tree.body if isinstance(n, ast.ClassDef)):
            if _is_emitter(cls) or (rel == "lean.py" and cls.name == "LeanProfile"):
                allowed |= {id(x) for x in ast.walk(cls)}
        for fn in (n for n in tree.body if isinstance(n, ast.FunctionDef)):
            if rel == "provenance.py" and fn.name == "family_hash":
                allowed |= {id(x) for x in ast.walk(fn)}
        for x in ast.walk(tree):
            hit = ((isinstance(x, ast.Call) and getattr(x.func, "attr", None) == "skeleton")
                   or (isinstance(x, ast.Name) and x.id == "DEFAULT_SKELETONS" and isinstance(x.ctx, ast.Load)))
            if hit and id(x) not in allowed:
                stray.append(f"{rel}:{x.lineno}")
    assert stray == [], stray


def test_G4w_each_exclusion_has_a_kind():
    assert set(KIND_W) == set(EXCLUDED_W) and set(KIND_W.values()) <= set(KINDS)
    assert {k for k, v in KIND_W.items() if v == "term"} == {k for k, r in EXCLUDED_W.items() if r == _TERM}


def _declaration_literals(node, docs) -> list[str]:
    return [m.group(0).strip() for s in _strings(node, docs) for m in [LEAN.search(s)] if m]


def test_G4w_a_term_renderer_holds_no_declaration_literal():
    """bb's ruling: a kind-"term" exclusion's own string literals hold no line that starts a Lean command (the
    walker's test, which is why only the name net saw them). If one gains such a literal, the walker flags it too."""
    defs = {(rel, name): (node, docs) for rel, name, node, docs in _public_defs()}
    bad = {f"{rel}:{name}": _declaration_literals(*defs[(rel, name)])
           for (rel, name), kind in KIND_W.items() if kind == "term"}
    assert {k: v for k, v in bad.items() if v} == {}


def test_G4w_control_a_declaration_literal_in_a_term_renderer_is_flagged():
    tree = ast.parse('def rat_lean(q):\n    return "theorem planted : True := trivial"\n')
    assert _declaration_literals(tree.body[0], _docstring_ids(tree)) == ["theorem"]


# ---------------------------------------------------------------- G-4p the private walk (bb's R-31, WORD R1C-B18)

#: Private holders of Lean literals excluded by name, each with its kind and reason (as EXCLUDED_W). Read one by one
#: (C9_C2_GREEN2 console); the rest of the 59 are gated or held by the caller read.
_PMSG = "a message or problem text: its line only begins with a Lean word"
_PROBE = "a Python probe text for a self-check row, run by python3 inside the confinement; writes no Lean"
PRIVATE_EXCLUDED: dict = {
    **{k: {"kind": "none", "reason": _PMSG} for k in (
        ("certificates.py", "CertifiedFamily.__post_init__"),   # R1C C-2c moved the class from certify.py
        ("cli.py", "_compositional_parts"),
        ("cli.py", "_kernel_signals.__enter__"), ("cli.py", "_kernel_status_line"), ("cli.py", "_resolve_emit"),
        ("emit_lfunction_product.py", "_self_test"), ("emit_zero_free_cosine.py", "_self_test"),
        ("islands.py", "_evidence_problems"), ("islands.py", "_inner_problems"), ("islands.py", "_probe_problems"),
        ("islands.py", "_recording_words"), ("islands.py", "_registered_extracts"), ("islands.py", "_replay_problems"),
        ("islands.py", "_schema"))},
    ("islands.py", "_full_name"): {"kind": "reader", "reason": _PARSE + " (an overlay's namespace scopes)"},
    ("islands.py", "_scope_step"): {"kind": "reader", "reason": _PARSE + " (an overlay's namespace/section lines)"},
    ("nonvacuity.py", "_iter_theorem_statements"): {"kind": "reader", "reason": _PARSE + " (GIVEN Lean's theorems)"},
    ("gap_fill.py", "_extract_theorem"): {"kind": "reader", "reason": (
        "cuts one theorem block out of the text emit() returned (gated there); writes no Lean of its own")},
    # the gap filler's closed grammar (R1C gap_fill, r-6): its one Lean-looking literal is the token name "open"
    ("gap_fill.py", "_check_grammar"): {"kind": "reader", "reason": (
        "parses a GIVEN statement against a closed token grammar; its literals are token names and refusal reasons; "
        "it returns None or raises _NotThisFamily, which match_log_enclosure turns into None and a reason; writes no "
        "Lean")},
    ("gap_fill.py", "_base_follows_a_unary_minus"): {"kind": "reader", "reason": (
        "reads _check_grammar's token list of a GIVEN statement; its literals are token names; returns a bool; "
        "writes no Lean")},
    ("emit_bohr_mollerup_gamma_ratio.py", "_render_instance"): {"kind": "writer-excluded", "reason": (
        "its text reaches a file through BohrMollerupGammaRatioEmitter (emit()); its one other use is the module's "
        "__main__ demo, which prints it")},
    ("emit_mobius_tangent_cell.py", "_sides_theorem"): {"kind": "writer-excluded", "reason": (
        "its text reaches a file through MobiusTangentCellEmitter (emit()); verify_certificate calls it only for its "
        "refusal and discards the text")},
    ("negative_control.py", "_splice_prelude"): {"kind": "writer-excluded", "reason": (
        "splices a prelude into a control file built to FAIL (assert_kernel_rejects) or into signature_gate's check "
        "file (check_signatures, excluded): checker-side")},
    # the kernel modules now walked (bb's ruling on the meeting, Q-2)
    **{k: {"kind": "none", "reason": _PMSG} for k in (
        ("kernel/composite.py", "_check"), ("kernel/sections.py", "_ProbeLike.__init__"),
        ("kernel/pipeline.py", "_section_error"), ("kernel/validate.py", "_check_args"))},
    **{k: {"kind": "reader", "reason": _PARSE + " (the validate fence's own token patterns over GIVEN module text)"}
       for k in (("kernel/validate.py", "_decls"), ("kernel/validate.py", "_imports"),
                 ("kernel/validate.py", "_namespace"), ("kernel/validate.py", "_tokens"))},
    ("kernel/pipeline.py", "_prepare"): {"kind": "reader", "reason": (
        "rewrites one import line of the Tie text assemble() built, so that validate_module reads the module the cache "
        "names; writes no Lean of its own (kernel/pipeline.py :780-784)")},
    # B-3 (bb 270d6649, o-1): two self-check rows of the bubblewrap backend, by file and qualified name
    ("confine_bwrap.py", "BwrapBackend._row_credentials"): {"kind": "none", "reason": _PROBE},
    ("confine_bwrap.py", "BwrapBackend._row_net"): {"kind": "none", "reason": _PROBE},
    ("confine_bwrap.py", "BwrapBackend._row_env"): {"kind": "none", "reason": _PROBE},   # B-3 addendum 9 (r-3)
}


def _module_units(tree):
    """(qualified name, node, in an Emitter class) for each top-level function and each method of a top-level class."""
    for n in tree.body:
        if isinstance(n, ast.FunctionDef):
            yield n.name, n, False
        elif isinstance(n, ast.ClassDef):
            em = _is_emitter(n)
            for m in n.body:
                if isinstance(m, ast.FunctionDef):
                    yield f"{n.name}.{m.name}", m, em


def _private_index(src=None):
    """Per module: its units, the private holders (a private top-level function or private method of a non-Emitter
    class whose own string literals hold a Lean command line), and every reference to a private name: for each, the
    chain of enclosing defs and classes. A private name imported by another module (`from .m import _x`) is read
    there too."""
    src = src or SRC
    mods = {}
    for p in sorted(src.rglob("*.py")):
        rel = p.relative_to(src).as_posix()
        if not _walked(rel):
            continue
        mods[rel] = ast.parse(p.read_text(encoding="utf-8"))
    holders, units, refs = {}, {}, {}
    for rel, tree in mods.items():
        docs = _docstring_ids(tree)
        for q, node, em in _module_units(tree):
            units[(rel, q)] = (node, em)
            if q.rsplit(".", 1)[-1].startswith("_") and not em and not q.split(".")[0].endswith("Emitter"):
                if any(LEAN.search(s) for s in _strings(node, docs)):
                    holders[(rel, q)] = node
    imported = {}  # (importer rel, local name) -> (target rel, name)
    for rel, tree in mods.items():
        pkg = rel.split("/")[:-1]
        for n in ast.walk(tree):
            if isinstance(n, ast.ImportFrom) and n.level:
                base = pkg[: len(pkg) - (n.level - 1)] + (n.module.split(".") if n.module else [])
                for a in n.names:
                    if a.name.startswith("_"):
                        imported[(rel, a.asname or a.name)] = ("/".join(base) + ".py", a.name)

    def visit(rel, node, chain):
        for c in ast.iter_child_nodes(node):
            nm = (c.id if isinstance(c, ast.Name) else c.attr if isinstance(c, ast.Attribute) else None)
            if nm and nm.startswith("_"):
                tgt = imported.get((rel, nm), (rel, nm))
                refs.setdefault(tgt, []).append((rel, chain))
            visit(rel, c, chain + [c] if isinstance(c, (ast.FunctionDef, ast.ClassDef, ast.Lambda)) else chain)
    for rel, tree in mods.items():
        visit(rel, tree, [])
    return mods, holders, units, refs


def private_holder_status(src=None):
    """For each private holder: "gated" (it calls gated_text), "held" (every reference to it sits in a def that calls
    gated_text, in an Emitter class (emit()'s path), or in a private def that is itself held), "excluded"
    (PRIVATE_EXCLUDED), or "unheld: <why>"."""
    mods, holders, units, refs = _private_index(src)

    def ref_name(rel, chain):
        top = chain[0]
        if isinstance(top, ast.ClassDef) and len(chain) > 1 and isinstance(chain[1], ast.FunctionDef):
            return rel, f"{top.name}.{chain[1].name}"
        return rel, getattr(top, "name", None)

    def held(key, seen):
        if key in seen:
            return True, ""                       # a cycle adds no unheld caller
        seen = seen | {key}
        rs = refs.get((key[0], key[1].rsplit(".", 1)[-1]), [])
        if not rs:
            return False, "no reference"
        for rel, chain in rs:
            if not chain:
                return False, f"a module-level reference in {rel}"
            if any(isinstance(c, ast.ClassDef) and _is_emitter(c) for c in chain):
                continue
            if any(isinstance(c, ast.FunctionDef) and _calls_gate(c) for c in chain):
                continue
            caller = ref_name(rel, chain)
            if caller[1] is None or caller not in units:
                return False, f"an unread caller in {rel}"
            if caller[1].rsplit(".", 1)[-1].startswith("_"):
                ok, why = held(caller, seen)
                if ok:
                    continue
                return False, f"via {caller[0]}:{caller[1]} ({why})"
            return False, f"its public caller {caller[0]}:{caller[1]} is not gated"
        return True, ""

    out = {}
    for key, node in sorted(holders.items()):
        if _calls_gate(node):
            out[key] = "gated"
        elif key in PRIVATE_EXCLUDED:
            out[key] = "excluded"
        else:
            ok, why = held(key, frozenset())
            out[key] = "held" if ok else f"unheld: {why}"
    return out


def test_G4p_every_private_lean_holder_is_gated_held_or_excluded():
    bad = {f"{rel}:{q}": s for (rel, q), s in private_holder_status().items() if s.startswith("unheld")}
    assert bad == {}, f"{len(bad)} private Lean holder(s) neither gated, held by a caller read, nor excluded: {bad}"


def test_G4p_each_private_exclusion_names_a_holder_that_exists():
    st = private_holder_status()
    assert [k for k in PRIVATE_EXCLUDED if k not in st] == []
    assert all(set(v) == {"kind", "reason"} and v["kind"] in KINDS for v in PRIVATE_EXCLUDED.values())


def test_G4p_control_a_private_holder_with_an_ungated_public_caller_is_unheld(tmp_path):
    (tmp_path / "emit_planted.py").write_text(
        'def emit_planted_text(n):\n    return _render(n)\n\n\n'
        'def _render(n):\n    return f"theorem planted_{n} : True := trivial"\n', encoding="utf-8")
    assert private_holder_status(tmp_path) == {
        ("emit_planted.py", "_render"): "unheld: its public caller emit_planted.py:emit_planted_text is not gated"}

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


# ---------------------------------------------------------------- G-8 the writers no test reaches (bb's R-57)

def _flag_cert(m):
    """A real FlagDischargeCertificate: the zero potential with b0 set to the exact infimum, as from_flag_lp sets it."""
    from fractions import Fraction as Fr
    c = m.FlagDischargeCertificate(name="fd_row", dmax=3, b0=Fr(0), b1=Fr(0), b2=Fr(0), w={})
    b0 = min(c.residual(d, nbrs) for d, nbrs in c._types())
    return m.FlagDischargeCertificate(name="fd_row", dmax=3, b0=b0, b1=Fr(0), b2=Fr(0), w={})


_TIE = ("TieCherryWorst", "TieSlack", "MixedHubKKT", "HighDegreeTail", "MdStep", "MonotoneTail", "FreeClosure",
        "MdGeometricTail", "NearBroomUnimodality", "ExtremalityPriceMap", "BroomVsCherryOnI", "LeafExchange",
        "SCLInduction", "PerHubDecoupleResidual")
def _tie_writer(c):
    return lambda m: getattr(m, f"{c}Certificate")().lean_module()


#: bb's R-57/R-59 (WORDs R1C-B24, B25): each gated FUNCTION or METHOD of the modules no test reaches (by a direct
#: import, one hop through src, a package export, or certify's kind-string dispatch), run once on a real input; the
#: input is the module's own __main__ case where it has one (emit_polytope_max: d = 3, its cases 1 and 2), else the
#: class defaults. The two wrapped constants of such modules (emit_bilinear_corner.BILINEAR_CORNER_LEMMA,
#: emit_jensen_polynomial_hyperbolicity.THEOREM_TEMPLATE) get no row: their gate runs on their value at import.
UNREACHED = (
    ("emit_polytope_max", "multiaffine_lemma", lambda m: m.multiaffine_lemma(3)),
    ("flag_discharge", "FlagDischargeCertificate.lean_atom", lambda m: _flag_cert(m).lean_atom(1, (2,), "leaf")),
    ("flag_discharge", "FlagDischargeCertificate.lean_module", lambda m: _flag_cert(m).lean_module("FdRow")),
    ("flag_discharge", "FlagDischargeCertificate.lean", lambda m: _flag_cert(m).lean()),
    *(("tie_regime", f"{c}Certificate.lean_module", _tie_writer(c)) for c in _TIE),
)


@pytest.mark.parametrize("mod,name,run", UNREACHED, ids=[f"{m}.{n}" for m, n, _ in UNREACHED])
def test_G8_an_unreached_writers_output_passes_the_gate_unchanged(mod, name, run):
    text = run(importlib.import_module(f"telperion.{mod}"))
    assert isinstance(text, str) and text.strip() and _gate()(text) == text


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


# ---------------------------------------------------------------- C-9 meets C-1 (bb's ruling on the meeting)

def test_G4k_every_kernel_module_is_listed_with_its_gate_or_walked():
    """Q-2: no directory rule leaves kernel/ out; each listed module exists and names its gate; every other module under
    kernel/ is walked, so a module that comes there later is walked without a list edit."""
    assert not any("kernel/".startswith(d) or d.startswith("kernel/") for d in EXCLUDED_DIRS_W)
    mods = sorted(p.relative_to(SRC).as_posix() for p in (SRC / "kernel").rglob("*.py"))
    assert set(KERNEL_LISTED) <= set(mods), sorted(set(KERNEL_LISTED) - set(mods))
    assert all("kernel/" in reason and "validate" in reason for reason in KERNEL_LISTED.values())
    assert [m for m in mods if m not in KERNEL_LISTED and not _walked(m)] == []
    assert "kernel/identity.py" not in KERNEL_LISTED and _walked("kernel/identity.py")


def _call_sites(name: str, attr: bool):
    """(module, enclosing class or None, enclosing function) for each call of `name` under src: by Name when
    attr is False, by attribute when True."""
    out = []
    for p in sorted(SRC.rglob("*.py")):
        rel = p.relative_to(SRC).as_posix()
        tree = ast.parse(p.read_text(encoding="utf-8"))

        def visit(node, cls, fn):
            for c in ast.iter_child_nodes(node):
                if isinstance(c, ast.Call) and (getattr(c.func, "attr" if attr else "id", None) == name):
                    out.append((rel, cls, fn))
                visit(c, c if isinstance(c, ast.ClassDef) else cls,
                      c.name if isinstance(c, (ast.FunctionDef, ast.AsyncFunctionDef)) else fn)
        visit(tree, None, None)
    return out


def test_G4k_statement_match_example_reaches_a_file_only_through_an_emitter():
    """Q-5: statement_match_example is called by Emitter.emit_gate (workflow.py) alone, and every emit_gate call sits in
    a method of an Emitter class: so its line reaches a file only inside a body emit() gates."""
    assert [(r, getattr(c, "name", None), f) for r, c, f in _call_sites("statement_match_example", attr=False)] == [
        ("workflow.py", "Emitter", "emit_gate")]
    gates = _call_sites("emit_gate", attr=True)
    assert gates and [(r, getattr(c, "name", None), f) for r, c, f in gates if c is None or not _is_emitter(c)] == []


def test_G4k_scaffold_lift_is_held_as_a_writer_of_lean_data():
    """Q-6: scaffold_lift writes the platform's Lean statement as data (formal_statement.txt): its kind is
    writer-excluded and its reason names that file, which the workspace module still writes."""
    key = ("prove2me/workspace.py", "Workspace.scaffold_lift")
    assert KIND_W[key] == "writer-excluded" and "formal_statement.txt" in EXCLUDED_W[key]
    assert 'STATEMENT_FILE = "formal_statement.txt"' in (SRC / "prove2me" / "workspace.py").read_text(encoding="utf-8")


def test_G4k_the_pattern_sees_example_and_the_hash_commands():
    """Q-4: `example` and the `#` commands start a Lean command line; and the walk now sees the bare-`example` writer
    that showed the gap (kernel/identity.py's statement_match_example, held through REACHED_VIA_EMIT)."""
    for line in ("example : (2:ℕ) + 2 = 4 := by norm_num", "#print axioms t", "  #eval 1"):
        assert LEAN.search(line), line
    for not_lean in ("an example of a refusal", "args=${#args[@]}", "https://host/#narrow/stream/1"):
        assert not LEAN.search(not_lean), not_lean
    assert ("kernel/identity.py", "statement_match_example") in {(rel, n) for rel, n, _ in src_lean_writers()}


#: bb's review k-1: the kind "replay" is exactly these five; a sixth is entered on purpose
REPLAY_FIVE = {("kernel/batch.py", "TiedSection.render"), ("kernel/batch.py", "render_batch"),
               ("kernel/batch.py", "render_witnessed"), ("kernel/composite.py", "render_composite"),
               ("kernel/telescope.py", "render_tele_callback")}


def test_G4r_every_replay_entry_names_its_controls_and_the_kind_is_these_five():
    replay = {k for k, kind in KIND_W.items() if kind == "replay"}
    assert replay == set(REPLAY_CONTROLS) == REPLAY_FIVE, sorted(replay ^ REPLAY_FIVE)
    bad = {f"{rel}:{n}": ctl for (rel, n), ctl in REPLAY_CONTROLS.items()
           if not ctl or not all(len(c) == 4 and c[0] and (SRC / c[1]).is_file() and isinstance(c[2], int) and c[3]
                                 for c in ctl)}
    assert bad == {}, bad


def test_G4r_each_quoted_control_line_still_holds_its_text():
    """bb's review k-1: a control's entry cannot go stale silently when the source moves: the quoted text is on the
    quoted line, read from the source as the other rows read it."""
    stale = [f"{rel}:{n} -> {path}:{line} {quote!r}" for (rel, n), ctl in REPLAY_CONTROLS.items()
             for _what, path, line, quote in ctl
             if quote not in (SRC / path).read_text(encoding="utf-8").splitlines()[line - 1]]
    assert stale == [], stale
