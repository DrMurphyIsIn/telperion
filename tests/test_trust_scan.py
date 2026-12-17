"""K-0b C6 (O2-b): trust/scan.py is the one Lean declaration scanner. lint._NAME, lean_lint._DECL, bundle._THM_HEADER,
vacuity_battery._HEADER and nonvacuity._iter_theorem_statements delegate to `declarations`, each keeping its own
kinds (bb N-1). The differences this makes on the tracked corpus are the ones listed and ruled on
(K0B_C6_DIFFERENCES v0.1 7f680bf0; RULING_K0B_C6_DIFFERENCES 04263003): 8 comment false positives removed in
nonvacuity, 5 private/partial declarations now seen. Each is pinned here, and so is each hard form the corpus lacks
(bb L-1), the runtime occurrence check `unmatched_keywords`, and `refusals`. Neither of those two is wired into any
gate in K-0b."""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from telperion.trust import scan
from telperion.trust.scan import Decl, declarations, refusals, unmatched_keywords

ROOT = Path(__file__).resolve().parents[1]


def _short(text):
    return [(d.kind, d.name, d.line, d.modifiers, d.attributes) for d in declarations(text)]


# ---------------------------------------------------------------- the hard forms (bb L-1), one synthetic text each
def test_indented_inside_a_namespace():
    assert _short("namespace A\n  theorem t : True := trivial\nend A\n") == [("theorem", "t", 2, (), False)]


def test_indented_inside_a_mutual_block():
    text = "mutual\n  def f : Nat -> Nat\n    | _ => 0\n  def g : Nat -> Nat\n    | _ => 1\nend\n"
    assert _short(text) == [("def", "f", 2, (), False), ("def", "g", 4, (), False)]


def test_attribute_on_its_own_line():
    assert _short("@[simp]\ntheorem t : 1 = 1 := rfl\n") == [("theorem", "t", 2, (), True)]


def test_attribute_doc_comment_and_nested_brackets():
    text = "/-- doc -/\n@[simp, aesop safe [constructors]]\n/-- more -/\nlemma l : True := trivial\n"
    assert _short(text) == [("lemma", "l", 4, (), True)]


def test_stacked_modifiers():
    text = "private noncomputable def d : Nat := 0\n@[simp] private theorem t : True := trivial\n" \
           "protected nonrec def p : Nat := 1\n"
    assert _short(text) == [("def", "d", 1, ("private", "noncomputable"), False),
                            ("theorem", "t", 2, ("private",), True),
                            ("def", "p", 3, ("protected", "nonrec"), False)]


def test_local_scoped_and_deriving_instance():
    text = "local instance : Inhabited Nat := ⟨0⟩\nscoped instance foo : Inhabited Nat := ⟨1⟩\n" \
           "deriving instance Repr for Foo\n"
    assert _short(text) == [("instance", "", 1, ("local",), False), ("instance", "foo", 2, ("scoped",), False),
                            ("deriving instance", "", 3, (), False)]


def test_in_prefixes():
    text = "set_option maxHeartbeats 400000 in theorem a : True := trivial\n" \
           "open Real in\ntheorem b : True := trivial\n" \
           "open Foo Bar in @[simp] private lemma c : True := trivial\n"
    assert _short(text) == [("theorem", "a", 1, (), False), ("theorem", "b", 3, (), False),
                            ("lemma", "c", 4, ("private",), True)]


def test_anonymous_instance_and_example():
    text = "instance : Inhabited Nat := ⟨0⟩\nexample : 1 = 1 := rfl\nexample (n : Nat) : n = n := rfl\n"
    assert _short(text) == [("instance", "", 1, (), False), ("example", "", 2, (), False),
                            ("example", "", 3, (), False)]


def test_class_inductive_and_universe_name():
    assert _short("class inductive C : Prop\n  | mk\ntheorem t.{u} : True := trivial\n") == \
        [("class inductive", "C", 1, (), False), ("theorem", "t", 3, (), False)]


def test_comments_and_strings_are_not_declarations():
    text = '-- theorem a : True\n/- theorem b\n   lemma c -/\ndef s : String := "theorem d"\n'
    assert _short(text) == [("def", "s", 4, (), False)]


def test_offsets_point_into_the_source():
    text = "/- a comment -/ theorem t (x : Nat) : x = x := rfl\n"
    (d,) = declarations(text)
    assert text[d.pos:d.pos + len("theorem")] == "theorem" and text[d.pos:d.end] == "theorem t"


# ---------------------------------------------------------------- unmatched_keywords (bb L-1 (b)); not a gate
def test_unmatched_keywords_empty_on_every_hard_form():
    for text in ("namespace A\n  theorem t : True := trivial\nend A\n", "@[simp]\ntheorem t : 1 = 1 := rfl\n",
                 "set_option x 1 in theorem a : True := trivial\n", "deriving instance Repr for Foo\n",
                 "@[instance] def i : Inhabited Nat := ⟨0⟩\nattribute [local instance] i\n",
                 "class inductive C : Prop\n  | mk\n"):
        assert unmatched_keywords(text) == [], text


def test_unmatched_keywords_reports_what_declarations_missed():
    text = "theorem ok : True := trivial\nfoo theorem hidden : True := trivial\n"
    assert [d.name for d in declarations(text)] == ["ok"]
    assert unmatched_keywords(text) == [(2, "theorem")]


def test_unmatched_keywords_empty_on_the_corpus():
    files = subprocess.run(["git", "ls-files", "*.lean"], cwd=ROOT, capture_output=True, text=True,
                           check=True).stdout.split()
    assert len(files) >= 60
    bad = {f: u for f in files if (u := unmatched_keywords((ROOT / f).read_text(encoding="utf-8")))}
    assert bad == {}


# ---------------------------------------------------------------- refusals; not a gate in K-0b
def test_native_decide_in_a_comment_is_not_a_refusal_in_code_it_is():
    assert refusals("-- by native_decide\ntheorem t : True := trivial\n") == []
    assert refusals('def s := "sorry"\n/- admit -/\n') == []
    assert [(r.line, r.what) for r in refusals("theorem t : 2 = 2 := by\n  native_decide\n")] == \
        [(2, "native_decide")]


def test_refusals_names_each_kind():
    text = "theorem a : True := sorry\ntheorem b : True := by admit\naxiom ax : False\n" \
           "theorem c : True := Lean.ofReduceBool _ _ _\n"
    assert [(r.line, r.what) for r in refusals(text)] == \
        [(1, "sorry"), (2, "admit"), (3, "axiom ax"), (4, "Lean.ofReduceBool")]
    assert all(r.reason for r in refusals(text))


def test_scan_is_wired_into_kernel_validate_only():
    """K-0b C6 wired nothing; K-2 K2-3 (sheet v0.3 section 5) keeps its promise: kernel/validate refuses on a
    non-empty unmatched_keywords. Round One C-9 (O12) wires refusals() into lean_lint.gated_text, its one caller;
    kernel/validate still reads no refusals."""
    import re
    users = sorted(f.relative_to(ROOT).as_posix() for f in (ROOT / "src").rglob("*.py")
                   if re.search(r"unmatched_keywords|scan import[^\n]*refusals|scan\.refusals",
                                f.read_text(encoding="utf-8")))
    assert users == ["src/telperion/kernel/validate.py", "src/telperion/lean_lint.py", "src/telperion/trust/scan.py"]
    validate = (ROOT / "src/telperion/kernel/validate.py").read_text(encoding="utf-8")
    assert not re.search(r"\brefusals\b", validate)


# ---------------------------------------------------------------- the five delegations, and each listed difference
def test_old_scanner_regexes_are_gone():
    from telperion import bundle, lean_lint, lint, vacuity_battery
    assert not hasattr(lint, "_NAME") and not hasattr(lean_lint, "_DECL")
    assert not hasattr(bundle, "_THM_HEADER") and not hasattr(vacuity_battery, "_HEADER")


HPP = ROOT / "examples/hermitian_moment/lean/RHLinalg/HermitianPosPart.lean"
CI = ROOT / "missions/judge_tools/ComposeInspect.lean"


def test_1b_lint_sees_private_lemma_and_partial_def():
    from telperion.lint import LintError, lint_files
    for f, name in ((HPP, "real_posPart_mul_negPart"), (CI, "closureOf"), (CI, "constBinders")):
        text = f.read_text(encoding="utf-8")
        with pytest.raises(LintError, match=f"duplicate declaration '{name}'"):
            lint_files({"a.lean": text, "b.lean": f"theorem {name} : True := trivial\n"})


def test_1b_lint_sees_unsafe_def():
    from telperion.lint import LintError, lint_files
    with pytest.raises(LintError, match="duplicate declaration 'u'"):
        lint_files({"a.lean": "unsafe def u : Nat := 0\n", "b.lean": "def u : Nat := 1\n"})


def test_1b_lean_lint_and_bundle_see_the_private_lemma():
    from telperion import bundle, lean_lint
    text = HPP.read_text(encoding="utf-8")
    spans = [n for n, *_ in lean_lint._declaration_spans(lean_lint._strip_comments_and_strings(text))]
    assert "real_posPart_mul_negPart" in spans
    assert "real_posPart_mul_negPart" in [b["name"] for b in bundle.parse_theorems(text)]


GBM = ROOT / "examples/gap_budget_multiplicity/lean/GapBudgetMultiplicity.lean"


@pytest.mark.parametrize("rel,gone", [
    ("examples/gap_budget_multiplicity/lean/GapBudgetMultiplicity.lean", {"is"}),
    ("examples/hermitian_moment/lean/RHLinalg/RankTrace.lean", {"-/"}),
    ("examples/hermitian_moment/lean/RHLinalg/VonNeumann.lean", {"+"}),
    ("examples/range_completeness_decide/lean/RangeCompletenessDecide.lean", {"about"}),
    ("islands/weil/challenge.lean", {"gives", "has", "of"}),
    ("missions/judge_tools/ComposeInspect.lean", {"the"}),
])
def test_1a_nonvacuity_comment_false_positives_removed(rel, gone):
    from telperion.nonvacuity import _iter_theorem_statements
    names = {n for n, _ in _iter_theorem_statements((ROOT / rel).read_text(encoding="utf-8"))}
    assert not names & gone


def test_vacuity_battery_headers_keep_the_statement_text():
    from telperion.vacuity_battery import _headers
    text = "@[simp] private theorem t (n : Fin 0) : n = n := rfl\nlemma l : ∀ x ∈ (∅ : Set Nat), x = x := by simp\n"
    assert _headers(text) == {"t": " (n : Fin 0) : n = n ", "l": " : ∀ x ∈ (∅ : Set Nat), x = x "}


def test_decl_is_frozen():
    d = Decl("theorem", "t", 1, (), False, 0, 9)
    with pytest.raises(Exception):
        d.name = "u"
    assert scan.KINDS[0] == "theorem"
