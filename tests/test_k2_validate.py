"""K-2 K2-3 (K2_SHEET v0.3 §5): kernel/validate.py. validate_module(text, kind) is a DENY LIST over tokens of the
blanked code (comments and strings blanked by trust.scan), run at RUN time on every module `prove --kernel` builds:
the emitter's Cert text and our own Stmt and Tie texts. validate_input is the input part (INPUT_REFUSED). No Lean."""
from __future__ import annotations

import inspect
import json
from pathlib import Path

import pytest
import sympy as sp

from telperion.kernel import validate as V
from telperion.kernel.validate import (COMMAND_KEYWORDS, K1A_TOKENS, InputRefused, ModuleRefused, require_cert_theorem,
                                       validate_input, validate_module)

ROOT = Path(__file__).resolve().parents[1]
R = "0123456789abcdef"
NS = "TelperionK.goal"

CERT = """/- telperion 0.1.6 | family goal | input-hash d202b31cb207ecfd
   DO NOT EDIT BY HAND -/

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

STMT = f"""import Mathlib
namespace TpK_{R}
def stmt : Prop := ∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)
end TpK_{R}
"""

TIE = f"""import Mathlib
import TpK_{R}_Stmt
import TpK_{R}_Cert
namespace TpK_{R}
theorem main : TpK_{R}.stmt := by
  first
  | (intro u hu; exact TelperionK.goal.goal u hu)
  | (unfold TpK_{R}.stmt; intro u hu; nlinarith [TelperionK.goal.goal u hu])
end TpK_{R}
"""


def ok(text, kind, **kw):
    return validate_module(text, kind, rand=R, **({"namespace": NS} if kind == "cert" else {}) | kw)


def refused(text, kind, match=None):
    with pytest.raises(ModuleRefused, match=match):
        ok(text, kind)


def in_proof(line: str, text: str = CERT) -> str:
    """`line` planted INDENTED inside the theorem's proof (T-2: Lean commands are not indentation-sensitive)."""
    return text.replace("  rw [hkey]\n", f"  {line}\n  rw [hkey]\n")


# ---------------------------------------------------------------- the three templates pass
def test_the_three_kinds_pass():
    assert ok(CERT, "cert") == ("TelperionK.goal.goal",)
    assert ok(STMT, "stmt") == ()
    assert ok(TIE, "tie") == (f"TpK_{R}.main",)


def test_kind_rand_and_namespace_are_checked():
    with pytest.raises(ValueError):
        validate_module(CERT, "other", rand=R, namespace=NS)
    for bad in ("0123", "0123456789ABCDEF", "0123456789abcdeg", ""):
        with pytest.raises(ValueError):
            validate_module(STMT, "stmt", rand=bad)
    with pytest.raises(ValueError):
        validate_module(CERT, "cert", rand=R)                                 # cert needs its namespace
    with pytest.raises(ValueError):
        validate_module(STMT, "stmt", rand=R, namespace="TpK_x")             # ours is derived from rand
    with pytest.raises(ValueError):
        validate_module(CERT, "cert", rand=R, namespace="Foo.goal")           # always TelperionK.<name>


# ---------------------------------------------------------------- the data lists
def test_command_keywords_cover_the_sheet():
    want = set("""def abbrev instance structure inductive class open section variable universe mutual deriving export
    private protected noncomputable local scoped lemma example builtin_initialize add_decl_doc run_meta unseal
    irreducible_def""".split())
    assert isinstance(COMMAND_KEYWORDS, tuple) and want <= set(COMMAND_KEYWORDS)


def test_k1a_tokens_cover_the_sheet():
    want = set("""native_decide run_tac by_elab unsafe partial opaque implemented_by extern csimp macro macro_rules elab
    elab_rules syntax declare_syntax_cat notation infix prefix postfix initialize run_cmd run_elab debug.skipKernelTC
    axiom sorry admit attribute""".split())
    assert isinstance(K1A_TOKENS, tuple) and want <= set(K1A_TOKENS)


# ---------------------------------------------------------------- planted refusals, each also indented (T-2)
@pytest.mark.parametrize("kw", ["def", "abbrev", "instance", "structure", "inductive", "class", "open", "section",
                                "variable", "universe", "mutual", "deriving", "export", "private", "protected",
                                "noncomputable", "local", "scoped", "lemma", "example", "builtin_initialize",
                                "add_decl_doc", "run_meta", "unseal", "irreducible_def", "register_simp_attr",
                                "declare_aesop_rule_sets"])
@pytest.mark.parametrize("where", ["indented", "line start"])
def test_command_keyword_refused(kw, where):
    line = f"{kw} x : Nat := 0"
    text = in_proof(line) if where == "indented" else CERT.replace("\nend TelperionK.goal", f"\n{line}\n\nend "
                                                                                             "TelperionK.goal")
    refused(text, "cert")


@pytest.mark.parametrize("tok", ["native_decide", "run_tac", "by_elab", "unsafe", "partial", "opaque",
                                 "implemented_by", "extern", "csimp", "macro", "macro_rules", "elab", "elab_rules",
                                 "syntax", "declare_syntax_cat", "notation", "infix", "prefix", "postfix",
                                 "initialize", "run_cmd", "run_elab", "debug.skipKernelTC", "axiom", "sorry", "admit",
                                 "attribute"])
def test_k1a_token_refused_indented(tok):
    refused(in_proof(f"have : True := by {tok}"), "cert")


@pytest.mark.parametrize("line", ["decide := true", "simp (config := {decide := true})", "decide:=true"])
def test_decide_true_refused(line):
    refused(in_proof(f"have : True := by {line}"), "cert")


@pytest.mark.parametrize("line", ["@[simp] theorem y : True := trivial", "#eval 0", "#guard true", "#exit",
                                  "#print axioms goal", "#check Nat", "exact (#eval 1)"])
def test_attribute_and_hash_commands_refused_indented(line):
    refused(in_proof(line), "cert")


def test_hash_array_literal_is_not_a_command():
    assert ok(in_proof("have : (#[1] : Array Nat).size = 1 := rfl"), "cert")


@pytest.mark.parametrize("tok", ["Foo.sorry", "sorry.x", "TelperionK.native_decide"])
def test_a_denied_component_of_a_dotted_token_is_refused(tok):
    refused(in_proof(f"have := {tok}"), "cert")


@pytest.mark.parametrize("tok", ["infer_instance", "inferInstance", "sorryish", "defn", "Nat.le_refl", "openness"])
def test_a_longer_token_is_not_a_keyword(tok):
    assert ok(in_proof(f"have := {tok}"), "cert")


# ---------------------------------------------------------------- set_option whitelist
@pytest.mark.parametrize("opt,good", [
    ("maxHeartbeats 400000", True), ("maxHeartbeats 1", True), ("maxHeartbeats 0", False), ("maxRecDepth 8192", True),
    ("maxHeartbeats 400001", False), ("maxHeartbeats 999999999", False), ("maxRecDepth 8193", False),
    ("debug.skipKernelTC true", False), ("pp.all true", False), ("maxHeartbeats x", False),
    ("maxHeartbeats", False),
])
def test_set_option_whitelist(opt, good):
    text = in_proof(f"set_option {opt} in")
    if good:
        assert ok(text, "cert")
    else:
        refused(text, "cert")


# ---------------------------------------------------------------- imports
@pytest.mark.parametrize("kind,text", [
    ("cert", CERT.replace("import Mathlib\n", "import Mathlib\nimport Foo\n")),
    ("cert", CERT.replace("import Mathlib\n", "import Mathlib.Tactic\n")),
    ("cert", CERT.replace("import Mathlib\n", "")),
    ("cert", CERT.replace("import Mathlib\n", "import Mathlib\nimport Mathlib\n")),
    ("stmt", STMT.replace("import Mathlib\n", "import Mathlib\nimport Foo\n")),
    ("tie", TIE.replace(f"import TpK_{R}_Cert\n", f"import TpK_{R}_Cert\nimport Foo\n")),       # a fourth import
    ("tie", TIE.replace(f"import TpK_{R}_Cert\n", "")),
    ("tie", TIE.replace(f"TpK_{R}_Cert\n", "TpK_ffffffffffffffff_Cert\n", 1)),
    ("cert", CERT.replace("  rw [hkey]\n", "  rw [hkey]\nimport Foo\n")),                       # not at the top
])
def test_import_rules(kind, text):
    refused(text, kind)


# ---------------------------------------------------------------- counts: namespace, end, theorems, defs
@pytest.mark.parametrize("kind,text", [
    ("cert", CERT.replace("namespace TelperionK.goal\n", "namespace TelperionK.goal\nnamespace Inner\n")),
    ("cert", CERT.replace("end TelperionK.goal\n", "end Other\n")),
    ("cert", CERT.replace("namespace TelperionK.goal\n", "namespace TelperionK.other\n")
                 .replace("end TelperionK.goal\n", "end TelperionK.other\n")),
    ("cert", CERT.replace("end TelperionK.goal\n", "end TelperionK.goal\ntheorem after : True := trivial\n")),
    ("cert", CERT.replace("theorem goal", "theorem _root_.goal")),
    ("cert", CERT.replace("theorem goal (u", "theorem (u")),
    ("tie", TIE.replace(f"end TpK_{R}\n", f"theorem extra : True := trivial\nend TpK_{R}\n")),    # a 2nd theorem
    ("tie", TIE.replace("theorem main", "theorem notmain")),
    ("stmt", STMT.replace("def stmt", "def other")),
    ("stmt", STMT.replace(f"end TpK_{R}\n", f"def more : Prop := True\nend TpK_{R}\n")),
    ("stmt", STMT.replace(f"end TpK_{R}\n", f"theorem t : True := trivial\nend TpK_{R}\n")),
    ("stmt", STMT.replace("def stmt : Prop :=", "noncomputable def stmt : Prop :=")),
])
def test_count_rules(kind, text):
    refused(text, kind)


def test_two_cert_theorems_are_allowed():
    two = CERT.replace("\nend TelperionK.goal", "\ntheorem goal2 : (0:ℝ) ≤ 1 := by norm_num\n\nend TelperionK.goal")
    assert ok(two, "cert") == ("TelperionK.goal.goal", "TelperionK.goal.goal2")


def test_an_unmatched_declaration_keyword_is_refused():
    refused(in_proof("exact (fun theorem => theorem) 0"), "cert")


# ---------------------------------------------------------------- U-3: the Cert may not name TpK_
@pytest.mark.parametrize("tok", ["TpK_0123456789abcdef.stmt", "TpK_x", "Foo.TpK_y"])
def test_cert_naming_tpk_is_refused(tok):
    refused(in_proof(f"have := {tok}"), "cert", match="TpK_")


def test_require_cert_theorem():
    assert require_cert_theorem(CERT, "TelperionK.goal.goal", namespace=NS) is None
    for bad in ("TelperionK.goal.other", "goal", "TelperionK.goal", "TelperionK.goal.goal.x"):
        with pytest.raises(ModuleRefused):
            require_cert_theorem(CERT, bad, namespace=NS)


# ---------------------------------------------------------------- blanking: comments and strings are not code
@pytest.mark.parametrize("plant", [
    lambda t: t.replace("import Mathlib\n", "-- native_decide sorry #eval @[simp] def axiom TpK_x\nimport Mathlib\n"),
    lambda t: t.replace("  rw [hkey]\n", "  /- set_option pp.all true in open Foo #exit -/\n  rw [hkey]\n"),
    lambda t: in_proof('have : ("sorry #eval @[x] def TpK_" : String).length = 29 := by decide', t),
    lambda t: t.replace("DO NOT EDIT", "import Foo namespace Bar theorem baz"),
])
def test_tokens_in_comments_and_strings_pass(plant):
    assert ok(plant(CERT), "cert") == ("TelperionK.goal.goal",)


# ---------------------------------------------------------------- the §9 corpus: every emitted Cert text passes
CORPUS = ROOT / "tests" / "fixtures" / "k0b_c9_ma_corpus.json"


@pytest.fixture(scope="module")
def corpus_certs():
    from telperion import prove
    rows = [r for r in json.loads(CORPUS.read_text(encoding="utf-8"))["rows"] if r["verdict"] == "PROVED"]
    out = []
    for r in rows:
        res = prove.prove_goal(sp.sympify(r["goal"]), tuple(sp.sympify(s) for s in r["symbols"]), name="goal",
                               namespace=(NS,))
        out.append((res.emitter, res.lean))
    return out


def test_corpus_cert_texts_pass(corpus_certs):
    assert len(corpus_certs) == 17
    assert sorted({e for e, _ in corpus_certs}) == ["DirectPolyaEmitter", "RationalSOSEmitter", "SOSEmitter"]
    for emitter, text in corpus_certs:
        assert ok(text, "cert") == ("TelperionK.goal.goal",), emitter
        require_cert_theorem(text, "TelperionK.goal.goal", namespace=NS)


# ---------------------------------------------------------------- T-4: no bypass
def test_no_bypass_parameter():
    assert list(inspect.signature(validate_module).parameters) == ["text", "kind", "rand", "namespace"]
    assert list(inspect.signature(require_cert_theorem).parameters) == ["cert_text", "full_name", "namespace"]
    assert list(inspect.signature(validate_input).parameters) == ["name", "symbols", "namespace"]
    import ast
    idents = set()                                  # Python identifiers only: the deny lists' strings are data
    for node in ast.walk(ast.parse(inspect.getsource(V))):
        if isinstance(node, ast.Name):
            idents.add(node.id)
        elif isinstance(node, ast.Attribute):
            idents.add(node.attr)
        elif isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            idents.add(node.name)
        elif isinstance(node, ast.arg):
            idents.add(node.arg)
        elif isinstance(node, ast.alias):
            idents.add(node.asname or node.name)
    for word in ("environ", "getenv", "skip", "bypass", "disable", "enable", "off"):
        assert not any(word in i.lower() for i in idents), word


# ---------------------------------------------------------------- the input part (INPUT_REFUSED)
def test_validate_input_accepts():
    assert validate_input("goal", ("u", "v"), None) is None
    assert validate_input("Goal_2", (), None) is None


@pytest.mark.parametrize("name,symbols,namespace", [
    ("goal #exit", ("u",), None), ("goal x", ("u",), None), ("theorem", ("u",), None), ("a.b", ("u",), None),
    ("", ("u",), None), ("goal", ("u u",), None), ("goal", ("def",), None), ("goal", ("u", "u"), None),
    ("goal", ("u",), "Foo"), ("goal", ("u",), ""),
])
def test_validate_input_refuses(name, symbols, namespace):
    with pytest.raises(InputRefused):
        validate_input(name, symbols, namespace)


def test_refusal_classes():
    assert issubclass(ModuleRefused, ValueError) and issubclass(InputRefused, ValueError)
    assert not issubclass(ModuleRefused, InputRefused) and not issubclass(InputRefused, ModuleRefused)
