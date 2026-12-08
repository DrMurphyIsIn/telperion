"""K-5: the namespace-aware key for Door B's text columns (door_b_names; K5_NOTE v0.4 3.2 a-1; bb ea9b655d s-1 to
s-7). No Lean. Each test names the rule it holds. A wrong key would be a wrong PASS on a gating column, so every case
that is not modelled must give NO key, which leaves the text columns open."""
from __future__ import annotations

import importlib

import pytest

from telperion import vacuity_battery as vb


def N():
    """door_b_names, imported per test (so each test, not the collection, fails while it is absent)."""
    return importlib.import_module("telperion.door_b_names")


def keys(text):
    got = N().qualified_names(text)
    return None if got is None else [q for q, _d in got]


def v1(text, qualified):
    """V1[text] of the declaration keyed `qualified`, or None (no key: the caller's column is then open)."""
    k = N().keyed_text(text, qualified)
    if k is None:
        return None
    t2, s = k
    return vb.v1_text(t2).get(s)


REFL = "(x : Nat) : x = x := rfl"          # V1 VACUOUS[text] (reflexive)
REAL = "(x : Nat) (h : 0 < x) : 0 < x := h"   # V1 PASS[text]


# ---------------------------------------------------------------- the lane's four (a-1)
def test_a_namespaced_theorem_gets_its_own_value():
    text = f"namespace A.B\ntheorem t {REAL}\nend A.B\ntheorem t {REFL}\n"
    assert keys(text) == ["A.B.t", "t"]
    assert (v1(text, "A.B.t"), v1(text, "t")) == ("PASS[text]", "VACUOUS[text]")


def test_two_same_short_names_each_get_their_own_value():
    text = f"namespace A\ntheorem t {REFL}\nend A\nnamespace C\ntheorem t {REAL}\nend C\n"
    assert (v1(text, "A.t"), v1(text, "C.t")) == ("VACUOUS[text]", "PASS[text]")
    assert v1(text, "t") is None                        # s-5: never the short name


def test_a_decoy_in_a_comment_or_a_string_is_not_keyed():
    text = (f"-- theorem t {REAL}\n/- theorem u {REAL} -/\ndef s := \"theorem v {REAL}\"\n"
            f"namespace A\ntheorem t {REFL}\nend A\n")
    assert keys(text) == ["s", "A.t"]
    assert v1(text, "t") is None and v1(text, "u") is None and v1(text, "A.t") == "VACUOUS[text]"


def test_a_name_the_walk_cannot_resolve_has_no_key():
    text = f"namespace A\ntheorem t {REAL}\nend A\n"
    assert v1(text, "B.t") is None and v1(text, "A.t.x") is None


# ---------------------------------------------------------------- s-2: scopes
def test_nested_namespaces():
    text = f"namespace A\nnamespace B\ntheorem t {REAL}\nend B\ntheorem u {REAL}\nend A\n"
    assert keys(text) == ["A.B.t", "A.u"]


def test_a_section_never_changes_the_prefix_even_named_like_a_namespace():
    text = f"namespace A\nsection B\ntheorem t {REAL}\nend B\nsection\ntheorem u {REAL}\nend\nend A\n"
    assert keys(text) == ["A.t", "A.u"]


@pytest.mark.parametrize("text", [
    f"namespace A\ntheorem t {REAL}\nend B\n",          # the wrong name
    f"namespace A\ntheorem t {REAL}\nend\n",            # a bare end closes only an unnamed section
    f"section S\ntheorem t {REAL}\nend\n",              # a named section needs its name
    f"theorem t {REAL}\nend A\n",                       # an end with nothing open
], ids=["wrong name", "bare end of a namespace", "bare end of a named section", "end with nothing open"])
def test_an_end_that_does_not_match_gives_no_key(text):
    assert keys(text) is None and v1(text, "A.t") is None and v1(text, "t") is None


def test_a_scope_left_open_gives_no_key():
    assert keys(f"namespace A\ntheorem t {REAL}\n") is None


# ---------------------------------------------------------------- s-3: dotted names and _root_
def test_a_dotted_declared_name_is_appended_to_the_prefix():
    assert keys(f"namespace C\ntheorem A.B.w {REAL}\nend C\n") == ["C.A.B.w"]
    assert keys(f"theorem A.B.w {REAL}\n") == ["A.B.w"]


def test_root_resets_the_prefix():
    assert keys(f"namespace C\ntheorem _root_.w {REAL}\nend C\n") == ["w"]


# ---------------------------------------------------------------- s-4: the give-up list and private
def test_a_private_declaration_has_no_key():
    text = f"namespace A\nprivate theorem t {REAL}\ntheorem u {REAL}\nend A\n"
    assert keys(text) == ["A.u"] and v1(text, "A.t") is None


@pytest.mark.parametrize("cmd", [
    "macro \"x\" : term => `(1)", "macro_rules | `(x) => `(1)", "syntax \"y\" : term",
    "elab \"z\" : term => pure default", "elab_rules : term | `(z) => pure default", "declare_syntax_cat foo",
    "run_cmd pure ()", "initialize pure ()", "export Nat (succ)", "mutual\nend", "notation \"w\" => 1",
    "infixl:65 \" +' \" => HAdd.hAdd", "open Nat in\ntheorem q : 1 = 1 := rfl",
], ids=["macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat", "run_cmd", "initialize",
        "export", "mutual", "notation", "infixl", "open in"])
def test_a_file_with_a_give_up_command_gives_no_key(cmd):
    text = f"{cmd}\nnamespace A\ntheorem t {REAL}\nend A\n"
    assert keys(text) is None and v1(text, "A.t") is None


def test_a_give_up_word_inside_a_comment_or_string_does_not_stop_the_walk():
    text = f"-- macro in a comment\ndef s := \"syntax\"\nnamespace A\ntheorem t {REAL}\nend A\n"
    assert keys(text) == ["s", "A.t"]


# ---------------------------------------------------------------- t-1 (bb 05b64c2a): text that is not a declaration
def test_text_after_hash_exit_gives_no_key():
    """Lean stops reading at `#exit`: a `theorem A.t` after it is not the module's, yet 4c881bd keyed it."""
    text = f"namespace A\ntheorem u {REAL}\nend A\n#exit\nnamespace A\ntheorem t {REAL}\nend A\n"
    assert keys(text) is None and v1(text, "A.t") is None


def test_a_syntax_quotation_gives_no_key():
    """A `theorem t` inside a backtick-paren quotation is syntax, not a declaration, and needs no `macro` keyword;
    4c881bd keyed it."""
    text = f"def q := `(\ntheorem t {REAL})\n"
    assert keys(text) is None and v1(text, "t") is None


# ---------------------------------------------------------------- s-5: unique only
def test_the_same_qualified_name_twice_has_no_key():
    text = f"namespace A\ntheorem t {REAL}\nend A\nnamespace A\ntheorem t {REFL}\nend A\n"
    assert keys(text) == ["A.t", "A.t"] and v1(text, "A.t") is None


def test_the_sentinel_already_in_the_file_gives_no_key():
    text = f"theorem t {REAL}\n-- TelperionDoorBTarget\n"
    assert v1(text, "t") is None


def test_the_rest_of_the_file_is_kept():
    """The renaming touches only the declaration's name: a stub defined elsewhere still reaches V8[text]."""
    text = "def P : Prop := True\nnamespace A\ntheorem t (h : P) : 1 = 1 := rfl\nend A\n"
    t2, s = N().keyed_text(text, "A.t")
    assert t2.count(s) == 1 and t2.replace(s, "t") == text
    assert vb.v8_text(t2)[s] == "VACUOUS[text]"
