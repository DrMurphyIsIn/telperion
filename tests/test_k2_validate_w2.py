"""K-2, bb w-2 on K2_SHEET v0.3 (FIT): m-3's exception for "the allowed library names the corpus texts use" is an
explicit DATA tuple of dotted names, each entry naming the corpus text that needs it, and empty if none is needed.
The §9 corpus (17 C9 goals, tests/test_k2_validate.py::test_corpus_cert_texts_pass) passes with it EMPTY, so it is
pinned empty. A listed name is matched only as a whole token, never by its components; nothing else changes."""
from __future__ import annotations

import pytest

from telperion.kernel import validate as V
from telperion.kernel.validate import ModuleRefused, validate_module
from telperion.trust.names import check_name

R = "0123456789abcdef"
NS = "TelperionK.goal"
CERT = """/- header -/

import Mathlib

namespace TelperionK.goal

theorem goal (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 + u := by
  have := X
  positivity

end TelperionK.goal
"""


def test_the_exception_tuple_is_pinned_empty():
    assert isinstance(V.CORPUS_LIBRARY_NAMES, tuple)
    assert V.CORPUS_LIBRARY_NAMES == ()


def test_each_entry_is_a_dotted_name_with_the_corpus_text_that_needs_it():
    for entry in V.CORPUS_LIBRARY_NAMES:                       # vacuous while empty; the shape is the contract
        name, needed_by = entry
        assert len(check_name(name)) > 1 and needed_by.strip()


def test_a_listed_name_is_exempt_only_as_a_whole_token(monkeypatch):
    monkeypatch.setattr(V, "CORPUS_LIBRARY_NAMES", (("Foo.sorry", "a planted corpus text"),))
    assert validate_module(CERT.replace("X", "Foo.sorry"), "cert", rand=R, namespace=NS) == ("TelperionK.goal.goal",)
    for tok in ("Bar.sorry", "sorry", "Foo.sorry.x"):
        with pytest.raises(ModuleRefused):
            validate_module(CERT.replace("X", tok), "cert", rand=R, namespace=NS)


def test_without_the_entry_the_same_token_is_refused():
    with pytest.raises(ModuleRefused):
        validate_module(CERT.replace("X", "Foo.sorry"), "cert", rand=R, namespace=NS)
