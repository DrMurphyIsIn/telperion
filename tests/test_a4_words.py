"""a-4 c2, the words (R2_1A_A4_NOTE v0.2, 4a2bb56b: w-1, w-2, IV-36; rows WD-1 and WD-2): W1a's files say what is true
of them. The draft prelude's Lean has never been compiled: no sentence may say it is built, kernel-checked or proved,
and the promise of a lower bound for Euler's constant goes (no such statement is in the prelude). mem_sqrt's
hypothesis 0 <= a.lo is documented as a guard by policy, not needed for truth (w-1).

Docstrings and comments only: no definition or statement text changes (the note's control, PIN-1 equal at c1 and c2,
is measured in c2's console; PIN-1 itself is c4's row). RED first: each row fails at c1 (5902f412)."""
from __future__ import annotations

import re
from pathlib import Path

import pytest

from telperion import interval_ops_v2, scaled_interval_v2_prelude
from telperion.scaled_interval_v2_prelude import scaled_interval_v2_prelude_lean

PRELUDE_SRC = Path(scaled_interval_v2_prelude.__file__).read_text(encoding="utf-8")
OPS_SRC = Path(interval_ops_v2.__file__).read_text(encoding="utf-8")


def _flat(text: str) -> str:
    """The text with every run of whitespace made one space, so a phrase is found across a line break."""
    return " ".join(text.split())


# ---------------------------------------------------------------- WD-1: no stale claim (w-2, the gamma promise, IV-36)
STALE = [
    ("prelude", "built and kernel-checked"),
    ("prelude", "user-opened W1a Lean block"),
    ("prelude", "lower bound for Euler"),
    ("prelude", "is proved once"),          # the Lean header's twin of IV-36's sentence
    ("ops", "is proved once"),              # IV-36
]


@pytest.mark.parametrize("where,phrase", STALE, ids=[f"{w}:{p}" for w, p in STALE])
def test_WD1_no_stale_sentence(where, phrase):
    src = {"prelude": PRELUDE_SRC, "ops": OPS_SRC}[where]
    assert phrase not in _flat(src), (where, phrase)


def test_WD1_the_prelude_says_it_is_a_draft_not_compiled():
    assert "DRAFT, NOT COMPILED: b-1, a Lean block that is its own word of the user's, compiles it" in _flat(
        scaled_interval_v2_prelude.__doc__ or "")


def test_WD1_the_mirrors_say_the_lemma_is_stated_not_proved():
    assert "lemma is stated once in the draft prelude (not yet compiled)" in _flat(interval_ops_v2.__doc__ or "")


# ---------------------------------------------------------------- WD-2: mem_sqrt's docstring (w-1)
def _doc_before(lean: str, decl: str) -> str | None:
    """The doc comment `/-- ... -/` directly before `decl` (only whitespace between), or None."""
    i = lean.find(decl)
    assert i > 0, decl
    m = re.search(r"/--((?:(?!-/).)*)-/\s*\Z", lean[:i], re.S)
    return m.group(1) if m else None


def test_WD2_mem_sqrt_docstring_says_the_guard_is_policy():
    doc = _doc_before(scaled_interval_v2_prelude_lean(), "theorem RI.mem_sqrt ")
    assert doc is not None and "a guard by policy, not needed for truth" in _flat(doc), doc


def test_WD2_control_the_reader_finds_an_existing_docstring():
    """The reader of WD-2 is not vacuous: it finds RI.inv's doc comment, which c1 already has."""
    doc = _doc_before(scaled_interval_v2_prelude_lean(), "def RI.inv ")
    assert doc is not None and "for a box with" in doc, doc


# ---------------------------------------------------------------- WD-3, WD-4: bb's two lines (review of d6c62f23)
TESTS_SRC = (Path(__file__).resolve().parent / "test_interval_ops_v2.py").read_text(encoding="utf-8")


def test_WD3_the_mirrors_tests_say_the_prelude_is_a_draft():
    """W1a's test docstring no longer promises proved mem lemmas; it says the draft states them."""
    stale = "-".join(("once", "proved"))
    flat = _flat(TESTS_SRC)
    assert stale not in flat
    assert "The draft Lean prelude states the same integer operations with mem lemmas (not yet compiled)" in flat


def test_WD4_the_prelude_names_no_path_outside_the_repository():
    """The prelude's docstring points to no plan-tree file a reader of this repository cannot follow."""
    flat = _flat(scaled_interval_v2_prelude.__doc__ or "")
    assert "telperion_plan" not in PRELUDE_SRC
    assert "Statements: reviewed as text before b-1; that review is not part of this repository." in flat
