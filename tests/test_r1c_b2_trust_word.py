"""B-2: docs/TRUST.md's generated rows never hold the word "verified" (bb's ruling on the B-2 sheet: the src form).

trust_doc.render() builds every row of docs/TRUST.md from the claims and policy tables and from coverage's
record-fed reasons and vacuity cells, so a word can reach TRUST.md from a new record with no edit to a table.
test_r1c_o11_trust_doc reads only the capital word (by design: its D-2 control pins the lowercase word as no claim in
the hand-written docs), and test_l1_coverage's R-15 reads only the committed coverage section. render() refuses (a
ValueError naming the line) any line holding the word in any case, word-bounded as tests/r1c_example_files.GENERATOR
reads it, unless the word is negated as its NEGATED reads it. No Lean."""
from __future__ import annotations

import re
from pathlib import Path

import pytest

from telperion.trust import claims, coverage, policy, trust_doc

ROOT = Path(__file__).resolve().parents[1]
#: n-3: this test's own copy of the rule (GENERATOR's "verified" half and NEGATED), not the src name.
WORD = re.compile(r"(?<![A-Za-z0-9_])verified(?![A-Za-z0-9_])", re.IGNORECASE)
NOT_BEFORE = re.compile(r"\bnot\s+$", re.IGNORECASE)


def _sentence(monkeypatch, text):
    monkeypatch.setitem(claims.SENTENCE, claims.Status.INFRA, text)


def _reason_cell(monkeypatch, text):
    monkeypatch.setattr(coverage, "rungs", lambda *a, **k: {"emit_planted": (claims.Rung.L1, text)})


def _vacuity_cell(monkeypatch, text):
    monkeypatch.setattr(coverage, "l3_vacuity_cell", lambda verdict: text)


def _refused_axiom_reason(monkeypatch, text):
    monkeypatch.setitem(policy.REFUSED_AXIOMS, "planted.axiom", text)


# id: (plant, planted text)
REFUSED = {
    "sentence_lower": (_sentence, "the result was verified ({why})"),
    "sentence_title": (_sentence, "Verified ({why})"),
    "sentence_upper": (_sentence, "VERIFIED ({why})"),
    "hyphen": (_sentence, "kernel-verified ({why})"),
    "reason_cell": (_reason_cell, "verified by hand"),
    "vacuity_cell": (_vacuity_cell, "V3 verified"),
    "refused_axiom_reason": (_refused_axiom_reason, "verified elsewhere"),
}
ALLOWED = {
    "unverified": "an unverified reading ({why})",
    "negated": "not verified ({why})",
}


@pytest.mark.parametrize("case", list(REFUSED), ids=list(REFUSED))
def test_B2_1_render_refuses_the_word(monkeypatch, case):
    plant, text = REFUSED[case]
    plant(monkeypatch, text)
    with pytest.raises(ValueError) as e:
        trust_doc.render()
    assert text in str(e.value), str(e.value)


@pytest.mark.parametrize("case", list(ALLOWED), ids=list(ALLOWED))
def test_B2_2_render_keeps_the_unbounded_and_the_negated_forms(monkeypatch, case):
    _sentence(monkeypatch, ALLOWED[case])
    assert ALLOWED[case] in trust_doc.render()


def test_B2_3_todays_text_is_not_refused():
    text = trust_doc.render()
    assert text == (ROOT / "docs" / "TRUST.md").read_text(encoding="utf-8")
    bad = [ln for ln in text.splitlines()
           if any(not NOT_BEFORE.search(ln[:m.start()]) for m in WORD.finditer(ln))]
    assert bad == [], bad
