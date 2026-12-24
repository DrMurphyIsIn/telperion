"""Backlog row 89 (F-2 low; bb R-567 (B) w-4, R-602): docs/TRUST.md's coverage section says its scope, each number
with its commit, and the emitter modules it leaves out are found by a rule, not kept by hand.

The coverage table lists the modules of the census record's map, at the record's commit: those that define an emitter
class (emitter_sensitivity.discover_emitters). The rule here finds the others: every top-level src/telperion/emit_*.py
whose module holds no class that discover_emitters() reaches. trust/coverage.py records the rule's output as plain
names (CLASSLESS); trust/ imports nothing to compute it. This row, outside trust/, holds:
- the record equal to the rule at HEAD;
- the COMMITTED docs/TRUST.md holding the sentence built from the rule's output, so that a classless module added
  after the record fails here until the document is regenerated, and the two counts cannot disagree silently.

Its limits: the rule reads top-level emit_*.py files only; an emitter module named otherwise, with no class, is not
seen."""
from __future__ import annotations

from pathlib import Path

import r1c_example_files as X
from telperion.trust import coverage as cv

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
TRUST_MD = ROOT / "docs" / "TRUST.md"


def classless_rule(src_dir: Path, reached: set) -> list:
    """`telperion.<stem>` for every top-level emit_*.py of `src_dir` whose module is not in `reached`."""
    return sorted(f"telperion.{p.stem}" for p in src_dir.glob("emit_*.py") if f"telperion.{p.stem}" not in reached)


def _rule_at_head() -> list:
    from telperion.emitter_sensitivity import discover_emitters
    return classless_rule(SRC, {c.__module__ for c in discover_emitters()})


def _sentence(classless) -> str:
    from telperion.trust import trust_doc
    rec = cv.load_record()
    return trust_doc.scope_sentence(len(rec["map"]["modules"]), rec["commit"], classless)


def test_the_rule_at_head_equals_the_recorded_list():
    got, want = _rule_at_head(), sorted(cv.CLASSLESS)
    assert got == want, ("only by the rule: " + ", ".join(sorted(set(got) - set(want))) + "; only recorded: "
                         + ", ".join(sorted(set(want) - set(got))))


def test_the_committed_doc_holds_the_rules_sentence():
    line = "- " + _sentence(_rule_at_head()).replace("|", "\\|")
    assert line in TRUST_MD.read_text(encoding="utf-8").splitlines(), \
        "docs/TRUST.md does not hold the scope sentence of the rule's output at HEAD (regenerate it)"


def test_the_scope_sentence_holds_no_claim_word():
    s = _sentence(cv.CLASSLESS)
    assert X.offenders(s, s, False) == [], "a claim word of Row S's lists is in the scope sentence"


def test_control_a_14th_classless_module_is_seen(tmp_path):
    src = tmp_path / "telperion"
    src.mkdir()
    for stem in ("emit_a", "emit_b", "emit_with_class", "emitter_helper", "other"):
        (src / f"{stem}.py").write_text("", encoding="utf-8")
    assert classless_rule(src, {"telperion.emit_with_class"}) == ["telperion.emit_a", "telperion.emit_b"]
    (src / "emit_planted.py").write_text("def planted() -> str:\n    return 'theorem t : True := trivial'\n",
                                         encoding="utf-8")
    assert classless_rule(src, {"telperion.emit_with_class"}) == ["telperion.emit_a", "telperion.emit_b",
                                                                  "telperion.emit_planted"]
