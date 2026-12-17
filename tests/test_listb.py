"""List (B) (LISTB_SHEET v0.2; bb, REVIEW_K2_10_RECORD_MERGE_SHEET and REVIEW_LISTB_SHEET_v0.1): native_decide's
mechanism made version-honest. On the toolchains we measured (v4.32.0, v4.34.1, v4.35.0) native_decide makes the module
declare a generated `<thm>._native.native_decide.ax_*` axiom; `Lean.ofReduceBool` is how older toolchains show it (not
our measurement). The OUTCOME (rejected, refused, forbidden) is unchanged, and Lean.ofReduceBool stays a refused name.

Two kinds of check:
- the nine passages, each located by its unchanged lead-in, carry both forms;
- a CLOSED list (bb N-3): in src/, docs/, README.md, CHANGELOG.md and examples/, every line that names ofReduceBool
  near native_decide (3 lines either side) also names the generated form, unless it is on the named allowlist."""
from __future__ import annotations

from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
NEW = "_native.native_decide.ax_"

# (file, an unchanged lead-in that locates the passage, how many characters after it to read)
PASSAGES = [
    ("src/telperion/trust/scan.py", '"native_decide": (', 200),
    ("src/telperion/missions/verify.py", "ofReduceBool / ofReduceNat -- the axioms compiler reflection rests on", 400),
    ("src/telperion/comparator.py", "AxiomGuard, forbidding e.g.", 200),
    ("src/telperion/comparator.py", "Anything beyond this -- ``sorryAx``,", 250),
    ("src/telperion/missions/judge.py", "axiom whitelist -- checked on the export, so `sorryAx`,", 250),
    ("README.md", "and rejects anything else, including", 250),
    ("docs/COMPARATOR.md", "rejects `sorryAx`, a smuggled `axiom`, and", 250),
    ("examples/closure_audit/lean/ClosureAuditExample/Tainted.lean", "(1003 = 17 * 59) and a", 250),
    ("examples/scaled_interval_eval/lean/AxiomGuardScaledIntervalEval.lean", "three axioms `[propext, Classical.choice,", 400),
]

# The closed list's allowlist: (file, a substring of the allowed line, the reason). Matched by text, not line number.
ALLOWED = [
    ("CHANGELOG.md", "`native_decide`'s `ofReduceBool`",
     "a dated changelog entry records what was said then (bb, REVIEW_LISTB_SHEET_v0.1 N-1.3)"),
    ("src/telperion/trust/policy.py", '"Lean.ofReduceBool": "native evaluation (`native_decide`)',
     "the refused name's own reason: Lean.ofReduceBool IS native evaluation; true as stated"),
    ("docs/TRUST.md", "| `Lean.ofReduceBool` | native evaluation (`native_decide`)",
     "generated from policy.py's REFUSED_AXIOMS reason, the allowed line above; test_r1c_o11's D-1 holds TRUST.md "
     "equal to the generator"),
]


def _flat(text: str) -> str:
    return " ".join(text.split())


@pytest.mark.parametrize("rel,lead,span", PASSAGES, ids=[f"{p[0].rsplit('/', 1)[-1]}:{i}" for i, p in enumerate(PASSAGES)])
def test_each_passage_names_both_forms(rel, lead, span):
    text = _flat((ROOT / rel).read_text(encoding="utf-8"))
    i = text.find(_flat(lead))
    assert i >= 0, f"{rel}: lead-in not found"
    window = text[i:i + span]
    assert NEW in window and "Lean.ofReduceBool" in window, (rel, window)


def _files():
    yield from (ROOT / "src").rglob("*.py")
    yield from (ROOT / "docs").rglob("*.md")
    yield ROOT / "README.md"
    yield ROOT / "CHANGELOG.md"
    for p in (ROOT / "examples").rglob("*"):
        if p.suffix in (".py", ".lean", ".md", ".json", ".txt") and ".lake" not in p.parts and p.is_file():
            yield p


def test_closed_list_no_other_dated_mention():
    hits = []
    for f in _files():
        rel = f.relative_to(ROOT).as_posix()
        lines = f.read_text(encoding="utf-8", errors="replace").splitlines()
        for i, ln in enumerate(lines):
            if "ofReduceBool" not in ln:
                continue
            window = " ".join(lines[max(0, i - 3):i + 4])
            if "native_decide" not in window or NEW in window:
                continue
            if any(rel == a and s in ln for a, s, _ in ALLOWED):
                continue
            hits.append(f"{rel}:{i + 1}: {ln.strip()[:100]}")
    assert hits == [], hits


def test_the_allowlist_is_not_stale():
    for rel, s, reason in ALLOWED:
        assert reason and s in (ROOT / rel).read_text(encoding="utf-8"), rel


def test_the_refused_names_are_unchanged():
    from telperion.kernel.validate import K1A_TOKENS
    from telperion.missions.verify import _TRUST_ESCAPE_TOKENS
    from telperion.trust.policy import REFUSED_AXIOMS
    assert "Lean.ofReduceBool" in REFUSED_AXIOMS
    assert {"ofReduceBool", "ofReduceNat"} <= set(_TRUST_ESCAPE_TOKENS)
    assert "ofReduceBool" in K1A_TOKENS


def test_the_scan_reason_names_both_forms():
    from telperion.trust import scan
    reason = scan._REFUSED_REASON["native_decide"]
    assert NEW in reason and "Lean.ofReduceBool" in reason and reason.startswith("trusts the compiled evaluator")
