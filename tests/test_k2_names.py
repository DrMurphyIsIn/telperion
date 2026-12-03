"""K-2 K2-0 (K2_SHEET v0.3 §4, n-2): ONE name rule, trust/names.py, for the names `prove --kernel` accepts.

check_name(name) -> its components, or ValueError. ASCII only: components separated by `.`, none empty, each exactly
`[A-Za-z_][A-Za-z0-9_]*`, not a Lean keyword (LEAN_KEYWORDS, data), not a script placeholder (`__X__`). Lean itself
allows more (`!`/`?` at the end, Greek, subscripts, guillemets); all are refused here (confusables, normalization,
notation tokens). In K-2 only kernel/validate uses it. The three existing checks adopt it LATER as a [BC]; today they
disagree, and that disagreement is pinned below as the baseline the later adoption is counted against."""
from __future__ import annotations

import pytest

from telperion.trust.names import LEAN_KEYWORDS, check_name


@pytest.mark.parametrize("name,parts", [
    ("goal", ("goal",)), ("Goal", ("Goal",)), ("TelperionK.goal", ("TelperionK", "goal")), ("a_1", ("a_1",)),
    ("_x", ("_x",)), ("u", ("u",)), ("x2y", ("x2y",)), ("A.B.C", ("A", "B", "C")),
])
def test_accepted(name, parts):
    assert check_name(name) == parts


@pytest.mark.parametrize("name", [
    "", ".", "a.", ".a", "a..b", "1a", "a.1b", "a b", "a-b", "a!", "x?", "x'", "α", "u₁", "«x»", "a«b»", "ℝ", "a\nb",
    "theorem", "Foo.end", "Type", "Prop", "by", "fun", "__TAG__", "A.__NONCE__", "#eval", "a@b",
])
def test_refused(name):
    with pytest.raises(ValueError):
        check_name(name)


def test_keywords_are_data_and_cover_the_sheet_list():
    want = set("""theorem lemma def abbrev instance example axiom opaque structure inductive class namespace section end
    open variable universe import export mutual where with fun let have show from by do then else if match at in
    deriving private protected noncomputable partial unsafe local scoped attribute macro syntax notation infix
    prefix postfix elab initialize set_option Type Sort Prop""".split())
    assert isinstance(LEAN_KEYWORDS, tuple) and want <= set(LEAN_KEYWORDS)


def test_non_string_is_refused():
    with pytest.raises(ValueError):
        check_name(None)  # type: ignore[arg-type]


# ---------------------------------------------------------------- today's disagreement, pinned as the baseline
# (input, fingerprint lean_name_literal, audit lean_name_data, probe name_components); A accepts, R refuses. Measured
# at 6d749d9 before trust/names.py existed. check_name refuses every one of these inputs.
_BASELINE = [
    ("Foo bar", "AAR"), ("Foo..bar", "RRR"), ("", "RRR"), ("Foo.01", "ARR"), ("Foo.0", "AAR"), ("x'", "AAA"),
    ("\u03b1", "AAA"), ("a!", "AAA"), ("theorem", "AAA"), ("__X__", "AAA"), ("1a", "AAR"),
]


def _verdict(fn, name) -> str:
    try:
        fn(name)
        return "A"
    except ValueError:
        return "R"


@pytest.mark.parametrize("name,want", _BASELINE)
def test_baseline_the_three_checks_disagree_today(name, want):
    from telperion.checks.audit import lean_name_data
    from telperion.checks.lean_text import lean_name_literal
    from telperion.checks.negation_probe import name_components
    assert "".join(_verdict(f, name) for f in (lean_name_literal, lean_name_data, name_components)) == want
    assert _verdict(check_name, name) == "R"


def test_baseline_messages():
    from telperion.checks.audit import AuditSpec, lean_name_data
    from telperion.checks.lean_text import lean_name_literal
    from telperion.checks.negation_probe import name_components
    with pytest.raises(ValueError, match="malformed Lean name 'Foo..bar'"):
        lean_name_literal("Foo..bar")
    with pytest.raises(ValueError, match="component '01' has a leading zero"):
        lean_name_data("Foo.01")
    with pytest.raises(ValueError, match="empty Lean name in AuditSpec"):
        AuditSpec(imports=("M",), targets=("",))
    with pytest.raises(ValueError, match=r"not a plain Lean name: 'Foo bar' \(component 'Foo bar'\); refusing it"):
        name_components("Foo bar")
