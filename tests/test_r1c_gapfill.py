"""Round One, the gap_fill item (F-1, contained; backlog row 28; bb's class of the evaluation sweep, (a), and its
review of the note, REVIEW_R1C_GAPFILL_NOTE_v0.1_bb, Q-1 to Q-5 and p-1 to p-3).

gap_fill.match_log_enclosure gives the two sides of a statement taken from a Lean FILE to the library's string
parser, which evaluates Python. The fix these rows pin:
- the text goes through the doors' guarded parser, with LOGi and F as its declared symbols and integer powers only;
- every refusal of that parser, and every failure while the text is prepared, ends in None ("not this family"),
  with its reason kept where a caller can see it: fill_gap's ValueError for that gap carries "log_enclosure: not
  this family: <reason>", so the module's entry shows a refused statement differently from a statement of another
  family;
- the log terms' numbers (the pattern's digits, or digits / digits) refuse a zero denominator and an over-long
  digit string as "not this family", never as an escaping error;
- no call of the library's string parser or of a loose conversion on file text anywhere in the module.

Every plant's ONLY act is to create an empty marker file by a relative name; each row runs with the current folder
set to its own tmp_path. No row starts Lean: `_main` is called without --env, and fill_gap without env_dir.
"""
from __future__ import annotations

import ast
import contextlib
import io
from pathlib import Path

import pytest

from telperion import gap_fill
from telperion.gap_fill import Gap, fill_gap, match_log_enclosure
from telperion.confine import InputKind  # B-2a: the kind of each call's text (RED v0.4 section 3)

ROOT = Path(__file__).resolve().parents[1]
GAP_FILL = ROOT / "src" / "telperion" / "gap_fill.py"


@pytest.fixture(autouse=True)
def in_tmp(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    return tmp_path


def plant_call(marker: str) -> str:
    """The plant's only act: an empty marker file by a relative name. It goes through __import__, a builtin FUNCTION
    that the library parser's namespace holds; the suite's ledger guard (tests/conftest.py) replaces builtins.open
    with a Python function, which that namespace leaves out, so a plant through open would not run under pytest."""
    return '__import__("pathlib").Path("' + marker + '").touch()'


def outcome(statement: str):
    """(what match_log_enclosure returned, the exception that escaped it or None)."""
    try:
        return match_log_enclosure(statement), None
    except Exception as exc:  # noqa: BLE001 -- the rows read whether an error escaped
        return None, exc


def fill_reason(statement: str) -> str:
    """The text of fill_gap's refusal for this statement (its ValueError), or a description of what else happened."""
    try:
        fill_gap(Gap("g", statement), input_kind=InputKind.OWN)
    except ValueError as exc:
        return str(exc)
    except Exception as exc:  # noqa: BLE001
        return f"<escaped {type(exc).__name__}>"
    return "<filled>"


# --------------------------------------------------------------------------------------------------------------------
# G-1, G-2: the marker (the finding, measured)
# --------------------------------------------------------------------------------------------------------------------

def test_G_1_a_statement_from_a_lean_file_never_runs_as_python_through_main(tmp_path):
    lean = tmp_path / "cell.lean"
    lean.write_text("theorem g1 : " + plant_call("MARK_g1") + " ≤ 0 := by sorry\n", encoding="utf-8")
    out = io.StringIO()
    rc, escaped = None, None
    with contextlib.redirect_stdout(out):
        try:
            rc = gap_fill._main([str(lean)])
        except Exception as exc:  # noqa: BLE001
            escaped = exc
    assert not (tmp_path / "MARK_g1").exists(), "the statement ran as Python"
    assert escaped is None, repr(escaped)
    assert rc == 0
    assert "[skip] g1:" in out.getvalue() and "log_enclosure: not this family:" in out.getvalue(), out.getvalue()


def test_G_2_the_same_statement_through_the_exported_function(tmp_path):
    got, escaped = outcome(plant_call("MARK_g2") + " ≤ 0")
    assert not (tmp_path / "MARK_g2").exists(), "the statement ran as Python"
    assert (got, escaped) == (None, None), (got, escaped)


# --------------------------------------------------------------------------------------------------------------------
# G-3: a free name. MEASURED FIRST (the note's reading: an uncaught TypeError today)
# --------------------------------------------------------------------------------------------------------------------

def test_G_3_a_statement_with_another_name_is_not_parsed():
    stmt = "Real.log (7/4 : ℝ) * x ≤ 1"
    got, escaped = outcome(stmt)
    assert escaped is None, f"an error escaped: {escaped!r}"
    assert got is None
    reason = fill_reason(stmt)
    assert "log_enclosure: not this family:" in reason and "unknown name 'x'" in reason, reason


# --------------------------------------------------------------------------------------------------------------------
# P1: p-1, a row per way the guarded parser refuses, and per failure while the text is prepared or read. Each:
# no error escapes, None is returned, and fill_gap's refusal carries the reason.
# --------------------------------------------------------------------------------------------------------------------

LONG = "Real.log (7/4 : ℝ) - FSTAR" + " + 0" * 6000 + " ≤ 0"           # one side over 20,000 characters
WAYS = {
    # way: (statement, a piece of the reason)
    "illegal-character": ("Real.log (7/4 : ℝ) − FSTAR ≤ 0", "illegal character"),            # U+2212
    "unknown-name": ("Real.log (7/4 : ℝ) - y ≤ 0", "unknown name 'y'"),
    "floor-division": ("Real.log (7/4 : ℝ) - FSTAR // 2 ≤ 0", "floor division"),
    "too-long": (LONG, "longer than"),
    "rule-S-too-large": ("Real.log (7/4 : ℝ) - FSTAR + 10^400000 ≤ 0", "too large"),
    "syntax": ("Real.log (7/4 : ℝ) - FSTAR + ≤ 0", "the expression"),
    "unbalanced-parenthesis": ("Real.log (7/4 : ℝ) - (FSTAR ≤ 0", "the expression"),
    "not-finite": ("Real.log (7/4 : ℝ) - FSTAR + 1/0 ≤ 0", "not a finite real number"),
    "non-integer-power": ("Real.log (7/4 : ℝ) - FSTAR + 2^(1/2) ≤ 0", "not an integer"),
    "a-log-coefficient-not-a-number": ("Real.log 2 * Real.log 3 - FSTAR ≤ 0", "not a number"),
    # found at GREEN, by reading, and run RED first: rule S lets a constant of up to 1,000,000 bits through, but the
    # spec writes it with str(), which the interpreter refuses past 4,300 digits
    "constant-too-many-digits": ("Real.log (7/4 : ℝ) - FSTAR + 10^5000 ≤ 0", "digits"),
}


#: g-1 (bb, the gap_fill restage): the grammar now refuses a zero divisor before the parser sees it, so the parser's own
#: value rule (rule V) is reached by these ways only with the grammar check patched out: the parser alone, as G-6.
PARSER_ALONE = {"not-finite"}


@pytest.mark.parametrize("way", sorted(WAYS))
def test_P1_every_way_ends_in_none_with_its_reason(way, monkeypatch):
    if way in PARSER_ALONE:
        monkeypatch.setattr(gap_fill, "_check_grammar", lambda statement: None, raising=False)
    stmt, piece = WAYS[way]
    got, escaped = outcome(stmt)
    assert escaped is None, f"an error escaped: {type(escaped).__name__}"
    assert got is None
    reason = fill_reason(stmt)
    assert "log_enclosure: not this family:" in reason and piece in reason, reason[:300]


def test_P1_control_another_family_is_not_reported_as_refused():
    """A statement of another family (no inequality) is None with no reason: fill_gap's line stays as before."""
    stmt = "(1:ℝ) + 1 = 2"
    assert outcome(stmt) == (None, None)
    reason = fill_reason(stmt)
    assert "matched no registered family" in reason and "not this family:" not in reason, reason


# --------------------------------------------------------------------------------------------------------------------
# P2: p-2, the log terms' numbers. MEASURED FIRST.
# --------------------------------------------------------------------------------------------------------------------

@pytest.mark.parametrize("case", ["zero-denominator", "over-long-digits"])
def test_P2_a_log_terms_number_it_cannot_read_is_not_this_family(case):
    stmt = {"zero-denominator": "Real.log (1/0 : ℝ) - FSTAR ≤ 0",
            "over-long-digits": "Real.log (" + "7" * 5000 + " : ℝ) - FSTAR ≤ 0"}[case]
    got, escaped = outcome(stmt)
    assert escaped is None, f"an error escaped: {type(escaped).__name__}"
    assert got is None
    reason = fill_reason(stmt)
    assert "log_enclosure: not this family:" in reason, reason[:300]
    assert ("denominator" if case == "zero-denominator" else "digits") in reason, reason[:300]


# --------------------------------------------------------------------------------------------------------------------
# G-4: the controls (the six honest statements of tests/test_gap_fill.py; their specs as today)
# --------------------------------------------------------------------------------------------------------------------

HONEST = {
    "Real.log (7/4 : ℝ) ≤ 4 * FSTAR": ([(1, "7/4"), (-4, "621/64")], "0"),
    "Real.log (5/4 : ℝ) - FSTAR ≤ 1/20": ([(1, "5/4"), (-1, "621/64")], "1/20"),
    "Real.log (5/4 : ℝ) - FSTAR ≤ 1/40": ([(1, "5/4"), (-1, "621/64")], "1/40"),
    "Real.log (7/4 : ℝ) - 4 * FSTAR ≤ -1/2688": ([(1, "7/4"), (-4, "621/64")], "-1/2688"),
    "Real.log (11/9 : ℝ) - FSTAR ≤ -1/200": ([(1, "11/9"), (-1, "621/64")], "-1/200"),
    "Real.log (7/9 : ℝ) + FSTAR + 1/24 ≤ 0": ([(1, "7/9"), (1, "621/64")], "-1/24"),
}


@pytest.mark.parametrize("stmt", list(HONEST), ids=[f"honest-{i}" for i in range(1, len(HONEST) + 1)])
def test_G_4_the_honest_statements_parse_to_the_same_spec(stmt):
    spec, escaped = outcome(stmt)
    assert escaped is None and spec is not None, (spec, escaped)
    terms, q = HONEST[stmt]
    assert [(int(c), str(r)) for c, r in spec.terms] == terms
    assert (spec.q, spec.route, spec.fstar_base, spec.fstar_den) == (q, "", "621/64", 11)


# --------------------------------------------------------------------------------------------------------------------
# G-5: p-3, read from the source (both halves)
# --------------------------------------------------------------------------------------------------------------------

_LIBRARY_STRING_PARSERS = {"sympify", "parse_expr", "S", "nsimplify", "eval", "exec"}


def _tree():
    return ast.parse(GAP_FILL.read_text(encoding="utf-8"))


def _called(node) -> str:
    f = node.func
    return f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else ""


def test_G_5a_no_library_string_parser_or_loose_conversion_anywhere_in_the_module():
    """No call of sympify, parse_expr, S, nsimplify, eval or exec anywhere in gap_fill.py; and inside
    match_log_enclosure no single-argument Rational(...) (the loose, string-accepting form): its numbers are built
    from ints, Rational(p, q)."""
    tree = _tree()
    loose = [(n.lineno, _called(n)) for n in ast.walk(tree)
             if isinstance(n, ast.Call) and _called(n) in _LIBRARY_STRING_PARSERS]
    assert loose == [], loose
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "match_log_enclosure")
    single = [n.lineno for n in ast.walk(fn) if isinstance(n, ast.Call) and _called(n) == "Rational"
              and len(n.args) == 1 and not n.keywords]
    assert single == [], single


def test_G_5b_the_one_guarded_parser_is_what_the_statement_meets():
    """match_log_enclosure calls parsing.parse_expression (the doors' guarded parser) with powers left at
    "integer", and the module imports it from the package's parsing module."""
    tree = _tree()
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "match_log_enclosure")
    calls = [n for n in ast.walk(fn) if isinstance(n, ast.Call) and _called(n) == "parse_expression"]
    assert calls, "match_log_enclosure does not call parse_expression"
    for c in calls:
        powers = [k for k in c.keywords if k.arg == "powers"]
        assert not powers or (isinstance(powers[0].value, ast.Constant) and powers[0].value.value == "integer")
    imported = {(n.module, a.name) for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) for a in n.names}
    assert ("parsing", "parse_expression") in imported or ("telperion.parsing", "parse_expression") in imported, \
        sorted(imported)


# --------------------------------------------------------------------------------------------------------------------
# The restage (bb, RULING_R1C_GAPFILL_STATEMENT_CHANGED_bb): the matcher must not change the statement.
# N: r-2's named refusals, each with its own reason. RT: r-1's round trip (the spec rendered back must equal the
# parsed statement). TAG: r-3, the command's words. No plant runs in these rows (the marker rule does not apply).
# --------------------------------------------------------------------------------------------------------------------

def _refused_with(stmt: str, piece: str):
    got, escaped = outcome(stmt)
    assert escaped is None, f"an error escaped: {type(escaped).__name__}"
    assert got is None, f"the matcher returned a spec for another statement: {got}"
    reason = fill_reason(stmt)
    assert "log_enclosure: not this family:" in reason and piece in reason, reason[:300]


def test_N_1_a_non_integer_fstar_coefficient_is_refused():
    """Today: truncated by int() (the Lead's probe (i)): the gap is false by arithmetic, the spec's statement true."""
    _refused_with("Real.log 2 + (1/2) * FSTAR ≤ 7/10", "the coefficient of FSTAR is not an integer")


def test_N_2_a_non_integer_log_coefficient_is_refused_with_its_reason():
    """Today: None with no reason."""
    _refused_with("(1/2) * Real.log 2 - FSTAR ≤ 0", "the log term's coefficient is not an integer")


@pytest.mark.parametrize("stmt", ["Real.log 2 - FSTAR ≤ 0.1", "2.0 * Real.log 2 - FSTAR ≤ 0"],
                         ids=["decimal-constant", "decimal-coefficient"])
def test_N_3_a_decimal_anywhere_is_refused(stmt):
    """Today: read as its binary value (the Lead's probe (ii): a weaker statement than the gap's)."""
    _refused_with(stmt, "a decimal")


@pytest.mark.parametrize("stmt", ["LOG0 + Real.log 2 - FSTAR ≤ 1", "Real.log 2 - F ≤ 1"],
                         ids=["a-LOG-name", "a-bare-F"])
def test_N_4_a_placeholders_name_in_the_raw_text_is_refused(stmt):
    """Today: the file's own identifiers are read as the placeholders (the Lead's probe (iii))."""
    _refused_with(stmt, "a placeholder's name")


ROUND_TRIP = {
    # way: a statement the spec would say otherwise; each must end in None with a reason (whichever check catches it)
    "truncated-coefficient": "Real.log 2 + (1/2) * FSTAR ≤ 7/10",
    "dropped-term": "Real.log 2 + Real.log 3 ^ 2 - FSTAR ≤ 0",
    "product-of-placeholders": "Real.log 2 + Real.log 3 * Real.log 5 - FSTAR ≤ 0",
    "power-of-a-placeholder": "Real.log 2 + FSTAR ^ 2 - FSTAR ≤ 0",
}


@pytest.mark.parametrize("way", sorted(ROUND_TRIP))
def test_RT_1_the_spec_never_says_another_statement(way):
    _refused_with(ROUND_TRIP[way], "")


def test_RT_2_the_round_trip_is_the_matchers_last_check():
    """r-1 as one function: match_log_enclosure calls _round_trip_matches, and the spec it returns is the one that
    function checked (read from the source)."""
    tree = _tree()
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "match_log_enclosure")
    assert any(isinstance(n, ast.Call) and _called(n) == "_round_trip_matches" for n in ast.walk(fn))
    assert any(isinstance(n, ast.FunctionDef) and n.name == "_round_trip_matches" for n in tree.body)


def test_TAG_1_the_command_says_what_was_verified(tmp_path, monkeypatch):
    """r-3: the line names the gap, says the EMITTED lemma was verified, and that the gap's own text is matched by
    the Python reading only; "verified" does not stand alone beside the gap's name. fill_gap is replaced by a fake
    that reports a verified fill, so no Lean runs."""
    lean = tmp_path / "cell.lean"
    lean.write_text("theorem g7 : Real.log (7/4 : ℝ) ≤ 4 * FSTAR := by sorry\n", encoding="utf-8")
    monkeypatch.setattr(gap_fill, "fill_gap", lambda g, *, input_kind, env_dir=None: gap_fill.FillResult(
        name=g.name, proof="theorem g7 : True := trivial", matcher="log_enclosure", route="monotone",
        verified=True, axioms_clean=True, repaired=[]))
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rc = gap_fill._main([str(lean), "--env", str(tmp_path / "env")])
    line = next(ln for ln in out.getvalue().splitlines() if ln.startswith("[fill] g7"))
    assert rc == 0
    assert "the emitted lemma verified, axioms clean" in line, line
    assert "the gap's own text matched by the Python reading only" in line, line
    assert "[verified" not in line, line


# --------------------------------------------------------------------------------------------------------------------
# r-5 (the Lead's probe, WORD R1C-C67): the log's argument is read by a strict rule. In Lean, application binds
# tighter than division: `Real.log 3 / 4` is (Real.log 3) / 4. A parenthesised argument needs its own closing
# parenthesis; a bare argument is a run of digits, an integer, and nothing more. The round trip does not see a
# misreading made by the substitution itself; these rows do. No plant runs in them.
# --------------------------------------------------------------------------------------------------------------------

QUOTIENT = {
    "quotient": "Real.log 3 / 4 ≤ 0",                          # Lean: (log 3)/4 ≤ 0, false; not log(3/4) ≤ 0
    "coefficient-two": "2 * Real.log 3 / 4 - FSTAR ≤ 1",        # Lean: (2 log 3)/4, a coefficient of one half
    "newline-in-parentheses": "(Real.log 3\n/ 4) ≤ 0",          # Lean: (log 3)/4
}


@pytest.mark.parametrize("way", sorted(QUOTIENT))
def test_L_1_a_quotient_after_a_bare_log_divides_the_log(way):
    _refused_with(QUOTIENT[way], "the log term's coefficient is not an integer")


BARE = {
    "newline-bare": "Real.log 3\n/ 4 ≤ 0",
    "glued-name": "Real.log2 - FSTAR ≤ 1",                     # another identifier, not Real.log applied to 2
    "decimal-after-numeral": "Real.log 2.5 - FSTAR ≤ 1",
    "exponent-letter": "Real.log 2e3 - FSTAR ≤ 1",
    "postfix-inverse": "Real.log 2⁻¹ - FSTAR ≤ 1",              # Lean: log(2⁻¹); the text after it is refused
}


@pytest.mark.parametrize("way", sorted(BARE))
def test_L_2_a_bare_numeral_is_an_integer_and_nothing_more(way):
    _refused_with(BARE[way], "")


PARENTHESISED = {
    "plain": ("Real.log (3 / 4) ≤ 0", [(1, "3/4"), (0, "621/64")], "0"),
    "ascribed": ("Real.log (3 / 4 : ℝ) - FSTAR ≤ 1", [(1, "3/4"), (-1, "621/64")], "1"),
}


@pytest.mark.parametrize("way", sorted(PARENTHESISED))
def test_L_3_the_parenthesised_forms_are_unchanged(way):
    stmt, terms, q = PARENTHESISED[way]
    got, escaped = outcome(stmt)
    assert escaped is None and got is not None, (got, escaped)
    assert (got.terms, got.q) == (terms, q), got


def test_L_4_a_foreign_closing_parenthesis_is_not_swallowed():
    """`(Real.log 2) - FSTAR ≤ 1` is, as Lean reads it, log 2 - FSTAR ≤ 1: a spec. Today the pattern swallowed the
    closing parenthesis and the unbalanced text was refused."""
    got, escaped = outcome("(Real.log 2) - FSTAR ≤ 1")
    assert escaped is None and got is not None, (got, escaped, fill_reason("(Real.log 2) - FSTAR ≤ 1")[:300])
    assert (got.terms, got.q) == ([(1, "2"), (-1, "621/64")], "1"), got


# --------------------------------------------------------------------------------------------------------------------
# r-6 (the Lead's probes, WORD R1C-C69): a closed token grammar over the RAW statement, checked first. A Lean statement
# was read by a Python-shaped parser, and each difference between the two languages was a misreading waiting (a Lean
# comment; arithmetic in an exponent, which Lean elaborates in the natural numbers). No plant runs in these rows.
# --------------------------------------------------------------------------------------------------------------------

REFUSED_BY_THE_GRAMMAR = {
    # way: (statement, a piece of the reason). The first eight are the Lead's comment and exponent inputs.
    "comment-after-constant": ("Real.log 2 - FSTAR ≤ 5 -- 4", "a Lean comment"),
    "comment-hides-a-term": ("Real.log 2 - FSTAR ≤ 1 -- 3 * FSTAR", "a Lean comment"),
    "exp-product": ("Real.log 2 - FSTAR ≤ 2 ^ (3/2*2)", "the exponent of '^'"),
    "exp-half": ("Real.log 2 - FSTAR ≤ 4 ^ (1/2)", "the exponent of '^'"),
    "exp-difference": ("Real.log 2 - FSTAR ≤ 2 ^ (1 - 2)", "the exponent of '^'"),
    "exp-negative": ("Real.log 2 - FSTAR ≤ 2 ^ (-1)", "the exponent of '^'"),
    "exp-in-a-coefficient": ("2 ^ (3/2*2) * Real.log 2 - FSTAR ≤ 1", "the exponent of '^'"),
    "star-star": ("Real.log 2 - FSTAR ≤ 2 ** 3", "'**' is not"),
    "block-comment-open": ("Real.log 2 - FSTAR ≤ 1/-2", "a Lean comment"),
    "block-comment-close": ("Real.log 2 - FSTAR -/ 2 ≤ 1", "a Lean comment"),
    "exp-signed": ("Real.log 2 - FSTAR ≤ 2 ^ -1", "the exponent of '^'"),
    "tower": ("Real.log 2 - FSTAR ≤ 2 ^ 3 ^ 2", "a tower of powers"),
    "power-without-base": ("Real.log 2 - FSTAR ≤ ^ 2", "a power with no base"),
    "unary-minus-before-a-power": ("Real.log 2 - FSTAR ≤ -2 ^ 2", "a unary minus before a power"),
    "prefix-plus": ("Real.log 2 - FSTAR ≤ + 5", "a prefix plus"),
    "percent": ("Real.log 2 - FSTAR ≤ 5 % 3", "'%' is not"),
    "floor-division": ("Real.log 2 - FSTAR ≤ 5 // 2", "not in this family's grammar"),
    "leading-zero": ("Real.log 2 - FSTAR ≤ 05", "a numeral with a leading zero"),
    "two-relations": ("Real.log 2 - FSTAR ≤ 1 ≤ 2", "more than one relation"),
    "another-relation": ("0 < Real.log 2 - FSTAR ≤ 1", "a relation other than"),
    "side-by-side": ("Real.log 2 (3) - FSTAR ≤ 1", "side by side"),
    "unbalanced": ("Real.log 2 - (FSTAR ≤ 1)", "unbalanced parentheses"),
    "ascription-around-the-log": ("(Real.log 2 : ℝ) - FSTAR ≤ 1", "a type ascription"),
    "ascription-around-fstar": ("Real.log 2 - (FSTAR : ℝ) ≤ 1", "a type ascription"),
    "ascription-around-a-signed-numeral": ("Real.log 2 - FSTAR ≤ (-1 : ℝ)", "a type ascription"),
    "log-argument-outside-its-forms": ("Real.log (3/4 + 1) - FSTAR ≤ 1", "Real.log with an argument outside"),
    "tab": ("Real.log 2 -\tFSTAR ≤ 1", "illegal character"),
}


@pytest.mark.parametrize("way", sorted(REFUSED_BY_THE_GRAMMAR))
def test_GR_1_the_grammar_refuses_by_name(way):
    stmt, piece = REFUSED_BY_THE_GRAMMAR[way]
    _refused_with(stmt, piece)


def test_GR_2_a_comment_passed_through_from_a_file_is_refused():
    """extract_gaps keeps a line comment in the statement it takes from a file (the Lead's probe)."""
    gaps = gap_fill.extract_gaps("theorem foo : Real.log 2 - FSTAR ≤ 5 -- 4\n  := by sorry\n")
    assert len(gaps) == 1 and "--" in gaps[0].statement, gaps
    why: list = []
    assert gap_fill.match_log_enclosure(gaps[0].statement, why=why) is None
    assert why and "a Lean comment" in why[0], why


ACCEPTED_BY_THE_GRAMMAR = {
    # way: (statement, the spec's terms, its q): each token means the same to Lean and to the Python reading
    "minus-minus-with-a-blank": ("Real.log 2 - FSTAR ≤ 5 - -4", [(1, "2"), (-1, "621/64")], "9"),
    "minus-after-times": ("Real.log 2 - FSTAR ≤ 2 * -3", [(1, "2"), (-1, "621/64")], "-6"),
    "division-chain": ("Real.log 2 - FSTAR ≤ 1 / 2 / 3", [(1, "2"), (-1, "621/64")], "1/6"),
    "literal-power": ("Real.log 2 - FSTAR ≤ 2 ^ 3", [(1, "2"), (-1, "621/64")], "8"),
    "parenthesised-power-base": ("Real.log 2 - FSTAR ≤ (-2) ^ 2", [(1, "2"), (-1, "621/64")], "4"),
    "ascribed-quotient": ("Real.log 2 - FSTAR ≤ (1/24 : ℝ)", [(1, "2"), (-1, "621/64")], "1/24"),
    "ascribed-numeral": ("Real.log 2 - FSTAR ≤ (1 : ℝ) / 2", [(1, "2"), (-1, "621/64")], "1/2"),
    "newline-in-parentheses": ("(Real.log 2 -\n FSTAR) ≤ 1", [(1, "2"), (-1, "621/64")], "1"),
    "ascii-relation": ("Real.log 2 - FSTAR <= 1", [(1, "2"), (-1, "621/64")], "1"),
}


@pytest.mark.parametrize("way", sorted(ACCEPTED_BY_THE_GRAMMAR))
def test_GR_3_what_the_grammar_keeps_reads_as_lean_does(way):
    stmt, terms, q = ACCEPTED_BY_THE_GRAMMAR[way]
    got, escaped = outcome(stmt)
    assert escaped is None and got is not None, (got, escaped, fill_reason(stmt)[:300])
    assert (got.terms, got.q) == (terms, q), got


def test_GR_4_the_grammar_is_checked_first_on_the_raw_text():
    """match_log_enclosure calls _check_grammar(statement) before it splits or substitutes the text."""
    fn = next(n for n in _tree().body if isinstance(n, ast.FunctionDef) and n.name == "match_log_enclosure")
    calls = [(n.lineno, _called(n)) for n in ast.walk(fn) if isinstance(n, ast.Call)]
    grammar = [ln for ln, name in calls if name == "_check_grammar"]
    first_split = min((ln for ln, name in calls if name in ("split", "sub", "_sub_log", "prep")), default=None)
    assert grammar and first_split is not None and min(grammar) < first_split, calls


# --------------------------------------------------------------------------------------------------------------------
# G-6 (the Lead's word R1C-C70, on the finding of restage 3): with the grammar in front, the marker rows G-1 and G-2
# no longer reach the guarded parser. This row reaches it alone: the grammar check patched out, the marker statement
# must still be refused, with no marker written. Its RED (the marker rule): the same row on a copy with the old
# conversion restored writes the marker, inside the suite, in both real environments.
# --------------------------------------------------------------------------------------------------------------------

def test_G_6_the_guarded_parser_alone_refuses_the_marker_statement(tmp_path, monkeypatch):
    monkeypatch.setattr(gap_fill, "_check_grammar", lambda statement: None)
    got, escaped = outcome(plant_call("MARK_g6") + " ≤ 0")
    assert not (tmp_path / "MARK_g6").exists(), "the statement ran as Python"
    assert (got, escaped) == (None, None), (got, escaped)
    why: list = []
    assert match_log_enclosure(plant_call("MARK_g6b") + " ≤ 0", why=why) is None
    assert not (tmp_path / "MARK_g6b").exists(), "the statement ran as Python"
    assert why and why[0].startswith("not parsed:"), why


# --------------------------------------------------------------------------------------------------------------------
# g-1 (bb's one read; the Lead measured it): a divisor whose value is zero. Lean reads x / 0 as 0; the Python reading
# has an infinite value, which can vanish before the result (1 / (1/0 + 1) is 0 there, 1 in Lean). The rule, in the
# grammar: a "/" is followed by a digit run that is not zero (with its optional power); a kept literal's denominator
# is not zero. No plant runs in these rows.
# --------------------------------------------------------------------------------------------------------------------

DIVISOR = "a divisor that is not a non-zero numeral"
REFUSED_DIVISORS = {
    # bb's three: each a spec with q 1 before, where Lean's statement has q 0
    "bb-infinite-inside": "Real.log 2 - FSTAR + 1 / (1/0 + 1) ≤ 1",
    "bb-zero-difference": "Real.log 2 - FSTAR + 1 / (1/(2 - 2) + 1) ≤ 1",
    "bb-zero-literal": "Real.log 2 - FSTAR + 1 / ((1 / 0 : ℝ) + 1) ≤ 1",
    "zero-literal-alone": "Real.log 2 - FSTAR + (1 / 0 : ℝ) ≤ 1",      # the literal's own rule, with no "/" before it
    # the Lead's three, the same value in both by accident before; refused now
    "accident-coefficient": "(1 + 1/(1/0)) * Real.log 2 - FSTAR ≤ 1",
    "accident-power": "Real.log 2 - FSTAR + (1/0) ^ 0 ≤ 1",
    "accident-reciprocal": "Real.log 2 - FSTAR + 1/(1/0) ≤ 1",
    # honest before, refused now: a parenthesised divisor's value would need evaluation
    "parenthesised-difference": "Real.log 2 - FSTAR ≤ 1 / (3 - 1)",
    "parenthesised-sum": "Real.log 2 - FSTAR ≤ 1 / (1/2 + 1)",
    # zero divisors the parser's value rule refused before, now refused by the grammar first
    "zero": "Real.log 2 - FSTAR ≤ 1 / 0",
    "zero-to-a-power": "Real.log 2 - FSTAR ≤ 1 / 0 ^ 2",
    # the other things that can follow a "/"
    "signed": "Real.log 2 - FSTAR ≤ 1 / -2",
    "a-log": "Real.log 2 - FSTAR ≤ 1 / Real.log 1",
    "fstar": "Real.log 2 - 1 / FSTAR ≤ 1",
}


@pytest.mark.parametrize("way", sorted(REFUSED_DIVISORS))
def test_DV_1_a_divisor_must_be_a_non_zero_numeral(way):
    _refused_with(REFUSED_DIVISORS[way], DIVISOR)


def test_DV_2_a_numeral_divisor_to_a_power_is_kept():
    """`1 / 2 ^ 0` is 1 in both readings: the base is a non-zero numeral, so the divisor is not zero."""
    got, escaped = outcome("Real.log 2 - FSTAR ≤ 1 / 2 ^ 0")
    assert escaped is None and got is not None, (got, escaped)
    assert (got.terms, got.q) == ([(1, "2"), (-1, "621/64")], "1"), got


def test_DV_3_a_divisor_with_a_leading_zero_is_refused_as_such():
    _refused_with("Real.log 2 - FSTAR ≤ 1 / 007", "a numeral with a leading zero")


# --------------------------------------------------------------------------------------------------------------------
# R1C-C71a (bb, on g-1): the divisor rule is tried on the token AFTER any blanks and newlines (the token list holds no
# blank); a unary minus there is refused, with or without a blank before its digits; "/-" glued is Lean's block-
# comment opener, refused by the comment's name first (both are refusals). Several blanks before a numeral divisor
# are kept. No plant runs in these rows.
# --------------------------------------------------------------------------------------------------------------------

AFTER_BLANKS_REFUSED = {
    "signed-after-a-blank": ("Real.log 2 - FSTAR ≤ 1 / - 2", DIVISOR),
    "slash-minus-glued": ("Real.log 2 - FSTAR ≤ 1 /-2", "a Lean comment"),
}


@pytest.mark.parametrize("way", sorted(AFTER_BLANKS_REFUSED))
def test_DV_4_the_divisor_rule_reads_past_blanks(way):
    stmt, piece = AFTER_BLANKS_REFUSED[way]
    _refused_with(stmt, piece)


AFTER_BLANKS_KEPT = {
    "several-blanks": "Real.log 2 - FSTAR ≤ 1 /    2",
    "newline-in-parentheses": "Real.log 2 - FSTAR ≤ (1 /\n 2)",
}


@pytest.mark.parametrize("way", sorted(AFTER_BLANKS_KEPT))
def test_DV_5_blanks_before_a_numeral_divisor_are_kept(way):
    got, escaped = outcome(AFTER_BLANKS_KEPT[way])
    assert escaped is None and got is not None, (got, escaped, fill_reason(AFTER_BLANKS_KEPT[way])[:300])
    assert (got.terms, got.q) == ([(1, "2"), (-1, "621/64")], "1/2"), got
