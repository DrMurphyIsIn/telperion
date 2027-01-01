"""Gap-driven emitter loop: sorry-in-cell -> extract goal -> route-match -> fill.

Automates the round-trip that was hand-driven cell-by-cell: the BG session writes
a cell whose analytic core is a ``sorry``-bodied standalone lemma, e.g.

    theorem log79_add_fstar : Real.log (7/9 : ℝ) + FSTAR + 1/24 ≤ 0 := by sorry

and this module EXTRACTS that goal, RECOGNIZES it as a log-combination enclosure,
AUTO-SELECTS the route (monotone / tangent / tight), GENERATES the proof with
``emit_log_combination``, and (optionally) VERIFIES it against a built Lean env.

Scope: the FSTAR-normalized log-enclosure family
``c·log(r) − k·FSTAR (+ const) ≤ q`` (``FSTAR = log(B)/N``, default the BG
``B=621/64, N=11``) — exactly the atoms the BG subaction cells need.  This is the
concrete first slice of an AXLE-style ``sorry2lemma`` → route-match → fill loop;
other emitter families can register their own matchers behind the same interface.

conjecture1_proved = False.
"""
from __future__ import annotations

try:
    from .confine import InputKind, kind_of  # B-2a: the kind of each call's text
except ImportError:                          # run as a script
    from telperion.confine import InputKind, kind_of

import re
from dataclasses import dataclass

import sympy as sp

try:
    from .emit_log_combination import (
        LogCombinationEmitter, log_combination_certificate, log_combination_family,
    )
    from .family import GridSpec
    from .lean import LeanProfile
    from .certify import certify
    from .parsing import ExpressionRefused, parse_expression
    from .workflow import emit, ValidationReport
except ImportError:  # run directly
    import os
    import sys
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from telperion.emit_log_combination import (
        LogCombinationEmitter, log_combination_certificate, log_combination_family,
    )
    from telperion.family import GridSpec
    from telperion.lean import LeanProfile
    from telperion.certify import certify
    from telperion.parsing import ExpressionRefused, parse_expression
    from telperion.workflow import emit, ValidationReport
try:
    from .lean_lint import gated_text
except ImportError:                      # run as a script
    from telperion.lean_lint import gated_text

#: Round One, the gap_fill item (F-1; bb p-2): the most digits a number written in a statement may have (a log term's
#: numerator or denominator, and the constant the spec writes). It is the bound of the number converter planned for
#: the second commit; that converter should take this constant from here (or this one should move into parsing.py
#: with it), so that the two never differ.
DIGITS_MAX = 1000
_BITS_MAX = int(DIGITS_MAX * 3.3219280948873626) + 1      # an int of more bits may have more than DIGITS_MAX digits


_FSTAR_PRELUDE = "noncomputable def FSTAR : ℝ := Real.log (621 / 64) / 11"

# theorem <name> : <statement> := by sorry   (statement may span lines but must not
# itself contain `:=` -- else the non-greedy match leaps across an intervening
# non-sorry declaration into the next `:= by sorry`).
# Binder groups before the `:` may be explicit `(...)`, implicit `{...}`,
# instance `[...]`, or strict-implicit `⦃...⦄` — RH/Mathlib-idiom lemmas lead with
# implicit binders (`{s : ℂ} {N : ℕ}`), which the original `(...)`-only skip missed
# (silently returning zero gaps on such lemmas).
_SORRY_THM = re.compile(
    r"(?:theorem|lemma)\s+([A-Za-z_][\w']*)\s*(?:[(\[{⦃][^)\]}⦄]*[)\]}⦄]\s*)*:\s*"
    r"((?:(?!:=)[\s\S])+?)\s*:=\s*by\s+sorry",
)
# r-5 (the gap_fill restage): the log's argument by a strict rule, as Lean reads it. Either a parenthesised argument,
# digits with an optional "/ digits" and an optional ": ℝ", its closing parenthesis REQUIRED and part of the match;
# or, after a blank, a bare run of digits taken as an integer and nothing more: Lean's application binds tighter than
# division, so in `Real.log 3 / 4` the "/ 4" stays in the text and divides the log. What follows a bare numeral and
# would continue it in Lean (".5", "e3", "⁻¹") is left in the text, where the parser refuses it. The bare form needs
# the blank: a name that merely begins with the letters (`Real.log2`) is another name, not the function.
_LOG = re.compile(r"Real\.log(?:\s*\(\s*([0-9]+(?:\s*/\s*[0-9]+)?)\s*(?::\s*ℝ)?\s*\)|\s+([0-9]+))")


@dataclass
class Gap:
    name: str
    statement: str


@dataclass
class EnclosureSpec:
    terms: list          # [(coeff, rat), (fneg, fstar_base)]
    q: str               # rational
    route: str           # monotone | tangent | tight
    fstar_base: str = "621/64"
    fstar_den: int = 11


# have <name> : <statement> := by sorry   (an explicit-typed subgoal inside a proof)
_SORRY_HAVE = re.compile(
    r"\bhave\s+([A-Za-z_][\w']*)\s*:\s*((?:(?!:=)[\s\S])+?)\s*:=\s*by\s+sorry",
)
_GOAL = re.compile(r"⊢\s*(.+)")


def extract_gaps(content: str, *, include_haves: bool = False):
    """All ``:= by sorry`` gaps in ``content`` as :class:`Gap`s — standalone
    theorems/lemmas, and (with ``include_haves``) explicit-typed ``have h : T := by
    sorry`` subgoals inside proofs (the AXLE ``have2lemma`` case; the ``have``'s type
    IS the goal, so no elaboration is needed to recover it)."""
    gaps = [Gap(name=m.group(1), statement=" ".join(m.group(2).split()))
            for m in _SORRY_THM.finditer(content)]
    if include_haves:
        gaps += [Gap(name=m.group(1), statement=" ".join(m.group(2).split()))
                 for m in _SORRY_HAVE.finditer(content)]
    return gaps


def extract_sorry_goals(content: str, *, env_dir, input_kind):
    """Recover the GOAL at each *bare* ``sorry`` (no explicit type) by elaborating a
    copy with every ``sorry`` replaced by ``?_`` and parsing Lean's ``unsolved
    goals`` report — the AXLE ``extract_proof_states`` lesson, Lean-backed (needs a
    built ``env_dir``).  Returns the list of goal strings (the RHS of each ``⊢``).
    For standalone/`have` gaps with explicit types, prefer ``extract_gaps`` (no build)."""
    kind_of(input_kind)                      # B-2a: the caller's kind, passed on
    from .verify import verify_lean
    probed = re.sub(r"\bsorry\b", "?_", content)
    r = verify_lean(probed, env_dir=env_dir, input_kind=input_kind)
    return [m.strip() for m in _GOAL.findall(r.raw)]


class _NotThisFamily(Exception):
    """Inside match_log_enclosure only: the statement cannot be read as this family; its reason."""


#: r-6 (the gap_fill restage): the CLOSED TOKEN GRAMMAR of a statement, read on its RAW text before any substitution.
#: The one principle: every token it accepts means the same to Lean, in a real-valued statement, and to the Python
#: reading; anything whose meaning could differ is not in it. Blanks are a space, a newline and a carriage return
#: (Lean refuses a tab). The tokens are tried in this order at each place.
_B = r"[ \r\n]"
_NUM_ARG = rf"[0-9]+(?:{_B}*/{_B}*[0-9]+)?"
_ACCEPTED_TOKENS = (
    ("blank", rf"{_B}+"),
    ("log", rf"Real\.log(?:{_B}*\({_B}*{_NUM_ARG}{_B}*(?::{_B}*ℝ)?{_B}*\)|{_B}+[0-9]+)"),    # r-5's two forms
    ("fstar", r"FSTAR(?![A-Za-z0-9_'.!?])"),
    ("literal", rf"\({_B}*{_NUM_ARG}{_B}*:{_B}*ℝ{_B}*\)"),     # (n : ℝ) or (n / m : ℝ): the other ascription kept
    ("power", rf"\^{_B}*[0-9]+"),                               # a literal natural exponent, and nothing else
    ("num", r"[0-9]+"),
    ("relation", r"≤|<="),
)
_REFUSED_TOKENS = (                                             # each refused by name, its reason in _GRAMMAR_REASON
    ("comment", r"--|/-|-/"),
    ("star_star", r"\*\*"),
    ("floor_division", r"//"),
    ("percent", r"%"),
    ("decimal_point", r"\."),
    ("bad_power", r"\^"),
    ("ascription", r"[:ℝ]"),
    ("other_relation", r"[<>=≥≠]"),
)
_OTHER_TOKENS = (
    ("operator", r"[-+*/]"),
    ("open", r"\("),
    ("close", r"\)"),
    ("name", r"[A-Za-z_][A-Za-z0-9_'.!?]*"),
    ("other", r"."),
)
_GRAMMAR = re.compile("|".join(f"(?P<{k}>{p})" for k, p in _ACCEPTED_TOKENS + _REFUSED_TOKENS + _OTHER_TOKENS), re.S)
_GRAMMAR_REASON = {
    "comment": "a Lean comment ('--', '/-' or '-/'): Lean does not read the text after it",
    "star_star": "'**' is not Lean's power (this family writes '^' with a literal exponent)",
    "floor_division": "a floor division '//' is not in this family's grammar",
    "percent": "'%' is not in this family's grammar",
    "decimal_point": "a decimal point: a decimal in the statement is not in this family's grammar",
    "bad_power": ("the exponent of '^' is not an integer literal (a bare run of digits): Lean elaborates an exponent "
                  "in the natural numbers"),
    "ascription": "a type ascription (':' or 'ℝ') outside the log's argument and a parenthesised numeral or quotient",
    "other_relation": "a relation other than ≤ (or <=)",
    "other": "an illegal character for this family's grammar",
    "leading_zero": "a numeral with a leading zero",
    "prefix_plus": "a prefix plus (no prefix '+' of Lean's is named by this reading)",
    "side_by_side": "two terms side by side (Lean reads that as a function application)",
    "tower": "a tower of powers",
    "no_base": "a power with no base",
    "minus_power": "a unary minus before a power (-a ^ n): how Lean groups it is not settled by this reading",
    "relations": "more than one relation",
    "unbalanced": "unbalanced parentheses in the expression",
    "divisor": ("a divisor that is not a non-zero numeral: Lean reads a division by zero as zero, the Python reading "
                "as an infinite value, which can vanish before the result"),
}
_REFUSED_KINDS = frozenset(k for k, _ in _REFUSED_TOKENS) | {"other"}
_OPERAND_END = frozenset({"num", "log", "fstar", "literal", "close", "power"})
_OPERAND_START = frozenset({"num", "log", "fstar", "literal", "open"})


def _name_reason(name: str) -> str:
    if re.fullmatch(r"LOG[0-9]+|F", name):
        return (f"unknown name {name!r}: the statement writes a placeholder's name (LOG<digits> or a bare F), which "
                f"the reading uses for its own terms")
    if name == "Real.log":
        return ("Real.log with an argument outside its two forms (digits or a quotient of digits in parentheses, or "
                "a bare run of digits)")
    return f"unknown name {name!r}: the only names are Real.log and FSTAR"


def _check_grammar(statement: str) -> None:
    """r-6: the raw statement must be made of the closed token grammar above, and nothing else; otherwise
    _NotThisFamily with the reason of the first token or sequence refused, in reading order.

    Kept: runs of ASCII digits (no leading zero unless the run is "0"); + - * /; ( and ), balanced; Real.log with its
    argument in r-5's two forms; FSTAR as a whole token; ": ℝ" inside the log's parenthesised argument and in
    "(n : ℝ)" or "(n / m : ℝ)" only; ^ followed by a bare run of digits only (a literal natural exponent: Lean
    elaborates an exponent in the natural numbers, so arithmetic or a sign there means another number); exactly one
    relation, ≤ or <=; blanks and newlines; a "/" only before a non-zero digit run (with its optional power), and a
    kept literal's denominator not zero (g-1: Lean reads x / 0 as 0; the Python reading's infinite value can vanish
    before the result). Each operator kept means the same in both: + - * / are left-associative at the same two
    levels in both (so 1 / 2 / 3 is (1 / 2) / 3); a unary minus after an operator, a "(" or the relation (2 * -3) is
    negation in both; ^ binds tighter than * and / in both. "The same in both" is by reading Lean's grammar; it is not
    measured by a Lean run.
    Refused by name: a comment (--, /-, -/), **, //, %, a decimal point, any other ^, an ascription anywhere else,
    another relation, any name but the two, a prefix plus, two terms side by side, a tower of powers, a unary minus
    directly before a power's base, a leading zero, a divisor that is not a non-zero numeral (a parenthesis, a sign,
    a name, a log, FSTAR, or 0), any other character.
    What remains outside even so (r-4's limit): FSTAR's meaning is the prelude's definition, and the emitted lemma is
    not tied to the gap's text by Lean."""
    toks: list = []                                 # (kind, text, unary) of every token that is not a blank
    pos = 0
    for m in _GRAMMAR.finditer(statement):
        kind, text = m.lastgroup, m.group()
        if m.start() != pos:                        # never: "other" matches any character
            raise _NotThisFamily(_GRAMMAR_REASON["other"])
        pos = m.end()
        if kind == "blank":
            continue
        if kind in _REFUSED_KINDS:
            raise _NotThisFamily(f"{_GRAMMAR_REASON[kind]}: {text!r}")
        if kind == "name":
            raise _NotThisFamily(_name_reason(text))
        if re.search(r"(?<![0-9])0[0-9]", text):
            raise _NotThisFamily(f"{_GRAMMAR_REASON['leading_zero']}: {text!r}")
        if kind == "literal" and "".join(text.split()).split(":")[0].partition("/")[2] == "0":
            raise _NotThisFamily(f"{_GRAMMAR_REASON['divisor']}: {text!r}")
        prev = toks[-1] if toks else None
        unary = kind == "operator" and (prev is None or prev[0] in ("open", "operator", "relation"))
        toks.append((kind, text, unary))
    depth, relations = 0, 0
    for i, (kind, text, unary) in enumerate(toks):
        prev = toks[i - 1][0] if i else None
        if unary and text == "+":
            raise _NotThisFamily(_GRAMMAR_REASON["prefix_plus"])
        if prev in _OPERAND_END and kind in _OPERAND_START:
            raise _NotThisFamily(_GRAMMAR_REASON["side_by_side"])
        if kind == "power" and prev == "power":
            raise _NotThisFamily(_GRAMMAR_REASON["tower"])
        if kind == "power" and prev not in _OPERAND_END:
            raise _NotThisFamily(_GRAMMAR_REASON["no_base"])
        if kind == "power" and _base_follows_a_unary_minus(toks, i):
            raise _NotThisFamily(_GRAMMAR_REASON["minus_power"])
        divisor = toks[i + 1] if i + 1 < len(toks) else None
        if kind == "operator" and text == "/" and not (divisor and divisor[0] == "num" and divisor[1] != "0"):
            raise _NotThisFamily(_GRAMMAR_REASON["divisor"])
        relations += kind == "relation"
        if relations > 1:
            raise _NotThisFamily(_GRAMMAR_REASON["relations"])
        depth += (kind == "open") - (kind == "close")
        if depth < 0 or (kind == "relation" and depth != 0):
            raise _NotThisFamily(_GRAMMAR_REASON["unbalanced"])
    if depth != 0:
        raise _NotThisFamily(_GRAMMAR_REASON["unbalanced"])


def _base_follows_a_unary_minus(toks: list, i: int) -> bool:
    """The power at toks[i]: is its base (one token, or a parenthesised group) directly after a unary minus?"""
    j, depth = i - 1, 0
    while j >= 0:
        depth += (toks[j][0] == "close") - (toks[j][0] == "open")
        if depth <= 0:
            break
        j -= 1
    return j >= 1 and toks[j - 1][2] and toks[j - 1][1] == "-"


def _round_trip_matches(spec, difference, log_sym, log_value, fstar_sym) -> bool:
    """r-1 (bb), the standing guard: the spec rendered back over the same declared names, c*LOGi + fneg*F - q, must
    EQUAL the parsed difference (L - R, the statement as ``difference <= 0``) exactly. The comparison is structural:
    sympy's canonical expanded form of rendered - difference must be the zero expression (exact rationals; no numeric
    test). The spec's numbers are read back from its own strings, as integers and integer rationals, and the log
    term's number it writes must be the number of the placeholder it renders (``log_value`` of ``log_sym``)."""
    (c, r_text), (fneg, _base) = spec.terms
    r_num, _, r_den = r_text.partition("/")
    if sp.Rational(int(r_num), int(r_den) if r_den else 1) != log_value:
        return False
    q_num, _, q_den = spec.q.partition("/")
    rendered = (sp.Integer(c) * log_sym + sp.Integer(fneg) * fstar_sym
                - sp.Rational(int(q_num), int(q_den) if q_den else 1))
    return sp.expand(rendered - difference) == 0


def match_log_enclosure(statement: str, *, fstar_base="621/64", fstar_den=11, why: list | None = None):
    """Parse ``c·log(r) − k·FSTAR (+ const) ≤ q`` -> ``EnclosureSpec`` (route TBD),
    or ``None`` if the statement is not a single-log FSTAR enclosure.

    Round One, the gap_fill item (F-1; bb's review of its note, p-1 to p-3): the statement comes from a Lean FILE, so
    its two sides go through the doors' guarded parser (parsing.parse_expression), with LOGi and F the only declared
    names and integer powers only; nothing evaluates its text. Nothing leaves this function as an error for a
    statement it cannot read: each refusal of the parser, and each failure while the text is prepared or read, is
    None. When ``why`` (a list) is given, the reason is appended to it, so the caller can tell a refused statement
    from one of another family (fill_gap carries it on its own refusal). A log term's number is built from its
    digits as ints (at most DIGITS_MAX digits each, a non-zero denominator). That promise is about TEXT the function
    cannot read: a ``statement`` that is not a str is a caller's error and raises TypeError, as before.

    The matcher never returns a spec that says another statement (bb, the gap_fill restage). First, the raw text must
    be made of the closed token grammar of _check_grammar (r-6), whose one principle is that every token it keeps
    means the same to Lean, in a real-valued statement, and to the Python reading: a Lean comment, an exponent that
    is not a literal natural number, a decimal, a name other than Real.log and FSTAR (a placeholder's own name among
    them) and every other character are not this family, each with its reason. Then a non-integer coefficient of
    FSTAR or of the log term is not this family; and the last check, _round_trip_matches, holds that the spec,
    rendered back over the same declared names, IS the parsed statement. What the round trip does not see is a
    misreading made by the substitution itself, since it compares with the text already substituted: the strict rule
    for the log's argument (_LOG, r-5) holds that: a parenthesised argument with its own closing parenthesis, or,
    after a blank, a bare run of digits and nothing more. A name that merely begins with the letters (``Real.log2``)
    is not the function, and is not read as it. What remains outside even so (r-4's limit): FSTAR's meaning is the
    prelude's definition, and the emitted lemma is not tied to the gap's text by Lean."""
    try:
        if "≤" not in statement and "<=" not in statement:
            return None
        _check_grammar(statement)              # r-6: the raw text, before any substitution
        lhs, rhs = re.split(r"≤|<=", statement, maxsplit=1)

        # substitute Real.log(rat) -> LOGi symbols, FSTAR -> F, strip ℝ ascriptions
        logs: list = []

        def _sub_log(m):
            arg = next(g for g in m.groups() if g is not None)     # the parenthesised argument, or the bare integer
            num, _, den = "".join(arg.split()).partition("/")
            if len(num) > DIGITS_MAX or len(den) > DIGITS_MAX:
                raise _NotThisFamily(f"a log term's number has more than {DIGITS_MAX} digits")
            p, q = int(num), int(den) if den else 1
            if q == 0:
                raise _NotThisFamily("a log term's number has a zero denominator")
            logs.append(sp.Rational(p, q))
            return f" LOG{len(logs) - 1} "

        def prep(s):
            s = _LOG.sub(_sub_log, s)
            s = s.replace("FSTAR", " F ").replace(":", " ").replace("ℝ", " ")
            s = s.replace("(", " ( ").replace(")", " ) ")
            return s

        lhs_s, rhs_s = prep(lhs).strip(), prep(rhs).strip()    # stripped: the size rule parses the text as Python
        n_logs = len(logs)
        syms = {f"LOG{i}": sp.Symbol(f"LOG{i}") for i in range(n_logs)}
        syms["F"] = sp.Symbol("F")
        try:                                    # the guarded parser: LOGi and F declared, integer powers only
            L = parse_expression(lhs_s, tuple(syms.values()))
            R = parse_expression(rhs_s, tuple(syms.values()))
        except ExpressionRefused as exc:
            raise _NotThisFamily(f"not parsed: {exc}") from None
        expr = sp.expand(L - R)  # inequality is expr ≤ 0

        F = syms["F"]
        fc = expr.coeff(F, 1)
        if not fc.is_number:
            raise _NotThisFamily("the coefficient of FSTAR is not a number")
        if not fc.is_Integer:
            raise _NotThisFamily("the coefficient of FSTAR is not an integer")
        # collect the single leading log term
        log_terms = []
        for i in range(n_logs):
            c = expr.coeff(syms[f"LOG{i}"], 1)
            if c != 0:
                if not c.is_number:
                    raise _NotThisFamily("a log term's coefficient is not a number")
                log_terms.append((c, logs[i], syms[f"LOG{i}"]))
        if len(log_terms) != 1:
            return None  # only the single-leading-log family for now
        (c, r, log_sym) = log_terms[0]
        const = expr
        for i in range(n_logs):
            const = const.coeff(syms[f"LOG{i}"], 0)
        const = const.coeff(F, 0)
        # normalized: c·log(r) + fc·F + const ≤ 0  ==>  c·log(r) − k·FSTAR ≤ q
        #   fneg (= −k) = fc ;  q = −const
        if not c.is_Integer:
            raise _NotThisFamily("the log term's coefficient is not an integer")
        if c <= 0:
            return None
        terms = [(int(c), f"{r.p}/{r.q}" if r.q != 1 else f"{r.p}"),
                 (int(fc), fstar_base)]
        if not const.is_Rational:
            raise _NotThisFamily("the constant term is not a rational number")
        q = -const
        if max(abs(q.p).bit_length(), q.q.bit_length()) > _BITS_MAX:
            raise _NotThisFamily(f"the constant term has more than {DIGITS_MAX} digits")
        spec = EnclosureSpec(terms=terms, q=f"{q.p}/{q.q}" if q.q != 1 else f"{q.p}",
                             route="", fstar_base=fstar_base, fstar_den=fstar_den)
        if not _round_trip_matches(spec, expr, log_sym, r, F):
            raise _NotThisFamily("the spec does not say the statement back (round trip)")
        return spec
    except _NotThisFamily as exc:
        if why is not None:
            why.append(str(exc))
        return None


def pick_route(spec: EnclosureSpec) -> str:
    """Try monotone -> tangent -> tight; return the first route whose certificate
    accepts (raising if none does)."""
    order = ["monotone", "tangent", "tight"] if sp.Rational(spec.q) == 0 \
        else ["tangent", "tight", "monotone"]
    last = None
    for route in order:
        try:
            log_combination_certificate(
                terms=spec.terms, q=spec.q, route=route,
                fstar_base=spec.fstar_base, fstar_den=spec.fstar_den)
            return route
        except ValueError as e:
            last = e
    raise ValueError(f"no route fills {spec.terms} ≤ {spec.q}: {last}")


@dataclass
class FillResult:
    """Outcome of filling one gap.  ``verified``/``axioms_clean`` are ``None`` when
    no ``env_dir`` was supplied (fill-only).  They are about the EMITTED lemma (``proof``),
    which Lean checks; the gap's own text is matched to it by the Python reading only
    (match_log_enclosure's round trip), not by Lean."""

    name: str
    proof: str
    matcher: str
    route: str = ""
    verified: object = None       # bool | None
    axioms_clean: object = None   # bool | None
    repaired: list = None         # list of repair records (from telperion.repair)


# --- extensible matcher registry ------------------------------------------------
# A matcher is a (name, recognizer, filler) triple:
#   recognizer(statement) -> spec | None   (None = not this family; may RAISE
#       ValueError if the family shape matches but is unfillable, e.g. no route)
#   filler(gap, spec) -> (proof: str, route: str)
_MATCHERS: list = []


def register_matcher(name, recognizer, filler):
    """Register a gap-family matcher.  Other emitter families plug in here behind
    the same extract -> match -> fill interface (cf. AXLE's family-agnostic loop)."""
    _MATCHERS.append((name, recognizer, filler))


def _extract_theorem(text: str, name: str) -> str:
    """Pull the full ``theorem <name> … := by …`` block out of an emitted file."""
    start = text.index(f"theorem {name}")
    end = text.find("\nend ", start)
    return (text[start:end] if end != -1 else text[start:]).rstrip()


def _log_enclosure_recognizer(statement: str, why: list | None = None):
    spec = match_log_enclosure(statement, why=why)
    if spec is None:
        return None
    spec.route = pick_route(spec)   # raises ValueError if no route fills it
    return spec


def _log_enclosure_filler(gap: Gap, spec: EnclosureSpec):
    fam = log_combination_family(
        "Gap", GridSpec([("case", [0])]), lambda pt: gap.name,
        spec=lambda pt: {"terms": spec.terms, "q": spec.q, "route": spec.route,
                         "fstar_base": spec.fstar_base, "fstar_den": spec.fstar_den})
    rep = emit(certify(fam),
               LeanProfile(namespace=("Gap",), prelude=""),
               [LogCombinationEmitter()],
               ValidationReport(checks=(("log_combination", True),)))
    text = next(iter(rep.files.values()))
    return _extract_theorem(text, gap.name), spec.route


register_matcher("log_enclosure", _log_enclosure_recognizer, _log_enclosure_filler)


def fill_gap(gap: Gap, *, input_kind, env_dir=None, prelude=None, repair=True,
             allow_axioms=()) -> FillResult:
    """Extract -> match (registry) -> route-select -> emit, then optionally VERIFY
    (and repair) against a built Lean env.  Returns a :class:`FillResult`.  Raises
    ``ValueError`` if no registered family matches (or a matched family cannot fill).
    """
    kind_of(input_kind)                    # B-2a: the caller's kind; its file is in the verified text (k-7')
    refused = []                           # (matcher, reason): a statement a matcher could not read (gap_fill F-1)
    for name, recognizer, filler in _MATCHERS:
        why: list = []
        spec = recognizer(gap.statement, why) if recognizer is _log_enclosure_recognizer \
            else recognizer(gap.statement)   # may raise ValueError (matched-but-unfillable)
        if spec is None:
            refused += [(name, w) for w in why]
            continue
        proof, route = filler(gap, spec)
        proof = gated_text(proof, path="gap_fill.fill_gap proof")
        res = FillResult(name=gap.name, proof=proof, matcher=name, route=route,
                         repaired=[])
        if env_dir is not None:
            pre = _FSTAR_PRELUDE if prelude is None else prelude
            content = gated_text(f"import Mathlib\n{pre}\n{proof}\n", path="gap_fill.fill_gap content")
            if repair:
                from .repair import verify_with_repair
                r, final, applied = verify_with_repair(
                    content, env_dir=env_dir, decls=[gap.name], allow_axioms=allow_axioms, input_kind=input_kind)
                res.repaired = applied
                if applied and r.okay and r.axioms_clean:
                    res.proof = _extract_theorem(final, gap.name)
            else:
                from .verify import verify_lean
                r = verify_lean(content, env_dir=env_dir, decls=[gap.name],
                                allow_axioms=allow_axioms, input_kind=input_kind)
            res.verified = r.okay
            res.axioms_clean = r.axioms_clean
        return res
    reasons = "".join(f"; {name}: not this family: {w}" for name, w in refused)
    raise ValueError(f"gap {gap.name!r} matched no registered family: {gap.statement}{reasons}")


def _main(argv=None) -> int:
    import argparse
    from pathlib import Path
    from .trust.claims import dev_loop_line
    ap = argparse.ArgumentParser(description="Fill sorry log-enclosure gaps with emitted proofs. With --env: "
                                 + dev_loop_line(env="--env"))
    ap.add_argument("file", help="Lean file containing `:= by sorry` enclosure lemmas")
    ap.add_argument("--env", help="built Lake project dir to VERIFY the fills against")
    a = ap.parse_args(argv)
    if a.env == "":
        ap.error("--env is empty: name the built Lake project dir (an empty value would run Lean in the "
                 "current directory)")
    if a.env is not None:
        print(dev_loop_line(env=a.env))
    content = Path(a.file).read_text(encoding="utf-8")
    gaps = extract_gaps(content)
    if not gaps:
        print("no `:= by sorry` gaps found")
        return 0
    from .confine import ConfineRefused
    from .verify import ForeignEnvRefused
    ok = True
    for g in gaps:
        try:
            res = fill_gap(g, env_dir=a.env, input_kind=InputKind.FOREIGN)   # B-2a k-7': a door
        except (ConfineRefused, ForeignEnvRefused) as e:                    # a refusal, never a "[skip]"
            print(f"gap_fill: refused: {e}")
            return 2
        except ValueError as e:
            print(f"[skip] {g.name}: {e}")
            continue
        vtag = "" if res.verified is None else (
            f"  [the emitted lemma verified, axioms {'clean' if res.axioms_clean else 'DIRTY'}; "
            f"the gap's own text matched by the Python reading only]"
            if res.verified else "  [the emitted lemma did NOT verify]")
        rep = f"  (repaired: {[r[1] + '->' + r[2] for r in res.repaired]})" if res.repaired else ""
        print(f"[fill] {g.name}  (matcher={res.matcher}, route={res.route}){vtag}{rep}")
        print(res.proof)
        print()
        if res.verified is False or res.axioms_clean is False:
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(_main())
