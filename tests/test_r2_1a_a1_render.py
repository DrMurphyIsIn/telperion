"""R2-1a a-1 (arch R2_1A_A1_NOTE v0.2 2f0f870c and v0.3; bb's reviews a9bd5bf2, 918ab631): what `rendered` binds
(the parser, R2, the division flag, the renderer's corpus digest), the order of rendering before any rung, who
states the provenance, the exit tables and the sentence forms. RED rows, written before any code; fakes only, no
Lean (the pipeline rows use test_k2_pipeline_prove's fake World).

Each row imports a new name inside its own test. R-12's renderings are MEASURED by its own test here (the failing
assertion prints them at RED) and written in as literals at GREEN (bb A-2: no ad-hoc run)."""
from __future__ import annotations

import inspect
import pathlib
import re

import pytest

import telperion
from telperion import parsing
from telperion.kernel import render_ref
from telperion.kernel.render_ref import render_stmt
from telperion.trust.claims import SENTENCE, Status, status_line

D = "d" * 64
SRC = pathlib.Path(telperion.__file__).parent
CLAIM = re.compile(r"kernel[- ]checked", re.IGNORECASE)

#: the renderer's corpus (p-10): R-12's table, A-2's cancelled divisions, h-3's mixed and safe cases, and plain ones
CORPUS = [("u + 1", "u"), ("1 + u", "u"), ("u*2", "u"), ("(u+1)*(u+1)", "u"), ("u/u - 1 + u", "u"),
          ("u*(1/u)", "u"), ("(u-1)/(u-1)", "u"), ("u/u + 1/(1 + u)", "u"), ("1/u + 1/u", "u"), ("u**(1-2)", "u"),
          ("1/(1+u)", "u"), ("u**2 - 2*u + 1", "u"), ("u*v + 1", "u,v")]
#: v0.4 (bb's ruling 43852166, item 2): the TR inputs of the helper's list that are a-1's, by id; (text, symbols)
TR = [("TR-1", "u/u - 1", "u"), ("TR-2", "u/u - 1 + u", "u"), ("TR-3", "(u - 1)/(u - 1) - 1", "u"),
      ("TR-4a", "u/v*v - u", "u,v"), ("TR-4b", "u/(u/v) - v", "u,v"), ("TR-7a", "0/u", "u"), ("TR-7b", "0*(1/u)", "u"),
      ("TR-8a", "u**0", "u"), ("TR-8b", "0**0", "u"), ("TR-9", "4**(1/2) - 2", "u"),
      ("TR-10a", "u**(1/2 + 1/2) - u", "u"), ("TR-10b", "(u**2)**(1/2) - u", "u"), ("TR-11", "1**u - 1", "u"),
      ("TR-13a", "2*(u + 1)", "u"), ("TR-13b", "u + u", "u"), ("TR-13c", "u*u", "u"), ("TR-13d", "(u*v)**2", "u,v"),
      ("TR-13e", "u - v", "u,v"), ("TR-13f", "u/2", "u"), ("TR-13g", "2**10 + u", "u"), ("TR-13h", "1/2 + 1/3", "u"),
      ("TR-14a", "-u**2", "u"), ("TR-14b", "u^2^3", "u"), ("TR-14c", "u/v/w", "u,v,w"), ("TR-15", "1.5*0 + u", "u"),
      ("mixed", "u/u + 1/(1 + u)", "u"), ("safe-1", "(u + 1)/(u + 1)", "u"), ("safe-2", "1/u + 1/u", "u")]
#: v0.5 (bb's m-1): the provenance carries the two counts, typed_operations = parsing.typed_operation_count(text) and
#: rendered_operations = R2's division_count, and NO key derived from them. What the comparison SHOWS: True, a typed
#: operation is not in the statement; False, the comparison shows nothing (a divisor that evaluation splits into
#: factors can mask a removed operation: R-40). TR-15 is measured by R-37 to R-39, so it has no expectation here.
SHOWS = {"u + 1": False, "1 + u": False, "u*2": False, "(u+1)*(u+1)": False, "u/u - 1 + u": True,
       "u*(1/u)": True, "(u-1)/(u-1)": True, "u/u + 1/(1 + u)": True, "1/u + 1/u": True, "u**(1-2)": False,
       "1/(1+u)": False, "u**2 - 2*u + 1": False, "u*v + 1": False,
       "u/u - 1": True, "(u - 1)/(u - 1) - 1": True, "u/v*v - u": True, "u/(u/v) - v": True, "0/u": True,
       "0*(1/u)": True, "4**(1/2) - 2": True, "u**(1/2 + 1/2) - u": True, "(u**2)**(1/2) - u": True,
       "1**u - 1": True, "(u + 1)/(u + 1)": True,
       "2*(u + 1)": False, "u + u": False, "u*u": False, "(u*v)**2": False, "u - v": False, "u/2": False,
       "2**10 + u": False, "1/2 + 1/3": False, "-u**2": False, "u^2^3": False, "u/v/w": False, "u**0": False,
       "0**0": False}
FLAG_INPUTS = CORPUS + [(t, s) for _i, t, s in TR if t in SHOWS and (t, s) not in CORPUS]
#: R-39: every TR input and every corpus input (TR-15 included)
COUNT_INPUTS = CORPUS + [(t, s) for _i, t, s in TR if (t, s) not in CORPUS]
#: R-39's pins of each input's (typed_operations, rendered_operations): written at GREEN from R-39's measurement
COUNTS: dict = {
    'u + 1': (0, 0),
    '1 + u': (0, 0),
    'u*2': (0, 0),
    '(u+1)*(u+1)': (0, 0),
    'u/u - 1 + u': (1, 0),
    'u*(1/u)': (1, 0),
    '(u-1)/(u-1)': (1, 0),
    'u/u + 1/(1 + u)': (2, 1),
    '1/u + 1/u': (2, 1),
    'u**(1-2)': (1, 1),
    '1/(1+u)': (1, 1),
    'u**2 - 2*u + 1': (0, 0),
    'u*v + 1': (0, 0),
    'u/u - 1': (1, 0),
    '(u - 1)/(u - 1) - 1': (1, 0),
    'u/v*v - u': (1, 0),
    'u/(u/v) - v': (2, 0),
    '0/u': (1, 0),
    '0*(1/u)': (1, 0),
    'u**0': (0, 0),
    '0**0': (0, 0),
    '4**(1/2) - 2': (1, 0),
    'u**(1/2 + 1/2) - u': (1, 0),
    '(u**2)**(1/2) - u': (1, 0),
    '1**u - 1': (1, 0),
    '2*(u + 1)': (0, 0),
    'u + u': (0, 0),
    'u*u': (0, 0),
    '(u*v)**2': (0, 0),
    'u - v': (0, 0),
    'u/2': (0, 0),
    '2**10 + u': (0, 0),
    '1/2 + 1/3': (0, 0),
    '-u**2': (0, 0),
    'u^2^3': (0, 0),
    'u/v/w': (2, 2),
    '1.5*0 + u': (0, 0),
    '(u + 1)/(u + 1)': (1, 0),
}
#: R-40 (bb's m-1): the masked inputs, a divisor that evaluation splits into two factors
MASKED = [("u/u + 1/(v*w)", "u,v,w"), ("u/u + 1/((1 + u)*(2 + u))", "u")]
#: R-40's pins of the masked inputs' rendered statements: written at GREEN from the measurement, only if the counts
#: are equal as measured (bb: no pin is written without bb otherwise)
MASKED_PROPS: dict = {
    'u/u + 1/(v*w)': '∀ (u v w : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ w → (0:ℝ) ≤ ((1:ℝ) + (((1:ℝ) / (v ^ (1:ℕ))) * ((1:ℝ) / (w ^ (1:ℕ)))))',
    'u/u + 1/((1 + u)*(2 + u))': '∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + (((1:ℝ) / (((1:ℝ) + u) ^ (1:ℕ))) * ((1:ℝ) / (((2:ℝ) + u) ^ (1:ℕ)))))',
}
#: R-38's pins of today's parser and R2 on every TR input: written at GREEN from R-37's measurement (empty at RED)
TODAY: dict = {
    'u/u - 1': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    'u/u - 1 + u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ u', False),
    '(u - 1)/(u - 1) - 1': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    'u/v*v - u': ('∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ (0:ℝ)', False),
    'u/(u/v) - v': ('∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ (0:ℝ)', False),
    '0/u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    '0*(1/u)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    'u**0': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (1:ℝ)', False),
    '0**0': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (1:ℝ)', False),
    '4**(1/2) - 2': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    'u**(1/2 + 1/2) - u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    '(u**2)**(1/2) - u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    '1**u - 1': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (0:ℝ)', False),
    '2*(u + 1)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((2:ℝ) + ((2:ℝ) * u))', False),
    'u + u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((2:ℝ) * u)', False),
    'u*u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (u ^ (2:ℕ))', False),
    '(u*v)**2': ('∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ ((u ^ (2:ℕ)) * (v ^ (2:ℕ)))', False),
    'u - v': ('∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ (u + ((-1:ℝ) * v))', False),
    'u/2': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (((1:ℝ) / (2:ℝ)) * u)', False),
    '2**10 + u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1024:ℝ) + u)', False),
    '1/2 + 1/3': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((5:ℝ) / (6:ℝ))', False),
    '-u**2': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((-1:ℝ) * (u ^ (2:ℕ)))', False),
    'u^2^3': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (u ^ (8:ℕ))', False),
    'u/v/w': ('∀ (u v w : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ w → (0:ℝ) ≤ (u * ((1:ℝ) / (v ^ (1:ℕ))) * ((1:ℝ) / (w ^ (1:ℕ))))', True),
    '1.5*0 + u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ u', False),
    'u/u + 1/(1 + u)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + ((1:ℝ) / (((1:ℝ) + u) ^ (1:ℕ))))', True),
    '(u + 1)/(u + 1)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (1:ℝ)', False),
    '1/u + 1/u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((2:ℝ) * ((1:ℝ) / (u ^ (1:ℕ))))', True),
}
#: R-12's pinned renderings: filled at GREEN from this file's RED measurement (empty at RED, so the row prints them)
RENDERINGS: dict = {
    'u + 1': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)', False),
    '1 + u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)', False),
    'u*2': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((2:ℝ) * u)', False),
    '(u+1)*(u+1)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (((1:ℝ) + u) ^ (2:ℕ))', False),
    'u/u - 1 + u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ u', False),
    'u*(1/u)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (1:ℝ)', False),
    '(u-1)/(u-1)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (1:ℝ)', False),
    'u/u + 1/(1 + u)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + ((1:ℝ) / (((1:ℝ) + u) ^ (1:ℕ))))', True),
    '1/u + 1/u': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((2:ℝ) * ((1:ℝ) / (u ^ (1:ℕ))))', True),
    'u**(1-2)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) / (u ^ (1:ℕ)))', True),
    '1/(1+u)': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) / (((1:ℝ) + u) ^ (1:ℕ)))', True),
    'u**2 - 2*u + 1': ('∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + (u ^ (2:ℕ)) + ((-2:ℝ) * u))', False),
    'u*v + 1': ('∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → (0:ℝ) ≤ ((1:ℝ) + (u * v))', False),
}
GUARDED = re.compile(r"^∀ \((?P<names>[a-z]\w*(?: [a-z]\w*)*) : ℝ\), (?:0 ≤ [a-z]\w* → )+\(0:ℝ\) ≤ (?P<body>.*)$")


def _render(text, syms):
    expr, symbols = parsing.parse_goal(text, syms)
    return render_stmt(expr, symbols)


# ---------------------------------------------------------------- R-5: R2's output has the guards and nothing else
def _guards_only(prop: str) -> bool:
    m = GUARDED.match(prop)
    return bool(m) and not any(c in m.group("body") for c in "→∀∃∧¬")


@pytest.mark.parametrize("text,syms", CORPUS, ids=[t for t, _ in CORPUS])
def test_R5_r2s_output_is_the_symbol_guards_and_a_body_with_no_binder(text, syms):
    assert _guards_only(_render(text, syms).prop)


def test_R5_control_the_matcher_refuses_one_more_arrow():
    assert not _guards_only("∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ (u → u)")


# ---------------------------------------------------------------- R-12, R-31 (A-2, h-3, m-1): the two counts
@pytest.mark.parametrize("text,syms", FLAG_INPUTS, ids=[t for t, _ in FLAG_INPUTS])
def test_R12_R31_the_two_counts_and_what_they_show(text, syms):
    typed, rendered = parsing.typed_operation_count(text), _render(text, syms).division_count
    assert (typed > rendered) is SHOWS[text], (text, typed, rendered)


def test_R31_the_mixed_case_and_the_exponent_rule():          # the two counts themselves (m-1: no derived key)
    assert parsing.typed_operation_count("u/u + 1/(1 + u)") == 2 and _render("u/u + 1/(1 + u)", "u").division_count == 1
    assert [parsing.typed_operation_count(t) for t in ("u**(1-2)", "u**-1", "4**(1/2) - 2", "1**u - 1")] == [1, 1, 1, 1]
    assert [parsing.typed_operation_count(t) for t in ("u/2", "1/2 + 1/3", "u**0", "2**10 + u", "u^2^3")] == [0] * 5


# ---------------------------------------------------------------- R-37, R-38 (v0.4): today's parser and R2 on the TR inputs
def _measure(text, syms):
    """Today's parser and R2: (the rendered prop, division_total), or ("REFUSED", the refusal's words)."""
    try:
        r = _render(text, syms)
    except Exception as exc:                            # the parse's or R2's refusal, recorded as measured
        return ("REFUSED", f"{type(exc).__name__}: {exc}")
    return (r.prop, r.division_total)


def test_R37_MEASURE_todays_parser_and_r2_on_every_tr_input():
    """A measurement, printed for the RED console (pytest -rP), not an assertion of a value."""
    rows = [(i, t, s, _measure(t, s)) for i, t, s in TR]
    for i, t, s, m in rows:
        print(f"MEASURED {i:8} {t!r:24} [{s}] -> " + (f"REFUSED: {m[1]}" if m[0] == "REFUSED"
                                                        else f"{m[0]}   division_total={m[1]}"))
    assert len(rows) == len(TR)


@pytest.mark.parametrize("ident,text,syms", TR, ids=[i for i, _t, _s in TR])
def test_R38_today_pin_of_the_parser_and_r2(ident, text, syms):
    assert _measure(text, syms) == TODAY.get(text, "NOT PINNED YET"), _measure(text, syms)


def test_R38_control_division_total_where_todays_field_already_tells():
    assert _render("u/2", "u").division_total is False and _render("u/u - 1", "u").division_total is False
    assert _render("u/v/w", "u,v,w").division_total is True and _render("1/(1+u)", "u").division_total is True


def test_R38_control_the_helpers_prediction_for_u_plus_u():
    assert _render("u + u", "u").prop == "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((2:ℝ) * u)"


def test_R12_the_parser_and_r2s_renderings_measured():
    measured = {t: (_render(t, s).prop, _render(t, s).division_total) for t, s in CORPUS}
    assert measured == RENDERINGS, measured


def test_R12_control_a_surviving_negative_power_is_division_total():
    assert _render("1/(1+u)", "u").division_total is True and _render("u + 1", "u").division_total is False


# ---------------------------------------------------------------- R-39, R-40, R-41 (v0.5 m-1): the counts measured
def _counts(text, syms):
    return parsing.typed_operation_count(text), _render(text, syms).division_count


def test_R39_MEASURE_each_inputs_two_counts():
    """A measurement, printed for the console (pytest -rP), not an assertion of a value."""
    for t, s in COUNT_INPUTS:
        typed, rendered = _counts(t, s)
        print(f"MEASURED {t!r:26} [{s}] typed_operations={typed} rendered_operations={rendered}")
    assert len(COUNT_INPUTS) == len({t for t, _ in COUNT_INPUTS})


@pytest.mark.parametrize("text,syms", COUNT_INPUTS, ids=[t for t, _ in COUNT_INPUTS])
def test_R39_pin_of_each_inputs_two_counts(text, syms):
    assert _counts(text, syms) == COUNTS.get(text, "NOT PINNED YET"), _counts(text, syms)


def test_R39_input_states_the_two_counts_of_the_doors_own_text():
    """Added at GREEN (a gap found while naming the plants: no row held the counts _input writes into the object): the
    provenance's two counts are the parser's and R2's for the door's own typed text."""
    from telperion.kernel import pipeline as Pl
    expr, symbols = parsing.parse_goal("u/u - 1 + u", "u")
    out = Pl.ProveOutcome(final=None)
    Pl._input(Pl.ProveUnit(name="g", expression="u/u - 1 + u", expr=expr, symbols=symbols, namespace=None,
                           rungs=lambda ns: iter(())), out)
    p = out.provenance.to_json()
    assert (p["typed_operations"], p["rendered_operations"]) == COUNTS["u/u - 1 + u"] == (1, 0), p


@pytest.mark.parametrize("text,syms", MASKED, ids=[t for t, _ in MASKED])
def test_R40_the_masked_inputs_counts_equal_and_a_division_gone(text, syms):
    typed, rendered = _counts(text, syms)
    prop = _render(text, syms).prop
    print(f"MEASURED {text!r} [{syms}] typed_operations={typed} rendered_operations={rendered} -> {prop}")
    assert typed == rendered, ("the counts are not equal as measured: STOP, report, no pin", text, typed, rendered)
    assert "/ (u ^ (" not in prop, prop                # u/u's division is gone from the statement
    assert prop == MASKED_PROPS.get(text, "NOT PINNED YET"), prop


@pytest.mark.xfail(strict=True, reason="OPEN: a typed division is gone from the statement; closed by a-3 (entry 10)")
@pytest.mark.parametrize("text,syms", MASKED, ids=[t for t, _ in MASKED])
def test_R41_OPEN_the_masked_inputs_statement_is_not_todays_simplification(text, syms):
    from telperion.kernel import pipeline as Pl
    expr, symbols = parsing.parse_goal(text, syms)
    out = Pl.ProveOutcome(final=None)
    Pl._input(Pl.ProveUnit(name="g", expression=text, expr=expr, symbols=symbols, namespace=None,
                           rungs=lambda ns: iter(())), out)
    assert out.statement_text != MASKED_PROPS[text], out.statement_text     # the door's statement, as typed


# ---------------------------------------------------------------- R-13 (p-10): the renderer's digest
def corpus_digest(corpus) -> str:
    """R2's renderings of `corpus` as one sha256 (p-10): each input's text, symbols, prop and division_total, as
    canonical JSON. Moved here at GREEN from v0.3 5's `render_ref.corpus_digest`, with its two rows: render_ref may
    import only sympy.core and trust.names (tests/test_layers.py), and the corpus is text that only the parser
    reads; render_ref keeps the pinned constant RENDER_DIGEST."""
    import hashlib
    import json
    rows = [[t, s, _render(t, s).prop, _render(t, s).division_total] for t, s in corpus]
    text = json.dumps(rows, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def test_R13_the_corpus_digest_is_the_pinned_constant():
    assert corpus_digest(CORPUS) == render_ref.RENDER_DIGEST, corpus_digest(CORPUS)


def test_R13_one_changed_entry_changes_the_digest():
    assert corpus_digest(CORPUS) != corpus_digest(CORPUS[:-1] + [("u*v + 2", "u,v")])


# ---------------------------------------------------------------- R-7, R-9, R-21, R-29: who states the provenance
CTOR = re.compile(r"provenance\.(?:rendered|card|benchmark)\(")
STATED = re.compile(r"\.(?:provenance|found|hypotheses)\s*=(?!=)")


def _sites(pattern: re.Pattern, skip=("trust/provenance.py",)) -> list[tuple[str, int]]:
    out = []
    for p in sorted(SRC.rglob("*.py")):
        rel = str(p.relative_to(SRC))
        if rel in skip:
            continue
        for i, ln in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            if pattern.search(ln):
                out.append((rel, i))
    return out


def _input_lines() -> range:
    from telperion.kernel import pipeline
    lines, start = inspect.getsourcelines(pipeline._input)
    return range(start, start + len(lines))


def test_R7_the_provenance_constructors_are_called_only_in_input():
    sites = _sites(CTOR)
    assert sites and all(f == "kernel/pipeline.py" and i in _input_lines() for f, i in sites), sites


def test_R9_R21_R29_only_input_states_provenance_found_and_hypotheses():
    sites = _sites(STATED)
    assert sites and all(f == "kernel/pipeline.py" and i in _input_lines() for f, i in sites), sites


def test_R7_control_the_check_finds_a_planted_second_call():
    assert CTOR.search("    p = provenance.rendered(renderer='R2')") and not CTOR.search("rendered(")


def test_R21_input_states_rendered_by_r2_with_no_hypothesis():
    import sympy as sp
    from telperion.kernel import pipeline as Pl
    u = sp.Symbol("u", nonnegative=True)
    out = Pl.ProveOutcome(final=None)
    Pl._input(Pl.ProveUnit(name="g", expression="1 + u", expr=1 + u, symbols=(u,), namespace=None,
                           rungs=lambda ns: iter(())), out)
    p = out.provenance.to_json()
    assert (p["kind"], p["renderer"], p["renderer_digest"], out.hypotheses, out.found) == \
        ("rendered", "R2", render_ref.RENDER_DIGEST, (), "guards"), p


# ---------------------------------------------------------------- R-11 (A-1): rendered and stated before any rung
def _world_seq(monkeypatch, tmp_path, with_provenance: bool):
    from telperion.kernel import pipeline as Pl
    from test_k2_pipeline_prove import World, ev, unit
    world, seq = World(monkeypatch, tmp_path), []
    real_render = Pl.render_stmt
    monkeypatch.setattr(Pl, "render_stmt", lambda *a, **k: (seq.append("render"), real_render(*a, **k))[1])
    if with_provenance:
        from telperion.trust import provenance as P
        real = P.rendered
        monkeypatch.setattr(P, "rendered", lambda **k: (seq.append("provenance"), real(**k))[1])
    src = world.source([ev()])

    def rungs(ns):
        seq.append("rungs")
        yield from src(ns)
    out = Pl.KernelPipeline.prove(unit(rungs), trusted_env="/env")
    return seq, out


def test_R11_the_statement_and_its_provenance_exist_before_the_first_rung_is_asked(monkeypatch, tmp_path):
    seq, out = _world_seq(monkeypatch, tmp_path, True)
    assert seq[:3] == ["render", "provenance", "rungs"] and out.provenance is not None, seq


def test_R11_control_the_statement_is_rendered_before_the_first_rung_today(monkeypatch, tmp_path):
    seq, out = _world_seq(monkeypatch, tmp_path, False)
    assert seq[:2] == ["render", "rungs"] and out.final.status is Status.KERNEL_CHECKED, seq


# ---------------------------------------------------------------- R-20 (Q-1, s-3): the exit tables
def test_R20_the_new_codes_and_the_batch_order():
    from telperion.kernel import batch
    from telperion.trust import claims as C
    assert (C.KERNEL_EXIT[Status.CONDITIONAL], C.KERNEL_EXIT[Status.STATEMENT_UNSIGNED]) == (14, 16)
    assert C.RESERVED_EXIT == {15: "DISPROVED"}
    assert batch.EXIT_ORDER == (9, 10, 16, 11, 5, 6, 7, 12, 8, 14, 2, 3, 4)
    assert (batch.batch_exit([14, 2]), batch.batch_exit([16, 11])) == (14, 16)
    with pytest.raises(ValueError):
        batch.batch_exit([15])


def test_R20_control_no_other_table_or_literal_return_uses_14_15_or_16():
    from telperion import cli
    from telperion.kernel import batch
    lits = {int(m) for m in re.findall(r"return (\d+)\b", inspect.getsource(cli))}
    assert not ({14, 15, 16} & (set(cli._PROVE_EXIT.values()) | set(cli.CHECK_EXIT.values()) | lits))
    with pytest.raises(ValueError):
        batch.batch_exit([99])


# ---------------------------------------------------------------- R-22 (Q-2): a sentence form per kind
def test_R22_the_rendered_form_of_kernel_checked_is_todays_text():
    today = status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest=D)
    assert status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest=D, provenance="rendered") == today


@pytest.mark.parametrize("case", ["conditional", "unsigned", "kc-card"])
def test_R22_a_status_and_kind_with_no_form_raises(case):
    st, prov, kw = {"conditional": (lambda: Status.CONDITIONAL, "rendered", {}),
                    "unsigned": (lambda: Status.STATEMENT_UNSIGNED, "rendered", {}),
                    "kc-card": (lambda: Status.KERNEL_CHECKED, "card", {"digest": D})}[case]
    with pytest.raises(ValueError, match="no sentence form"):
        status_line(st(), emitter="SOSEmitter", provenance=prov, **kw)


def test_R22_control_kernel_checked_words_only_in_their_two_sentences_and_all_ascii():
    for st, text in SENTENCE.items():
        assert text.isascii(), st
        if st not in (Status.KERNEL_CHECKED, Status.CERTIFICATE_EMITTED):
            assert not CLAIM.search(text), st
