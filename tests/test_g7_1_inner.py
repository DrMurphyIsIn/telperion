"""G7-1 (G7_NOTE v0.2 d88160df, FIT for G7-1 by bb's REVIEW_G7_NOTE_v0.2 f3ba2edc; sections 2.3, 3, 4, 7): the TELE
INNER line in Python, with fakes. No Lean: the Lean text that prints INNER is G7-2, after the spike.

- parse_tele reads a five-line slice (COUNTS, FALSE, TRIV, V5, INNER) and a four-line one. Until G7-2 the live
  callers read INNER as optional, so a four-line slice is INNER NOT MEASURED (`inner` None). With
  `require_inner=True` (G7-2's live path) four lines is an ERROR.
- `TELE INNER <name> <g> <q> <u> <r> <st>`: g groups holding a Prop binder (refutation groups excluded), q their Prop
  binders (q >= g; g = 0 exactly when q = 0), u heads not opened, r refutation groups, st the FALSE status over the
  groups (NONE exactly when g = 0). `TELE INNER <name> FAILED|TIMEOUT|RUNTIME` ends the kind.
- full_columns: no inner gives today's columns unchanged. With inner:
  - u > 0: UNREACHED(<u> heads not opened);
  - n + q = 0: N/A(no hypotheses);
  - otherwise (n+q)/(n+q);
  - INNER did not finish: UNREACHED(inner reading did not finish: <st>);
  - V3FULL is VACUOUS when the outer or the inner FALSE is proved clean;
  - the inner note only when g + u + r > 0.
- UNREACHED is a registered examined form, neither n/n nor N/A, so it is not row 5's or row 5n's shape and it fails
  the island table."""
from __future__ import annotations

import pytest

from telperion import islands
from telperion.door_b_vacuity import door_b_vacuity
from telperion.kernel import telescope as T
from telperion.missions import check_record as CR

from test_k3_tele import V5_NONE, _counts, _s3, _tele, _view

SUBJ = "TpK.t"


def _inner(g, q, u, r, st, name=SUBJ):
    return f"TELE INNER {name} {g} {q} {u} {r} {st}"


# ---------------------------------------------------------------- the parser
def test_a_five_line_slice_carries_the_inner_reading():
    t = T.parse_tele(_view(_tele(2, 2, 2, 2) + [_inner(1, 2, 0, 0, "PROVED CLEAN")]), SUBJ)
    assert (t.status, t.n, t.inner) == ("COUNTS", 2, (1, 2, 0, 0, "PROVED CLEAN"))


@pytest.mark.parametrize("st", ["FAILED", "TIMEOUT", "RUNTIME"])
def test_inner_that_did_not_finish_is_its_status(st):
    t = T.parse_tele(_view(_tele(2, 2, 2, 2) + [f"TELE INNER {SUBJ} {st}"]), SUBJ)
    assert (t.status, t.inner) == ("COUNTS", st)


def test_a_four_line_slice_is_inner_not_measured_until_g7_2():
    t = T.parse_tele(_view(_tele(2, 2, 2, 2)), SUBJ)
    assert (t.status, t.inner) == ("COUNTS", None)


def test_a_four_line_slice_is_an_error_where_inner_is_required():
    t = T.parse_tele(_view(_tele(2, 2, 2, 2)), SUBJ, require_inner=True)
    assert t.status == "ERROR" and "INNER" in t.detail


@pytest.mark.parametrize("fifth,needle", [
    (_inner(0, 1, 0, 0, "NONE"), "INNER"),                      # q without a group
    (_inner(2, 1, 0, 0, "FAILED"), "INNER"),                    # fewer binders than groups
    (_inner(1, 1, 0, 0, "NONE"), "INNER"),                      # a group and no FALSE status
    (_inner(0, 0, 1, 0, "PROVED CLEAN"), "INNER"),              # a FALSE status and no group
    (f"TELE INNER {SUBJ} 1 2 0 0", "INNER"),                    # malformed
    (_inner(1, 2, 0, 0, "PROVED CLEAN", name="TpK.other"), "INNER"),
    ("TELE TRIV TpK.t NONE", "5 tagged lines"),                 # kept: a fifth line that is not INNER
], ids=["q-without-g", "q-below-g", "g-with-none", "none-with-st", "malformed", "other-name", "fifth-not-inner"])
def test_a_bad_inner_line_is_an_error(fifth, needle):
    t = T.parse_tele(_view(_tele(2, 2, 2, 2) + [fifth]), SUBJ)
    assert t.status == "ERROR" and needle in t.detail, t.detail


def test_inner_cannot_stand_alone():
    t = T.parse_tele(_view([_inner(1, 2, 0, 0, "PROVED CLEAN")]), SUBJ)
    assert t.status == "ERROR" and "cannot stand alone" in t.detail, t.detail


def test_six_lines_is_an_error():
    t = T.parse_tele(_view(_tele(2, 2, 2, 2) + [_inner(0, 0, 0, 0, "NONE")] * 2), SUBJ)
    assert t.status == "ERROR" and "6 tagged lines" in t.detail, t.detail


# ---------------------------------------------------------------- full_columns
def _tr(p, k, n, m, inner, false="FAILED"):
    return T.TeleResult("COUNTS", p, k, n, m, false, "NONE", V5_NONE, inner=inner)


def test_no_inner_and_an_atomic_inner_give_today_s_columns():
    base = T.full_columns(_counts(2, 2, 2, 2), _s3(2))
    assert T.full_columns(_tr(2, 2, 2, 2, None), _s3(2)) == base
    assert T.full_columns(_tr(2, 2, 2, 2, (0, 0, 0, 0, "NONE")), _s3(2)) == base
    assert base.inner_note == ""


@pytest.mark.parametrize("pknm,inner,outer_false,examined,v3full,note", [
    ((0, 0, 0, 0), (1, 2, 0, 0, "PROVED CLEAN"), "FAILED", "2/2", "VACUOUS", "inner: 1 group(s), 2 hypotheses"),  # K2b
    ((0, 0, 0, 0), (2, 4, 0, 0, "PROVED CLEAN"), "FAILED", "4/4", "VACUOUS", "inner: 2 group(s), 4 hypotheses"),  # G7c
    ((1, 1, 1, 1), (1, 2, 0, 0, "PROVED CLEAN"), "FAILED", "3/3", "VACUOUS", "inner: 1 group(s), 2 hypotheses"),  # G7d
    ((0, 0, 0, 0), (1, 1, 0, 0, "FAILED"), "FAILED", "1/1", "PROBE_ONLY", "inner: 1 group(s), 1 hypotheses"),  # G7e
    ((0, 0, 0, 0), (0, 0, 1, 0, "NONE"), "FAILED", "UNREACHED(1 heads not opened)", "PROBE_ONLY",
     "inner: 0 group(s), 0 hypotheses, 1 unopened"),                                                       # an Or
    ((0, 0, 0, 0), (0, 0, 0, 1, "NONE"), "FAILED", "N/A(no hypotheses)", "PROBE_ONLY",
     "inner: 0 group(s), 0 hypotheses, 1 refutation"),                                                     # a negation
    ((0, 0, 0, 0), (1, 1, 0, 0, "PROVED UNCLEAN"), "FAILED", "1/1",
     "inconclusive(False proved with unclean axioms)", "inner: 1 group(s), 1 hypotheses"),
    ((1, 1, 1, 1), (1, 1, 0, 0, "FAILED"), "PROVED CLEAN", "2/2", "VACUOUS", "inner: 1 group(s), 1 hypotheses"),
], ids=["K2b", "G7c", "G7d", "G7e-honest", "or", "negation", "unclean", "outer-vacuous-kept"])
def test_the_inner_reading_sets_examined_full_and_v3full(pknm, inner, outer_false, examined, v3full, note):
    c = T.full_columns(_tr(*pknm, inner, false=outer_false), _s3(pknm[0]))
    assert (c.examined_full, c.V3FULL, c.inner_note) == (examined, v3full, note)


@pytest.mark.parametrize("st", ["FAILED", "TIMEOUT", "RUNTIME"])
def test_an_inner_reading_that_did_not_finish_is_unreached(st):
    c = T.full_columns(_tr(2, 2, 2, 2, st), _s3(2))
    assert c.examined_full == f"UNREACHED(inner reading did not finish: {st})" and c.V3FULL == "PROBE_ONLY"


# ---------------------------------------------------------------- the label (door_b_vacuity end to end)
def _facts(inner, pknm=(0, 0, 0, 0)):
    return door_b_vacuity(theorem=SUBJ, s3=_s3(pknm[0]), tele=_tr(*pknm, inner))


def _but_inner(f: dict) -> dict:
    return {k: v for k, v in f.items() if k != "inner"}       # G7-3: the facts carry the reading itself


def test_an_atomic_inner_leaves_the_label_byte_equal():
    assert _but_inner(_facts((0, 0, 0, 0, "NONE"))) == _but_inner(_facts(None))
    assert _but_inner(_facts((0, 0, 0, 0, "NONE"), (2, 2, 2, 2))) == _but_inner(_facts(None, (2, 2, 2, 2)))
    assert (_facts((0, 0, 0, 0, "NONE"))["inner"], _facts(None)["inner"]) == ("0/0/0/0/NONE", "NOT_MEASURED")


def test_an_inner_contradiction_makes_the_label_vacuous_and_says_so():
    f = _facts((1, 2, 0, 0, "PROVED CLEAN"))
    assert f["label_kind"] == "VACUOUS" and f["examined_full"] == "2/2"
    assert "inner: 1 group(s), 2 hypotheses" in f["label_v3"]


def test_an_unopened_head_is_named_in_the_label():
    f = _facts((0, 0, 1, 0, "NONE"))
    assert f["examined_full"] == "UNREACHED(1 heads not opened)" and "1 unopened" in f["label_v3"]


# ---------------------------------------------------------------- the forms and the pass tables
#: G7-8f1 (bb u-1): each UNREACHED form beside the reading that gives it, and what the table says unregistered and
#: registered equal: one head not opened (u = 1) passes once registered; a reading that did not finish is no reading
NOT_A_READING = "the replay's INNER reading is 'TIMEOUT', not a reading"
UNREACHED_PAIRS = {"UNREACHED(1 heads not opened)": ("0/0/1/0/NONE", islands.NO_READING, None),
                   "UNREACHED(inner reading did not finish: TIMEOUT)": ("TIMEOUT", NOT_A_READING, NOT_A_READING)}


@pytest.mark.parametrize("v", ["UNREACHED(1 heads not opened)", "UNREACHED(inner reading did not finish: TIMEOUT)"])
def test_unreached_is_a_registered_form_never_row_5_or_5n_and_an_island_pass_only_when_registered(v):
    """G7-8f (bb p-2): was ..._and_never_row_5_or_5n_or_an_island_pass (rule 3); its island part now holds three
    assertions: unregistered, refused; registered and equal, passes; VACUOUS, refused even when registered equal.
    G7-8f1 (bb u-1): on consistent pairs (UNREACHED_PAIRS), as the door gives them, so the table's lock between the
    reading and examined_full holds; the TIMEOUT form's reading is TIMEOUT, refused as not a reading either way."""
    import types
    assert CR._EXAMINED_FORMS.fullmatch(v)
    k = types.SimpleNamespace(probe_verdict="WITNESSED", label_v3="kernel-checked; open: V9=UNDECLARED | UNDECLARED",
                              open_columns=("V9=UNDECLARED",), examined_full=v)
    assert not CR.is_row_5(k) and not CR.is_row_5n(k)
    from k5_check_fixtures import REFL, facts, island_entry
    inner, unregistered, registered = UNREACHED_PAIRS[v]
    e = island_entry(examined_full=v, inner=inner)
    assert islands.island_table_problem(e) == unregistered
    reg = islands.InnerReading(e["inner"], "test-reader", "a test reading", "2026-12-10", "0" * 64)
    assert islands.island_table_problem(e, reg) == registered
    vac = island_entry(vac=facts(decl=REFL, witnessed=False), inner="1/2/0/0/PROVED CLEAN")
    vreg = islands.InnerReading("1/2/0/0/PROVED CLEAN", "test-reader", "a test reading", "2026-12-10", "0" * 64)
    assert "VACUOUS" in islands.island_table_problem(vac, vreg)                # the user's "never VACUOUS"
