"""G7-8e (G7_CLOSE_NOTE v0.1 section 2.6; bb b1e5ef48 (a), and 6b259c94 Q-3): the label notes the binders V5 skipped.

TELE's V5 check skips a binder that is a type or an instance argument: it does not ask whether such a binder can be
empty, so an instance whose class cannot hold (`[Fintype Nat]`, two classes that cannot hold together, an empty
subtype in brackets) is not seen there. Its line already prints the skipped positions (`skipped=0,1`), so the label
says so, in Python only: FullColumns.skipped_note, built in full_columns with `_binders`' 1-based wording, appended
by label v3 beside the V5 note and the inner note. The V5 line does not say which skipped binder is a type and which
an instance argument, so the note names them all, "types or instance arguments" (telling the two apart needs Lean
text: on the later list).

It is a NOTE: not an open column and not a count. open_columns, the label's kind, examined and examined_full are
unchanged, so island and mission rules, which read those, read the same."""
from __future__ import annotations

from dataclasses import replace

import pytest

from telperion import islands
from telperion import vacuity_battery as vb
from telperion.checks import vacuity_sections
from telperion.kernel import telescope as T
from telperion.missions import check_record as cr

WORDS = ("types or instance arguments are not checked for emptiness, so an instance argument whose class cannot hold "
         "is not seen")


def _s3(premises: int, v5: str = "V5 DONE empty= unknown= skipped="):
    return vacuity_sections.columns([f"PREMISES {premises}", "FALSE FAILED linarith failed", "NEGATION SUCCESS",
                                     "ELAB PASS", "TRIV NONE", "HEAD OK Eq", "V8 PASS", v5], False)


def _tele(p: int, k: int, n: int, m: int, v5: str, inner=None) -> T.TeleResult:
    return T.TeleResult("COUNTS", p, k, n, m, "FAILED", "NONE", v5, inner=inner)


def _row(v5: str) -> vb.Row:
    return vb.Row("t", F="NOT_REFUTED[plausible, seed=271828]", V1="PASS[text]", V2="NOT_APPLICABLE(no certificate)",
                  V3="PROBE_ONLY", V4="PROBE_ONLY", V5=v5, V8="PASS[elab]", V9="UNCONDITIONAL")


def _label(tele: T.TeleResult, s3, full=None):
    full = full or T.full_columns(tele, s3)
    x = vb.LabelV3Input(row=_row(full.V5FULL), examined=T.examined_of(tele, s3), full=full, same=None, head="Eq",
                        author=None)
    return vb.label_v3_parts(x)


# t2's shape, `(K : Type) [Field K] (x : K) : x = x`, as G7-7 measured it: V5 skipped 0,1 of 3, nothing else
T2 = (_tele(0, 0, 0, 3, "DONE self= hyp= unknown= skipped=0,1"), _s3(0, "V5 DONE empty= unknown= skipped=K;inst"))
# t's shape, `[Fintype Nat] : True`: V5 skipped 0 of 1
T1 = (_tele(0, 0, 0, 1, "DONE self= hyp= unknown= skipped=0"), _s3(0, "V5 DONE empty= unknown= skipped=inst"))


def test_full_columns_names_every_skipped_binder_one_based():
    assert T.full_columns(*T2).skipped_note == f"note: V5 skipped binders 1, 2 of 3: {WORDS}"
    assert T.full_columns(*T1).skipped_note == f"note: V5 skipped binder 1 of 1: {WORDS}"


@pytest.mark.parametrize("v5", ["DONE self= hyp= unknown= skipped=", "FAILED", "TIMEOUT", "RUNTIME"])
def test_no_note_without_a_skipped_binder_or_when_v5_did_not_finish(v5):
    assert T.full_columns(_tele(0, 0, 0, 3, v5), _s3(0)).skipped_note == ""


def test_no_note_on_a_failed_tie_or_a_non_composite_run():
    tied = T.full_columns(_tele(1, 0, 0, 3, "DONE self= hyp= unknown= skipped=0,1"), _s3(0))   # p=1, PREMISES 0
    assert tied.V3FULL.startswith("ERROR(") and tied.skipped_note == ""
    assert T.full_columns(None, _s3(0)).skipped_note == ""


def test_the_label_gains_the_note_and_nothing_else():
    """With the note and without it (the same columns, the note emptied): the label differs by the note alone, at its
    end; the open columns and the label's kind are the same."""
    for tele, s3 in (T2, T1):
        full = T.full_columns(tele, s3)
        with_note, cols = _label(tele, s3, full)
        bare, bare_cols = _label(tele, s3, replace(full, skipped_note=""))
        assert with_note == f"{bare} | {full.skipped_note}"
        assert cols == bare_cols == ["V4=PROBE_ONLY"]
        assert cr.label_kind(with_note) == cr.label_kind(bare) == "OPEN"
        assert cr.open_columns_problem(with_note, cols) == ""


def test_the_island_table_reads_the_same_with_the_note():
    tele, s3 = T2
    full = T.full_columns(tele, s3)
    for f in (full, replace(full, skipped_note="")):
        label, cols = _label(tele, s3, f)
        e = {"verdict": "PROBE_ONLY", "probe_verdict": "PROBE_ONLY", "label_v3": label, "inner": islands.INNER_NOTHING,
             "examined_full": f.examined_full, "V3FULL": f.V3FULL,   # G7-8f1: a whole entry (the table's lock)
             "open_columns": cols}
        reg = islands.InnerReading(islands.INNER_NOTHING, "test-reader", "a test reading", "2026-12-10", "0" * 64)
        assert islands.island_table_problem(e, reg) is None                     # G7-8f (bb p-2)


def test_the_note_sits_between_the_v5_note_and_the_inner_note():
    """All three notes on one label: the V5 note (by hypothesis), then this one, then INNER's."""
    tele = _tele(4, 1, 1, 4, "DONE self= hyp=2:1 unknown= skipped=0", inner=(1, 1, 0, 0, "FAILED"))
    s3 = _s3(4, "V5 DONE empty=x unknown= skipped=α")
    full = T.full_columns(tele, s3)
    assert full.V5_note and full.skipped_note and full.inner_note
    label, _cols = _label(tele, s3, full)
    tail = f" | {full.V5_note} | {full.skipped_note} | {full.inner_note}"
    assert label.endswith(tail) and label.count(full.skipped_note) == 1
