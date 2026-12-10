"""G7-8g (G7_CLOSE_NOTE v0.1 section 2.8; bb's (e) in 75c77ae8; bb 6b259c94 z-4): G7_RULE and LABEL_LIMIT's words.

G7_RULE states the user's decision plainly: every check-built mission record needs a signoff, and the INNER reading is
recorded and shown (G7-8g2, bb's ruling (A), 55ece604).
LABEL_LIMIT says what the label examines after the closing step: a relation's arguments read in depth ((b), with (c)
folded in), the residue it reads as nothing inside, and the binders V5 skips ((a), a note), with bb's z-4 clause after
"an if's condition", so UNREACHED there is not read as "suspect". Six copies, each the same words: check_record's
constant, cli's (its help texts), and the docstrings of island_table_problem, label_v3, label_v3_parts and
door_b_vacuity."""
from __future__ import annotations

import types

from telperion import cli, door_b_vacuity, islands
from telperion import vacuity_battery as vb
from telperion.missions import check_record as CR

RULE = ("every check-built mission record needs a signoff ('signoff: <who>' in the [checks] note); the INNER reading "
        "is recorded and shown")   # G7-8g2 (bb's ruling (A))
LIMIT = ("The vacuity label examines the hypotheses it reaches by unfolding the module's own definitions at the head "
         "and opening the statement's binders, and, where the INNER reading was made, inside the conclusion: it opens "
         "implications and for-alls, the fields of a one-constructor structure (a user structure, an and, an iff, an "
         "exists) and library definitions one step at a time, except the relations it reads whole (LE.le, LT.lt, "
         "GE.ge, GT.gt, Eq, HEq, Dvd.dvd, and membership outside a Set), whose arguments it reads in depth. It does "
         "not open, and reports UNREACHED: an or and any other inductive with more than one constructor, a proposition "
         "the module itself declares, unless it is a structure or a definition, a head that is a projection of a "
         "structure term or any other term that is not a constant or a variable, a variable inside the conclusion "
         "whose type Lean cannot show inhabited, a subset of two sets, a predicate or a set passed as an argument, a "
         "proposition or a predicate anywhere inside a relation's arguments (an if's condition: such a statement reads "
         "UNREACHED even when the condition can hold, so UNREACHED is not read as 'suspect'; a decide; a filter's "
         "test) or a constant of the module's own there or in its instance, a proof field that a later field depends "
         "on, more than 16 hypothesis groups, and anything deeper than 64 steps. It reads as nothing inside, and does "
         "not examine: a relation whose meaning comes from a library instance (the order on functions over an empty "
         "index, a finite subset over an empty element type, a limit along the bottom filter), a value that is junk by "
         "convention (division by zero, truncated subtraction), functions, finite sets and sums over an empty index, "
         "and a statement true for a trivial reason. It notes, and does not examine, the outer instance arguments and "
         "types that V5 skips, so an instance argument whose class cannot hold is not seen. A hypothesis group the "
         "tactic does not refute is not shown to be satisfiable, and an iff with an unsatisfiable side reads vacuous. "
         "The read-back is the control.")   # G7-8i: the head item


def _flat(s: str) -> str:
    return " ".join(s.split())


def test_g7_rule_is_bbs_plain_statement():
    assert CR.G7_RULE == RULE
    assert "not a pass rule" not in CR.G7_RULE
    assert "matched" not in CR.G7_RULE            # G7-8g2: a mission record's reading is compared with nothing


def test_label_limit_holds_the_final_words_in_its_six_copies():
    assert CR.LABEL_LIMIT == LIMIT and cli._LABEL_LIMIT == LIMIT
    for name, doc in (("island_table_problem", islands.island_table_problem.__doc__),
                      ("label_v3", vb.label_v3.__doc__), ("label_v3_parts", vb.label_v3_parts.__doc__),
                      ("door_b_vacuity", door_b_vacuity.__doc__)):
        assert _flat(doc).count(LIMIT) == 1, name


def test_label_limit_names_each_case_of_the_closing_step():
    for words in ("whose arguments it reads in depth",                                          # (b)
                  "a proposition or a predicate anywhere inside a relation's arguments",          # (b)
                  "or a constant of the module's own there or in its instance",                   # (c), in (b)
                  "a relation whose meaning comes from a library instance",                      # the residue
                  "a value that is junk by convention (division by zero, truncated subtraction)",
                  "functions, finite sets and sums over an empty index", "a statement true for a trivial reason",
                  "the outer instance arguments and types that V5 skips",                       # (a)
                  "an instance argument whose class cannot hold is not seen"):
        assert words in CR.LABEL_LIMIT, words


def test_z4_follows_an_ifs_condition():
    text = CR.LABEL_LIMIT
    i = text.index("an if's condition")
    assert i < text.index("reads UNREACHED even when the condition can hold") < text.index("a decide")
    assert "so UNREACHED is not read as 'suspect'" in text


def test_row_6_says_the_rule_then_the_limit_once():
    k = types.SimpleNamespace(note="", probe_verdict="PROBE_ONLY", label_v3="kernel-checked; open: V4=PROBE_ONLY, "
                              "V9=UNDECLARED | UNDECLARED", open_columns=("V4=PROBE_ONLY", "V9=UNDECLARED"),
                              examined_full="1/1", inner="0/0/0/0/NONE")
    msg = CR.rows_5_6(k)
    assert msg.count(RULE) == 1 and f"{RULE}. {LIMIT} (row 6)" in msg, msg
