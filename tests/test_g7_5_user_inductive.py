"""G7-5 (G7_5_NOTE v0.1 095020a9, FIT to RED by bb 941adc36 with u-1): after structLike? declines a head, a head
CONSTANT that is not library (the replayed module or any untrusted import: TelperionProbe.isLib false) is UNOPENED,
whatever its kind (an inductive with an index, an opaque proposition, an axiomatised predicate); a local variable as
head stays an atom; library heads keep today's reading. LABEL_LIMIT names the case. No Lean: the text is read
as text."""
from __future__ import annotations

import re

from telperion import cli
from telperion.kernel import telescope as T
from telperion.missions import check_record

SRC = T.render_tele_section("TpK.t", "Tele_1")
WORDS = "a proposition the module itself declares, unless it is a structure or a definition"


def _def(name: str) -> str:
    b = SRC.split("namespace TelperionInner", 1)[1].split("end TelperionInner", 1)[0]
    m = re.search(rf"(?m)^(?:partial )?def {re.escape(name)}\b", b)
    assert m, name
    return b[m.start():].split("\n\n", 1)[0]


def test_a_head_constant_that_is_not_library_is_unopened():
    u = _def("unopened")
    test = "if !TelperionProbe.isLib (← getEnv) c then return true"
    assert u.count(test) == 1
    const = u.index("  | .const c _ =>\n")                     # G7-8i: the constant arm of the head match
    assert const < u.index("if c == ``True then return false") < u.index(test) < u.index("i.ctors.length != 1")


def test_a_local_variable_head_stays_an_atom():
    u = _def("unopened")
    branch = u.split("  | .const c _ =>\n", 1)[1].split("  | .fvar _ => pure ()\n", 1)[0]   # G7-8i: the arm
    assert "TelperionProbe.isLib" in branch                      # only a constant head is asked
    assert "  | .fvar _ => pure ()\n  | _ => return true\n  for a in e.getAppArgs do\n" in u   # a variable: the loops


def test_struct_like_is_still_tried_first():
    w = _def("walk")
    assert w.index("match ← structLike? e with") < w.index("if ← unopened e then")


def test_label_limit_names_the_case_in_both_copies():
    assert WORDS in check_record.LABEL_LIMIT and WORDS in cli._LABEL_LIMIT
    assert check_record.LABEL_LIMIT.index("more than one constructor") < check_record.LABEL_LIMIT.index(WORDS)
