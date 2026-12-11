"""G7-7 (G7_7_NOTE v0.1 1418042f, FIT to RED by bb e800e301 with h-1, h-2): a data binder the INNER walk opens inside
the conclusion, whose type Lean cannot show inhabited, counts one UNOPENED, and the body is still walked. A Sort binder
is skipped; an instance-implicit one is asked too (an instance, or a Nonempty instance); a structure's data fields are
not asked; the outer telescope is V5's. No Lean: the text is read as text."""
from __future__ import annotations

import re

from telperion import cli
from telperion.kernel import telescope as T
from telperion.missions import check_record

SRC = T.render_tele_section("TpK.t", "Tele_1")
WORDS = "a variable inside the conclusion whose type Lean cannot show inhabited"


def _def(name: str) -> str:
    b = SRC.split("namespace TelperionInner", 1)[1].split("end TelperionInner", 1)[0]
    m = re.search(rf"(?m)^(?:partial )?def {re.escape(name)}\b", b)
    assert m, name
    return b[m.start():].split("\n\n", 1)[0]


def test_empty_data_skips_a_sort_and_asks_an_instance_then_nonempty_failing_closed():
    d = _def("emptyData")
    assert "if (← whnfR t).isSort then return false" in d
    assert "if bi.isInstImplicit then" in d and "synthInstance? t" in d
    assert "synthInstance? (← mkAppM ``Nonempty #[t])" in d and "catch _ => return true" in d


def test_walk_asks_only_for_a_non_prop_binder_counts_and_keeps_walking():
    # G7-7b: the search sits inside `if !p then`, so Lean runs it only for a non-Prop binder (a nested action in the
    # condition `!p && (← ...)` is lifted before the `if` and runs for every binder)
    w = _def("walk")
    i = w.index("    if !p then")
    want = "if (← emptyData t bi) then acc.modify fun a => { a with u := a.u + 1 }"
    assert w[i:].split("\n", 2)[1].strip() == want
    j = w.index("withLocalDecl n bi t fun x => do")
    assert i < j and "walk acc lps (b.instantiate1 x)" in w[j:]


def test_no_nested_action_under_a_short_circuit_operator_in_the_inner_text():
    """G7-7b: Lean lifts `(← e)` out of `a && (← e)` and runs it whatever `a` is; TelperionInner holds no such
    form."""
    inner = SRC.split("namespace TelperionInner", 1)[1].split("end TelperionInner", 1)[0]
    assert not re.search(r"(&&|\|\|) !?\(←", inner)


def test_fields_and_run_do_not_ask():
    assert "emptyData" not in _def("fields") and "emptyData" not in _def("run")


def test_label_limit_names_the_case():
    assert WORDS in check_record.LABEL_LIMIT and WORDS in cli._LABEL_LIMIT
