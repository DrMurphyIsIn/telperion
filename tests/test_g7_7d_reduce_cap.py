"""G7-7d, S7 (G7_7b_7c_NOTE v0.1 3494ffeb part 2; bb e27af3cd, 110d815c): R-D's own cap. reduceD returns the term
and whether its fuel ran out with one more unfold due; the walk counts such a term one UNOPENED (a silent cap is the
fail-open form of a bound), after the pending group's FALSE attempt, and examines it no further. No fixture is known to
reach the cap alone, so these tests read the rendered text: they check the words; only Lean shows what runs."""
from __future__ import annotations

import re

from telperion.kernel import telescope as T

SRC = T.render_tele_section("TpK.t", "Tele_1")
INNER = SRC.split("namespace TelperionInner", 1)[1].split("end TelperionInner", 1)[0]


def _def(name: str) -> str:
    m = re.search(rf"(?m)^(?:partial )?def {re.escape(name)}\b", INNER)
    assert m, name
    return INNER[m.start():].split("\n\n", 1)[0]


def _code(block: str) -> list[str]:
    return [x.split(" --", 1)[0].rstrip() for x in block.splitlines() if x.strip()]


def test_reduce_d_returns_the_term_and_whether_the_cap_cut_it():
    r = _code(_def("reduceD"))
    assert r[0] == "partial def reduceD (e : Expr) (fuel : Nat) : MetaM (Expr × Bool) := do"
    assert "  if e.isForall then return (e, false)" in r
    i = r.index("    | some (.defnInfo _) =>")
    assert r[i + 1:i + 3] == ["      if fuel == 0 then return (e, true)", "      match ← unfold1 e with"]
    assert "if fuel == 0 || e.isForall then return e" not in "\n".join(r)
    for x in r:
        if "return" in x and "return (e, true)" not in x:
            assert x.endswith("return (e, false)") or "reduceD e' (fuel - 1)" in x, x


def test_walk_counts_a_cut_term_after_the_group_and_examines_it_no_further():
    w = _code(_def("walk"))
    assert f"  let (e, cut) ← reduceD e {T.INNER_FUEL}" in w
    i = w.index("    note acc grp (← falseStatus lps chain ctr)")
    j = w.index("  if cut then")
    k = w.index("  match ← structLike? e with")
    assert i < j < k
    assert w[j + 1:j + 3] == ["    acc.modify fun a => { a with u := a.u + 1 }", "    return"]
