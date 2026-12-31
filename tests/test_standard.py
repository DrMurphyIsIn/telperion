"""Plan v1.2 (b), the standard v0 (STDV0_SHEET v0.1, FIT 4350249e; its RED expectation v0.2 with addendum 1, FIT
58db76ad): the clause-row rows and the conformance v0. No Lean.

src/telperion/trust/standard.py holds the tables, and docs/STANDARD.md is generated from them. These rows hold:
- every row id of kernel/verdict.py's docstring table in exactly one place (a clause, NO_VERDICT or PASS);
- each clause to a judge row and a red row, or a part named in NOT_ENFORCED;
- each named function to the code, and each limit to its source;
- the doc to render().
R-1 to R-22 run the red rows through their doors. Each states its own expected outcome literally (bb's g-1). The
facts come from the builders of the tests that pin each row today (bb's Q-1); no expectation is imported."""
from __future__ import annotations

import dataclasses
import importlib
import re
from pathlib import Path

import pytest

import telperion.trust.standard as S                    # the module this item adds
from a2_registry_fixtures import pin_to, two_entry_registry
from telperion.checks.lean_replay import ReplayResult
from telperion.kernel.sections import TieResult
from telperion.kernel.verdict import VacuityOutcome, judge
from telperion.trust import trust_doc
from test_k0a_honesty import CLAIM
from test_k2_verdict import audit, bad_build, builds, good, ok_replay
from test_r2_1a_a1_judge import FULL, NAME, _card, _cond, _facts, _rendered
from test_r2_1a_a1_object import _v1
from test_r2_1a_a2_registry import _resolve_case
from test_r2_1a_a2_words import _card_fields, _cond_obj

ROOT = Path(__file__).resolve().parents[1]
VERDICT = ROOT / "src" / "telperion" / "kernel" / "verdict.py"
DOC = ROOT / "docs" / "STANDARD.md"
FLOOR = 29                                              # the table's ids at main eedc87b2 (bb's f-1)
_ID = re.compile(r"^\| ([0-9][0-9a-z]*) \|", re.MULTILINE)


def table_ids(text: str) -> list[str]:
    """The row ids of kernel/verdict.py's docstring table: its lines of the form `| <id> |`."""
    return _ID.findall(text)


def placed(clauses, no_verdict, passing) -> list[str]:
    return [r for c in clauses for r in c.rows] + list(no_verdict) + list(passing)


def placement_problems(ids, where) -> list[str]:
    out = [f"{r} placed {where.count(r)} times" for r in sorted(set(where)) if where.count(r) != 1]
    out += [f"{r}: in the table, placed nowhere" for r in ids if r not in where]
    out += [f"{r}: placed, not in the table" for r in sorted(set(where) - set(ids))]
    return out


def clause_problems(clauses, not_enforced, red_rows) -> list[str]:
    excused = {clause for clause, _why in not_enforced.values()}
    out = []
    for c in clauses:
        if not c.rows and c.id not in excused:
            out.append(f"{c.id}: no judge row")
        if not any(clause == c.id for clause, _doors, _row in red_rows.values()):
            out.append(f"{c.id}: no red row")
    return out


def red_problems(red_rows, clauses, doors, ids) -> list[str]:
    known = {c.id for c in clauses}
    out = []
    for rid, (clause, row_doors, row) in red_rows.items():
        if clause not in known:
            out.append(f"{rid}: no clause {clause}")
        out += [f"{rid}: no door {d}" for d in row_doors if d not in doors]
        if not row_doors:
            out.append(f"{rid}: no door")
        if row is not None and row not in ids:
            out.append(f"{rid}: no judge row {row}")
    return out


def site_problems(sites) -> list[str]:
    out = []
    for s in sites:
        mod, _, name = s.partition(":")
        try:
            m = importlib.import_module(f"telperion.{mod}")
        except ImportError:
            out.append(f"{s}: no module")
            continue
        if not hasattr(m, name):
            out.append(f"{s}: no {name}")
    return out


def _ids() -> list[str]:
    return table_ids(VERDICT.read_text(encoding="utf-8"))


# ---------------------------------------------------------------- (a) render()
def test_a_render_is_deterministic():
    assert S.render() == S.render()


def test_a_render_holds_every_entry():
    text = S.render()
    for c in S.CLAUSES:
        assert c.id in text and c.sentence in text, c.id
        assert all(f"`{r}`" in text for r in c.rows), c.id
        assert all(f"`{s}`" in text for s in c.sites), c.id
    for name, (_clause, why) in S.NOT_ENFORCED.items():
        assert name in text and why in text, name
    for row, why in {**S.NO_VERDICT, **S.PASS}.items():
        assert f"`{row}`" in text and why in text, row
    assert all(rid in text for rid in S.RED_ROWS)


def test_a_render_holds_no_unbounded_word():
    """trust_doc's B-2 rule, imported (bb's g-3): no line holds the word unless negated."""
    bad = [ln for ln in S.render().splitlines()
           if any(not trust_doc._NOT_BEFORE.search(ln[:m.start()]) for m in trust_doc._WORD.finditer(ln))]
    assert bad == []


def test_a_render_holds_no_claim_form():
    assert [ln for ln in S.render().splitlines() if CLAIM.search(ln)] == []


def test_a_docs_standard_is_render():
    assert DOC.read_text(encoding="utf-8") == S.render(), f"regenerate: {S.REGENERATE}"


# ---------------------------------------------------------------- (b) every clause has a judge row and a red row
def test_b_every_clause_has_a_judge_row_and_a_red_row_or_is_named():
    assert clause_problems(S.CLAUSES, S.NOT_ENFORCED, S.RED_ROWS) == []


def test_b_control_a_clause_with_no_row_and_no_name_fails():
    c = dataclasses.replace(S.CLAUSES[0], rows=())
    assert clause_problems((c,), {}, {}) == [f"{c.id}: no judge row", f"{c.id}: no red row"]


# ---------------------------------------------------------------- (c) every judge row placed exactly once (f-1)
def test_c_every_judge_row_is_placed_exactly_once():
    assert placement_problems(_ids(), placed(S.CLAUSES, S.NO_VERDICT, S.PASS)) == []


def test_c_floor_the_table_reads_at_least_29_ids():
    assert len(_ids()) >= FLOOR


def test_c_control_one_more_id_in_the_table_fails():
    text = VERDICT.read_text(encoding="utf-8") + "\n| 14z | a planted row | GATE_ERROR | 11 |\n"
    assert placement_problems(table_ids(text), placed(S.CLAUSES, S.NO_VERDICT, S.PASS)) == \
        ["14z: in the table, placed nowhere"]


def test_c_control_one_row_cut_fails_the_floor_and_the_equality():
    text = VERDICT.read_text(encoding="utf-8")
    m = re.search(r"^\| 14r \|.*\n", text, re.MULTILINE)
    ids = table_ids(text[:m.start()] + text[m.end():])
    assert len(ids) < FLOOR
    assert placement_problems(ids, placed(S.CLAUSES, S.NO_VERDICT, S.PASS)) == ["14r: placed, not in the table"]


# ---------------------------------------------------------------- (d) every red row names a clause and a door
def test_d_every_red_row_names_a_clause_a_door_and_a_judge_row_that_exist():
    assert red_problems(S.RED_ROWS, S.CLAUSES, S.DOORS, _ids()) == []


def test_d_control_an_unknown_clause_door_and_row_fail():
    assert red_problems({"R-0": ("C9", ("oracle",), "99")}, S.CLAUSES, S.DOORS, _ids()) == \
        ["R-0: no clause C9", "R-0: no door oracle", "R-0: no judge row 99"]


# ---------------------------------------------------------------- (e) every site resolves
def test_e_every_site_resolves():
    assert site_problems([s for c in S.CLAUSES for s in c.sites]) == []


def test_e_control_a_misspelt_site_fails():
    assert site_problems(["kernel.verdict:judgee"]) == ["kernel.verdict:judgee: no judgee"]


# ---------------------------------------------------------------- (f) the limits, with their sources
def test_f_every_limit_renders_with_its_source():
    text = S.render()
    assert len(S.LIMITS) == 6
    assert {source for _lid, _words, source in S.LIMITS} == {"plan v1.2 (b)", "plan v1.1 section 4"}
    for lid, words, source in S.LIMITS:
        assert f"| {lid} | {words} | {source} |" in text, lid


# ---------------------------------------------------------------- R-1 to R-22: the conformance v0
def _vo(kind: str) -> VacuityOutcome:
    return VacuityOutcome(kind, f"{kind} label", "d")


def _judge(facts) -> tuple:
    v = judge(facts)
    return ("judge", v.status.value, v.row, v.exit_code)


def _raises(fn) -> str:
    try:
        fn()
    except Exception as exc:                            # the door's refusal, by its class name
        return type(exc).__name__
    return "taken"


def _r2(tmp_path, monkeypatch):
    from telperion.trust import provenance
    return _judge(_facts(provenance.unsigned("proposer-written"), builds=builds(cert=bad_build())))


def _r18(tmp_path, monkeypatch):
    from telperion.kernel import prove_json
    return ("reader", _raises(lambda: prove_json.read_prove_json(_v1())))


def _r19(tmp_path, monkeypatch):
    from telperion.kernel import prove_json
    from telperion.trust import provenance
    from test_r2_1a_a1_object import _p4
    return ("card", _raises(lambda: provenance.card(**_card_fields("role:bb"))),
            "reader", _raises(lambda: prove_json.read_prove_json(_p4(prov={"kind": "card",
                                                                           **_card_fields("role:bb")}))))


def _r20(tmp_path, monkeypatch):
    from telperion.trust import provenance
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root, soft=True)
    return ("conditional_record", provenance.conditional_record_ok(_cond_obj(root, name="TEST-NOPE.v1")))


def _r21(tmp_path, monkeypatch):
    from telperion.trust import registry
    names, env = _resolve_case(tmp_path, monkeypatch, "unsigned")
    return ("resolve", _raises(lambda: registry.resolve(names, env)))


def _r22(tmp_path, monkeypatch):
    from telperion.trust import registry
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root)
    (root / "one-more-file.txt").write_text("x\n", encoding="utf-8")
    return ("load_registry", _raises(registry.load_registry))


# (the door's observation, the expected outcome written out): each expectation is a literal (g-1)
RED = {
    "R-1": (lambda t, m: _judge(good(input_refused="--namespace with --kernel")),
            ("judge", "INPUT_REFUSED", "1", 10)),
    "R-2": (_r2, ("judge", "STATEMENT_UNSIGNED", "1u", 16)),
    "R-3": (lambda t, m: _judge(_facts(_card("0" * 64))), ("judge", "GATE_ERROR", "13p", 11)),
    "R-4": (lambda t, m: _judge(_facts(_card(), ("A.v1",), ("B.v1",))), ("judge", "GATE_ERROR", "14h", 11)),
    "R-5": (lambda t, m: _judge(_cond()), ("judge", "CONDITIONAL", "14c", 14)),
    "R-6": (lambda t, m: _judge(_facts(_rendered(), (NAME,), (NAME,))), ("judge", "GATE_ERROR", "14h", 11)),
    "R-7": (lambda t, m: _judge(good(audit=audit(main_axioms=("propext", "sorryAx")),
                                     replay=ok_replay(("propext", "sorryAx")))),
            ("judge", "AXIOMS_UNCLEAN", "11", 7)),
    "R-8": (lambda t, m: _judge(good(replay=ok_replay(("propext", "sorryAx")))),
            ("judge", "AXIOMS_UNCLEAN", "11b", 7)),
    "R-9": (lambda t, m: _judge(good(tie=TieResult("MISMATCH", "main is not a theorem"))),
            ("judge", "GATE_ERROR", "10", 11)),
    "R-10": (lambda t, m: _judge(good(builds=builds(tie=bad_build()))), ("judge", "NOT_TIED", "6", 6)),
    "R-11": (lambda t, m: _judge(good(builds=builds(cert=bad_build()))), ("judge", "KERNEL_REJECTED", "5", 5)),
    "R-12": (lambda t, m: _judge(good(replay=ReplayResult("FAILED", "the untrusted module declares the axiom X; "
                                                                   "refusing"))),
             ("judge", "KERNEL_REJECTED", "8", 5)),
    "R-13": (lambda t, m: _judge(good(vacuity=_vo("VACUOUS"))), ("judge", "VACUOUS", "14v", 12)),
    "R-14": (lambda t, m: _judge(good(vacuity=_vo("REFUTED"))), ("judge", "GATE_ERROR", "14f", 11)),
    "R-15": (lambda t, m: _judge(good(vacuity=_vo("INCONSISTENT"))), ("judge", "GATE_ERROR", "14i", 11)),
    "R-16": (lambda t, m: _judge(good(vacuity=_vo("OPEN"), strict_vacuity=True)),
             ("judge", "VACUITY_OPEN", "14o", 8)),
    "R-17": (lambda t, m: _judge(_cond(vacuity=FULL)), ("judge", "GATE_ERROR", "14h", 11)),
    "R-18": (_r18, ("reader", "ProveJsonRefused")),
    "R-19": (_r19, ("card", "ValueError", "reader", "ProveJsonRefused")),
    "R-20": (_r20, ("conditional_record", False)),
    "R-21": (_r21, ("resolve", "RegistryRefused")),
    "R-22": (_r22, ("load_registry", "RegistryRefused")),
}


@pytest.mark.parametrize("rid", list(RED))
def test_red_row(rid, tmp_path, monkeypatch):
    observe, expected = RED[rid]
    assert observe(tmp_path, monkeypatch) == expected, rid
    clause, row_doors, row = S.RED_ROWS[rid]
    assert row_doors and expected[0] == row_doors[0], (rid, row_doors)
    if expected[0] == "judge":
        assert row == expected[2], (rid, row)
