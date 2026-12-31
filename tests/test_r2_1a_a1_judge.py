"""R2-1a a-1 (arch R2_1A_A1_NOTE v0.2 2f0f870c and v0.3; bb's reviews a9bd5bf2, 918ab631): the judge's rows for
provenance and hypotheses. RED rows, written before any code; fakes only, no Lean.

Each row imports a new name inside its own test, so a missing name fails that row alone. A `..._control` written with
today's names passes at RED; one that needs the new vocabulary fails at RED for its row's missing name (v0.3 5).

The hypothesis rows use a CARD provenance: under N-4 an R2 statement with a non-empty list is GATE_ERROR(hypotheses),
since R2's grammar yields no hypothesis (R-35)."""
from __future__ import annotations

import ast
import dataclasses
import inspect
import re

import pytest

from telperion.kernel import verdict as V
from telperion.kernel.verdict import RungFacts, RungVerdict, VacuityOutcome, judge
from telperion.trust.claims import Status
from test_k2_verdict import bad_build, builds, good

NAME = "GRH-PRIM.v1"
FP_STMT = "f" * 64                                     # good()'s statement fingerprint (test_k2_verdict)
ENV = "e" * 64                                         # good()'s replay trusted env (test_k2_verdict.ok_replay)
FULL = VacuityOutcome("FULL", "verified, non-vacuous | UNCONDITIONAL")
OPEN = VacuityOutcome("OPEN", "kernel-checked; open: V4=PROBE_ONLY | UNCONDITIONAL", "V4=PROBE_ONLY")
VAC = VacuityOutcome("VACUOUS", "VACUOUS | x", "a contradictory hypothesis")


def _P():
    from telperion.trust import provenance
    return provenance


def _rendered():
    return _P().rendered(renderer="R2", renderer_digest="d" * 64, input_sha256="a" * 64, typed_operations=0,
                         rendered_operations=0)                    # v0.5 m-1: the two counts, no derived key


def _card(fingerprint=FP_STMT, env=ENV):
    return _P().card(card_sha256="c" * 64, text_sha256="b" * 64, fingerprint=fingerprint, env_digest=env,
                     signer="role:user")                        # a-2 (bb's Q-4): D-c's one signer word


def _facts(prov=None, hyps=(), found="guards", **kw):
    return good(provenance=prov if prov is not None else _rendered(), hypotheses=tuple(hyps), found=found, **kw)


def _cond(**kw):
    """A card statement whose one registry hypothesis is declared and found."""
    return _facts(_card(), (NAME,), (NAME,), **kw)


# ---------------------------------------------------------------- R-1: STATEMENT_UNSIGNED before any build
def test_R1_an_unsigned_statement_is_STATEMENT_UNSIGNED_before_any_build_row(tmp_path):
    v = judge(_facts(_P().unsigned("proposer-written"), builds=builds(cert=bad_build())))
    assert (v.status, v.row, v.exit_code) == (Status.STATEMENT_UNSIGNED, "1u", 16)


def test_R1_control_todays_facts_read_kernel_checked():
    assert judge(good()).status is Status.KERNEL_CHECKED


# ---------------------------------------------------------------- R-2: a non-empty list never reads KERNEL_CHECKED
@pytest.mark.parametrize("vo,strict", [(None, False), (OPEN, False), (FULL, False)], ids=["241", "257", "258"])
def test_R2_a_non_empty_list_never_reads_kernel_checked_at_any_of_the_three_returns(vo, strict):
    v = judge(_cond(vacuity=vo, strict_vacuity=strict))
    assert v.status is not Status.KERNEL_CHECKED and v.status in (Status.CONDITIONAL, Status.GATE_ERROR), v


@pytest.mark.parametrize("vo,strict", [(None, False), (OPEN, False), (FULL, False)], ids=["241", "257", "258"])
def test_R2_control_todays_facts_read_kernel_checked_at_the_three_returns(vo, strict):
    assert judge(good(vacuity=vo, strict_vacuity=strict)).status is Status.KERNEL_CHECKED


# ---------------------------------------------------------------- R-3: precedence with vacuity (v0.2 2.5.2)
COND_LABEL = f"verified; non-vacuity CONDITIONAL on: {NAME}"
P7 = [  # (id, vacuity outcome, strict, status, row, stage)
    ("none", None, False, "CONDITIONAL", "14c", None),
    ("error", VacuityOutcome("ERROR", "ERROR | x"), False, "GATE_ERROR", "14e", "vacuity"),
    ("refuted", VacuityOutcome("REFUTED", "FALSE (refuted) | x"), False, "GATE_ERROR", "14f", "refuted"),
    ("inconsistent", VacuityOutcome("INCONSISTENT", "INCONSISTENT | x"), False, "GATE_ERROR", "14i", "inconsistent"),
    ("vacuous", VAC, False, "VACUOUS", "14v", None),
    ("open", OPEN, False, "CONDITIONAL", "14c", None),
    ("open-strict", OPEN, True, "CONDITIONAL", "14c", None),
    ("full", FULL, False, "GATE_ERROR", "14h", "hypotheses"),
    ("conditional-same-names", VacuityOutcome("CONDITIONAL", COND_LABEL), False, "CONDITIONAL", "14c", None),
    ("conditional-other-names", VacuityOutcome("CONDITIONAL", "verified; non-vacuity CONDITIONAL on: X.v1"), False,
     "GATE_ERROR", "14h", "hypotheses"),
]


@pytest.mark.parametrize("vo,strict,status,row,stage", [p[1:] for p in P7], ids=[p[0] for p in P7])
def test_R3_precedence_with_vacuity_for_a_statement_with_hypotheses(vo, strict, status, row, stage):
    v = judge(_cond(vacuity=vo, strict_vacuity=strict))
    assert (v.status.value, v.row) == (status, row), v
    if stage is not None:
        assert v.stage == stage, v


TODAY = [("none", None, False, Status.KERNEL_CHECKED), ("vacuous", VAC, False, Status.VACUOUS),
         ("open", OPEN, False, Status.KERNEL_CHECKED), ("open-strict", OPEN, True, Status.VACUITY_OPEN),
         ("full", FULL, False, Status.KERNEL_CHECKED)]


@pytest.mark.parametrize("vo,strict,status", [t[1:] for t in TODAY], ids=[t[0] for t in TODAY])
def test_R3_control_the_same_outcomes_with_no_hypothesis_read_as_today(vo, strict, status):
    assert judge(good(vacuity=vo, strict_vacuity=strict)).status is status


# ---------------------------------------------------------------- R-4: declared and found (p-2)
@pytest.mark.parametrize("case", ["declared-empty-found-binder", "declared-and-found-differ", "card-not-read"])
def test_R4_declared_and_found_disagree_or_not_read_is_gate_error_hypotheses(case):
    f = {"declared-empty-found-binder": lambda: _facts(_card(), (), (NAME,)),
         "declared-and-found-differ": lambda: _facts(_card(), ("A.v1",), ("B.v1",)),
         "card-not-read": lambda: _facts(_card(), (), "not read")}[case]()
    v = judge(f)
    assert (v.status, v.row, v.stage) == (Status.GATE_ERROR, "14h", "hypotheses"), v


def test_R4_control_a_card_found_with_its_guards_only_reads_kernel_checked():
    assert judge(_facts(_card(), (), "guards")).status is Status.KERNEL_CHECKED


# ---------------------------------------------------------------- R-8: a card binds the STATEMENT (p-3)
@pytest.mark.parametrize("fp,env", [("0" * 64, ENV), (FP_STMT, "0" * 64)], ids=["fingerprint", "env"])
def test_R8_a_card_whose_fingerprint_or_env_is_not_the_runs_is_never_an_answer(fp, env):
    v = judge(_facts(_card(fp, env)))
    assert (v.status, v.row, v.stage) == (Status.GATE_ERROR, "13p", "provenance"), v


def test_R8_control_the_cards_own_statement_is_accepted():
    assert judge(_facts(_card())).status is Status.KERNEL_CHECKED


# ---------------------------------------------------------------- R-26: the CONDITIONAL label (Q-3)
def test_R26_a_conditional_label_prints_its_weakness():
    v = judge(_cond())
    assert v.label.startswith("CONDITIONAL; joint satisfiability not shown; no refutation attempt run"), v.label


def test_R26_control_todays_unexamined_label():
    assert judge(good()).label == "KERNEL_CHECKED; vacuity not examined"      # main's label since 502403a (row 85)


# ---------------------------------------------------------------- R-27: one exit for the unconditional status (p-6)
def _direct_kc_returns(src: str) -> list[str]:
    return [ln for ln in src.splitlines() if "Status.KERNEL_CHECKED" in ln and "_unconditional(" not in ln]


def test_R27_every_kernel_checked_return_of_the_judge_goes_through_unconditional():
    src = inspect.getsource(V.judge)
    assert "_unconditional(" in src and _direct_kc_returns(src) == [], _direct_kc_returns(src)


def test_R27_control_the_check_finds_a_planted_direct_return():
    assert _direct_kc_returns('    return v("14", Status.KERNEL_CHECKED, "checked", "")') != []


# ---------------------------------------------------------------- R-28: the status-identity sites (v0.2 1.6)
def test_R28_rung_verdict_of_a_conditional():
    v = RungVerdict(Status.CONDITIONAL, "14c", "conditional", NAME, "SOSEmitter", True, ("propext",))
    assert (v.exit_code, v.telperion_bug) == (14, False)


def test_R28_pipeline_and_batch_sites():
    from telperion.kernel import batch, pipeline
    c = RungVerdict(Status.CONDITIONAL, "14c", "conditional", NAME, "SOSEmitter", True, ("propext",))
    u = RungVerdict(Status.STATEMENT_UNSIGNED, "1u", "statement", "why", "")
    assert Status.CONDITIONAL in pipeline._FINAL and Status.CONDITIONAL in pipeline._SHOWN
    assert Status.STATEMENT_UNSIGNED not in pipeline._SHOWN
    assert not ({Status.CONDITIONAL, Status.STATEMENT_UNSIGNED} & set(V.LEDGER_STATUSES))
    assert batch.passes(c, {}, None) is False and batch.passes(u, {}, None) is False


def test_R28_control_the_same_sites_on_kernel_checked_as_today():
    from telperion.kernel import batch, pipeline
    k = judge(good())
    assert Status.KERNEL_CHECKED in pipeline._FINAL and Status.KERNEL_CHECKED in pipeline._SHOWN
    assert batch.passes(k, {}, None) is True


# ---------------------------------------------------------------- R-29 (h-1): no default that grants
def test_R29_facts_with_no_provenance_are_statement_unsigned():
    v = judge(dataclasses.replace(good(), provenance=None, found=None))
    assert (v.status, v.row) == (Status.STATEMENT_UNSIGNED, "1u"), v


def test_R29_facts_with_provenance_and_no_found_are_gate_error_hypotheses():
    v = judge(dataclasses.replace(_facts(), found=None))
    assert (v.status, v.row, v.stage) == (Status.GATE_ERROR, "14h", "hypotheses"), v


def test_R29_the_new_fields_default_to_values_that_do_not_grant():
    d = {f.name: f.default for f in dataclasses.fields(RungFacts)}
    assert (d.get("provenance", "MISSING"), d.get("found", "MISSING"), d.get("hypotheses", "MISSING")) == \
        (None, None, ())


def test_R29_control_both_stated_reads_kernel_checked():
    assert judge(_facts()).status is Status.KERNEL_CHECKED


# ---------------------------------------------------------------- R-35 (N-4): the author's declared field
def test_R35_an_author_declared_unconditional_with_a_non_empty_list_is_gate_error():
    v = judge(_facts(_rendered(), (NAME,), (NAME,)))
    assert (v.status, v.row, v.stage) == (Status.GATE_ERROR, "14h", "hypotheses"), v


def test_R35_the_declared_field_equals_the_value_derived_from_no_hypothesis():
    from telperion.statement_authors import STATEMENT_AUTHORS
    assert STATEMENT_AUTHORS["R2"].v9 == _P().v9_of(())
    assert _P().v9_of((NAME, "X.v1")) == f"CONDITIONAL({NAME}, X.v1)"


def test_R35_control_the_declared_field_is_kept():
    from telperion.statement_authors import STATEMENT_AUTHORS
    assert STATEMENT_AUTHORS["R2"].v9 == "UNCONDITIONAL"


# ---------------------------------------------------------------- the GATE_STAGES the new rows use
def test_R3_R4_the_two_new_gate_stages():
    from telperion.trust.claims import GATE_STAGES
    assert {"hypotheses", "provenance"} <= set(GATE_STAGES) and "CONDITIONAL" in V.VACUITY_KINDS


def test_dependent_count_the_judge_tests_build_their_facts_through_one_builder():
    """h-1's count, by reading the test tree at this commit: the files that call the judge on hand-built facts, and
    the one builder they share. Printed for the RED console; passes today and after."""
    import pathlib
    tests = pathlib.Path(__file__).parent
    hits = {p.name: n for p in sorted(tests.glob("test_*.py"))
            if not p.name.startswith("test_r2_1a_a1_") and (n := kernel_judge_calls(p.read_text()))}
    print("judge( calls per test file:", hits)
    assert set(hits) == {"test_k2_10.py", "test_k2_9d.py", "test_k2_pipeline_prove.py", "test_k2_verdict.py",
                         "test_k3_kernel_vacuity.py", "test_standard.py"}, hits


def kernel_judge_calls(text: str) -> int:
    """S1A1 (bb's ruling on the C STOP, item 5): the calls of telperion.kernel.verdict.judge in `text`. Such a call is
    by the name a from-import of it binds (its as-name too), through the module (an alias that `from telperion.kernel
    import verdict` or `import telperion.kernel.verdict` binds), or by the full path. A local helper named `judge`, or
    any `*_judge`, is not one."""
    tree = ast.parse(text)
    names, mods = set(), set()
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module == "telperion.kernel.verdict":
            names |= {a.asname or a.name for a in n.names if a.name == "judge"}
        elif isinstance(n, ast.ImportFrom) and n.module == "telperion.kernel":
            mods |= {a.asname or a.name for a in n.names if a.name == "verdict"}
        elif isinstance(n, ast.Import):
            mods |= {a.asname or a.name for a in n.names if a.name == "telperion.kernel.verdict"}

    def dotted(e) -> str:
        if isinstance(e, ast.Attribute):
            return dotted(e.value) + "." + e.attr
        return e.id if isinstance(e, ast.Name) else ""

    return sum(1 for n in ast.walk(tree) if isinstance(n, ast.Call) and (
        (isinstance(n.func, ast.Name) and n.func.id in names)
        or (isinstance(n.func, ast.Attribute) and n.func.attr == "judge" and dotted(n.func.value) in mods)))


def test_dependent_count_control_a_kernel_judge_call_is_matched():
    """(a): a planted caller of the kernel judge, by a from-import and by the module path, is counted."""
    by_name = "from telperion.kernel.verdict import judge\n\n\ndef test_x():\n    judge(1)\n"
    by_alias = "from telperion.kernel import verdict as V\n\n\ndef test_y():\n    V.judge(1)\n"
    by_path = "import telperion.kernel.verdict\n\n\ndef test_z():\n    telperion.kernel.verdict.judge(1)\n"
    assert [kernel_judge_calls(t) for t in (by_name, by_alias, by_path)] == [1, 1, 1]


def test_dependent_count_control_a_local_judge_helper_is_not_matched():
    """(b): a planted local helper named `judge`, an `H.c14_judge(` and a `*_judge(` call are not counted."""
    helper = ("import ek2_helpers as H\n\n\ndef test_a():\n    def judge(row):\n        return H.c14_judge(row)\n\n"
              "    judge(1)\n    H.c14_judge(2)\n    my_judge(3)\n")
    assert kernel_judge_calls(helper) == 0
