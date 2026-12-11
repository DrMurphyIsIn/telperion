"""G7-2: the TELE INNER kind's Lean text under R-D (G7_NOTE v0.3 179c9ea1 section 2; bb REVIEW_G7_NOTE_v0.3 ef7236ba,
with its ruling: a Prop field that a later field depends on makes the head UNOPENED). No Lean: the text is read as
text, and the live path's parse is checked on synthetic lines. The walk is the spike's R-D text
(arch/r2/g7/spike_v2/inputs/G7SpikeD.lean, measured in run_20261209T123523Z) with the changes the commit names;
the spike's numbers are the spike's, and the block re-measures them on this text."""
from __future__ import annotations

import re

import pytest

import k3_world
from telperion import cli
from telperion.checks import negation_probe
from telperion.checks.lean_replay import ReplayResult
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import telescope as T
from telperion.missions import check_record

SRC = T.render_tele_section("TpK.t", "Tele_1")
SPEC = ProbeSpec("TpK", "TpK.t")
STOP = ("LE.le", "LT.lt", "GE.ge", "GT.gt", "Eq", "HEq", "Dvd.dvd")


def _block() -> str:
    assert SRC.count("namespace TelperionInner") == 1 and SRC.count("end TelperionInner") == 1
    return SRC.split("namespace TelperionInner", 1)[1].split("end TelperionInner", 1)[0]


def _callback() -> str:
    return SRC.split("def TelperionProbe.targetStr", 1)[1]


def _def(name: str) -> str:
    """The text of `def <name>` (or `partial def`) in the INNER block, up to the next blank line."""
    b = _block()
    m = re.search(rf"(?m)^(?:partial )?def {re.escape(name)}\b", b)
    assert m, name
    return b[m.start():].split("\n\n", 1)[0]


# ---------------------------------------------------------------- R-D, pinned
def test_the_stop_list_is_pinned_in_python_and_in_the_lean_text():
    assert T.INNER_STOP_LIST == STOP and T.INNER_FUEL == 64
    lean = re.search(r"def stopList : List Name := \[([^\]]*)\]", _block()).group(1)
    assert [x.strip().removeprefix("``") for x in lean.split(",")] == list(STOP)


def test_reduce_d_is_the_spikes_rule():
    r = _def("reduceD")
    # G7-7d (bb S7): the term and whether the cap cut it
    assert "let e ← whnfR e" in r and "if e.isForall then return (e, false)" in r
    assert "if stopList.contains c || (c == ``Membership.mem && !setMembership e) then return (e, false)" in r
    assert "| some (.defnInfo _) =>" in r and "match ← unfold1 e with" in r
    assert "withTransparency .all (unfoldDefinition? e)" in _def("unfold1")
    assert "e.isAppOf ``Membership.mem" in _def("setMembership") and "t.isAppOf ``Set" in _def("setMembership")


def test_only_r_d_remains():
    b = _block()
    for gone in ("Rule", "reduceB", "openList", "Rule.C", "numIndices > 0) &&", "whnf e)"):
        assert gone not in b, gone
    assert "reduceD e " + str(T.INNER_FUEL) in b and f"walk acc info.levelParams body xs 0 {T.INNER_FUEL}" in b


def test_the_atom_rule_is_fail_closed():
    p, u = _def("propArg"), _def("unopened")
    assert "if ← isProp a then return true" in p and "if a.isFVar then return false" in p
    assert "forallTelescopeReducing ty fun _ b => return b.isProp" in p
    assert "i.ctors.length != 1 then return true" in u and "if ← propArg a then return true" in u


# ---------------------------------------------------------------- bb's ruling: a dependent Prop field is UNOPENED
def test_a_prop_field_a_later_field_depends_on_makes_the_head_unopened():
    d = _def("depPropField")
    assert "if (← isProp t) && b.hasLooseBVars then return true" in d
    w = _def("walk")
    i = w.index("if ← depPropField cty then")
    assert "acc.modify fun a => { a with u := a.u + 1 }" in w[i:i + 120]
    assert w.index("fields acc lps cty chain (fuel - 1)") > i


def test_fields_no_longer_opens_a_dependent_prop_field_as_a_local():
    f = _def("fields")
    prop = f.split("if ← isProp t then", 1)[1].split("else", 1)[0]
    assert "withLocalDecl" not in prop and "hasLooseBVars" not in prop


# ---------------------------------------------------------------- FALSE inside, the kind, the line
def test_false_is_teles_tactic_budget_and_a_checked_clean_proof():
    f = _def("falseStatus")
    assert f"`(tactic| {negation_probe.FALSE_TACTIC})" in f
    assert f"maxHeartbeats := {negation_probe.HEARTBEATS} * 1000" in f
    assert "TelperionS3.close ty xs.size tac" in f and "TelperionS3.clean axs" in f
    assert 's!"_telperion_tele_inner_{ctr}"' in f and "_g7spike" not in _block()


def test_run_restores_the_environment_and_the_message_log():
    r = _def("run")
    assert "withoutModifyingEnv" in r and "TelperionProbe.expandLocal info.type" in r
    assert "let msgs := (← getThe Core.State).messages" in r and "messages := msgs" in r and "finally" in r


def test_inner_is_the_fifth_kind_with_its_own_budget_and_prints_counts_only():
    cb = _callback()
    assert [m.group(1) for m in re.finditer(r'TelperionTele\.kind "(\w+)"', cb)] == \
        ["COUNTS", "FALSE", "TRIV", "V5", "INNER"]
    inner = cb.split('TelperionTele.kind "INNER" tgt do', 1)[1]
    assert "let (g, q, u, r, st) ← TelperionInner.run info" in inner
    assert 'TelperionReplay.line s!"TELE INNER {tgt} {g} {q} {u} {r} {st}"' in inner
    assert "TelperionReplay.line" not in _block()                      # the block prints nothing of its own


def test_the_printed_line_parses_with_g7_1s_grammar():
    line = "TELE INNER TpK.t 1 2 0 0 PROVED CLEAN"
    assert T._INNER_RE.fullmatch(line)


# ---------------------------------------------------------------- the live path requires INNER
def _view(lines):
    return ReplayResult("OK", "d", list(lines), "", ["propext"], [], "d" * 64, [["TpK", "olean", "c" * 64]], "e" * 64)


FOUR = ["TELE COUNTS TpK.t 0 0 0 1", "TELE FALSE TpK.t FAILED", "TELE TRIV TpK.t NA nohyp",
        "TELE V5 TpK.t DONE self= hyp= unknown= skipped="]


def test_the_composite_section_requires_the_inner_line():
    got = T.TeleSection(SPEC).parse(_view(FOUR))
    assert got.status == "ERROR" and "no INNER line" in got.detail
    ok = T.TeleSection(SPEC).parse(_view([*FOUR, "TELE INNER TpK.t 0 0 1 0 NONE"]))
    assert ok.status == "COUNTS" and ok.inner == (0, 0, 1, 0, "NONE")


def test_a_lone_refusal_line_still_stands_alone_on_the_live_path():
    assert T.TeleSection(SPEC).parse(_view(["TELE MISSING TpK.t"])).status == "MISSING"


# ---------------------------------------------------------------- the fakes learn INNER
def test_the_k3_world_fake_prints_an_inner_line():
    lines = k3_world.tele_lines("r1")
    assert len(lines) == 5 and lines[4] == "TELE INNER TpK_r1.main 0 0 0 0 NONE"


# ---------------------------------------------------------------- LABEL_LIMIT names what the descent does not open
@pytest.mark.parametrize("text", [check_record.LABEL_LIMIT, cli._LABEL_LIMIT], ids=["check_record", "cli"])
def test_label_limit_names_the_stop_list_and_the_residual(text):
    assert text == check_record.LABEL_LIMIT
    for head in STOP:
        assert head in text, head
    for words in ("membership outside a Set", "inside the conclusion", "UNREACHED", "an or",
                  "a subset of two sets", "a predicate or a set passed as an argument",
                  "a proof field that a later field depends on", "deeper than 64 steps",
                  "is not shown to be satisfiable", "an iff with an unsatisfiable side",
                  "The read-back is the control."):
        assert words in text, words
    assert "is not examined, for any label" not in text
