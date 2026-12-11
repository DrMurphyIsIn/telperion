"""G7-8i (G7_CLOSE_NOTE v0.1 DELTA_8i fe3ab2a8, FIT by bb 779235e1; bb's ruling ca878532 on the helper's H-3 delta
482c41cb, P1 and P2): the head rule in TelperionInner.unopened and the F guard's four kinds.

P1. unopened matches on the atom's head. A constant goes through the four lines it went through before (G7-5's rule),
unchanged; a local variable falls through to the two argument loops (an atom, as before); any other head (a projection
of a structure term, or any other term) is UNOPENED. Known false alarm: a relation taken from a structure variable
(`s.r a a` for `s : Setoid A`, or a class relation off the stop list over a variable instance) reads UNREACHED.
LABEL_LIMIT names the case in its UNREACHED list, in its six copies.

P2. The F guard stops on a data definition, opaque constant, axiom or recursor the replay added; the line it prints
says "a constant" ("definition" would be wrong for an axiom). The axiom alternative is unreachable through any door
today: the replay refuses a module's axiom first (bb's words, a Python comment beside it, not in any render). The docs
paragraph says the same.

Text tests only: nothing of this text has met Lean before the spike."""
from __future__ import annotations

import re
from pathlib import Path

from telperion import cli, door_b_vacuity, islands
from telperion import vacuity_battery as vb
from telperion import vacuity_probes
from telperion.checks import negation_probe
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel import telescope as T
from telperion.kernel.sections import ProbeSection, S3Section
from telperion.missions import check_record as CR

ROOT = Path(__file__).resolve().parents[1]
SPEC = ProbeSpec("TpK", "TpK.t")
WITNESS = "⟨4, by norm_num, trivial⟩"
FOUR = ("    if c == ``True then return false\n"
        "    if !TelperionProbe.isLib (← getEnv) c then return true\n"
        "    if let some (.inductInfo i) := (← getEnv).find? c then\n"
        "      if i.ctors.length != 1 then return true\n")
UNOPENED = ("def unopened (e : Expr) : MetaM Bool := do\n"
            "  match e.getAppFn with\n"
            "  | .const c _ =>\n" + FOUR +
            "  | .fvar _ => pure ()\n"
            "  | _ => return true\n"
            "  for a in e.getAppArgs do\n"
            "    if ← propArg a then return true\n"
            "  for a in e.getAppArgs do\n"
            "    if (← TelperionProbe.dataProblem a).isSome then return true\n"
            "  return false\n")
MATCHES = "            if ci matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _ | .recInfo _ then\n"
SENTENCE = "the check would run {c}, a constant the replay added without compiled code"
AXIOM_WORDS = "unreachable through any door today: the replay refuses a module's axiom first"
ITEM = "a head that is a projection of a structure term or any other term that is not a constant or a variable"
BEFORE_ITEM = "a proposition the module itself declares, unless it is a structure or a definition, "
AFTER_ITEM = ", a variable inside the conclusion whose type Lean cannot show inhabited"
LET_E = "      let e ← mkAppOptM ``TelperionProbe.runCheck #[tgt', inst, toExpr cfg]\n"
LET_ACT = "      let act ← unsafe evalExpr (IO TelperionProbe.Outcome)\n"


def _flat(s: str) -> str:
    return " ".join(s.split())


def _tele_renders() -> dict[str, str]:
    return {"TELE callback": T.render_tele_callback("TpK.t"), "TELE section": T.render_tele_section("TpK.t", "Tele_1"),
            "composite [S3, TELE]": K.render_composite([S3Section(SPEC), T.TeleSection(SPEC)])}


def _probe_renders() -> dict[str, str]:
    return {"probe": negation_probe.render_callback("TpK.t", None),
            "probe witnessed": negation_probe.render_callback("TpK.t", WITNESS),
            "S3": vacuity_probes.render_callback("TpK.t", None),
            "S3 witnessed": vacuity_probes.render_callback("TpK.t", WITNESS),
            "composite [Probe, S3]": K.render_composite([ProbeSection(SPEC), S3Section(SPEC)]),
            "composite [S3, TELE]": K.render_composite([S3Section(SPEC), T.TeleSection(SPEC)])}


def _unopened(text: str) -> tuple[str, str]:
    """(unopened's doc comment, its definition up to the blank line), from one render."""
    i = text.index("def unopened (e : Expr)")
    doc = text[:i].rsplit("/--", 1)[1]
    return doc, text[i:].split("\n\n", 1)[0] + "\n"


# ---------------------------------------------------------------- P1
def test_unopened_matches_on_the_head_with_the_four_lines_unchanged_in_the_constant_arm():
    for name, text in _tele_renders().items():
        assert text.count("def unopened (e : Expr)") == 1, name
        assert _unopened(text)[1] == UNOPENED, name


def test_its_doc_comment_names_the_rule_and_the_known_false_alarm():
    for name, text in _tele_renders().items():
        doc = _flat(_unopened(text)[0])
        assert "a head that is neither a constant nor a local variable" in doc and "is UNOPENED" in doc, name
        assert "Known false alarm: a relation taken from a structure variable" in doc and "reads UNREACHED" in doc, name


# ---------------------------------------------------------------- P2
def test_the_guard_stops_on_four_kinds_and_its_line_says_a_constant():
    for name, text in _probe_renders().items():
        n = text.count(LET_E)
        assert n >= 1 and text.count(MATCHES) == n, name
        assert text.count(f'TelperionReplay.line s!"NEGATION UNAVAILABLE {SENTENCE}"') == n, name
        assert "a definition the replay added without compiled code" not in text, name


def test_the_guard_block_is_one_text_in_every_render():
    blocks = set()
    for text in _probe_renders().values():
        i = 0
        while (i := text.find(LET_E, i)) >= 0:
            s = i + len(LET_E)
            blocks.add(text[s:text.index(LET_ACT, s)])
            i = s
    assert len(blocks) == 1 and MATCHES in next(iter(blocks))


def test_the_axiom_arm_carries_bb_s_words_in_python_and_in_no_render():
    lines = Path(negation_probe.__file__).read_text(encoding="utf-8").splitlines()
    k = [i for i, ln in enumerate(lines) if MATCHES.strip() in ln]
    assert len(k) == 1, k
    above = lines[k[0] - 2:k[0]]                                   # the two comment lines just above the f-string
    assert all(ln.lstrip().startswith("#") for ln in above), above
    assert AXIOM_WORDS in " ".join(ln.strip().lstrip("#").strip() for ln in above), above
    assert all(AXIOM_WORDS not in t for t in [*_probe_renders().values(), *_tele_renders().values()])


# ---------------------------------------------------------------- LABEL_LIMIT and the docs
def test_label_limit_names_the_head_case_in_its_six_copies():
    for name, text in (("check_record", CR.LABEL_LIMIT), ("cli", cli._LABEL_LIMIT),
                       ("island_table_problem", islands.island_table_problem.__doc__),
                       ("label_v3", vb.label_v3.__doc__), ("label_v3_parts", vb.label_v3_parts.__doc__),
                       ("door_b_vacuity", door_b_vacuity.__doc__)):
        flat = _flat(text)
        assert flat.count(ITEM) == 1 and BEFORE_ITEM + ITEM + AFTER_ITEM in flat, name


def test_the_docs_paragraph_names_the_kinds_and_the_axiom():
    docs = _flat((ROOT / "docs" / "MISSIONS_HOWTO.md").read_text(encoding="utf-8"))
    assert ("A definition, opaque constant or recursor that the replay added has no compiled code at all, so the probe "
            "cannot test a statement over a module's own data constant of those kinds") in docs
    assert "A module's own axiom never comes this far: the replay refuses a module that declares one." in docs
    assert "A replayed definition has no compiled code at all" not in docs
