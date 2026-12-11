"""G7-8c (G7_CLOSE_NOTE v0.1 section 2.3 and its DELTA_8c; bb's rulings 94263bfc and 786af59b): the F guard.

The negation probe's NEGATION check builds a test of the statement, `e := TelperionProbe.runCheck tgt' inst cfg`, and
`unsafe evalExpr` compiles and runs it. A replayed definition has no compiled code (the replay adds each constant with
addDeclCore only), and compiling a test that calls one made Lean's compiler panic (the G7-7 run's n8: twenty panic
lines, then a failed IR check). So after `e` is built and before evalExpr, a constant of `e` that is not library
(TelperionProbe.isLib), is not runCheck itself, and is a definition, opaque constant, axiom or recursor (G7-8i, bb
ca878532 P2) whose type is neither a proposition nor a type former stops the check. It prints `NEGATION UNAVAILABLE
the check would run <c>, a constant the replay added without compiled code` and returns, so Lean's compiler is not
asked. That line reads as n8's failed
compile read: PROBE_ONLY with a note in the probe, `inconclusive(not evaluable on replay: ...)` in S3's F. No Python
reading changes, and S3 inherits the guard (its PATCHES do not touch these lines).

runCheck, the head of `e`, is the one constant of the callback's own that `e` holds (the delta, section 3, by
reading). The guard excludes exactly it, by the double-backtick name the `let e` line uses (bb 786af59b; the note's
single-backtick prefix is not resolved by Lean). Lean resolves a double-backtick name in the current namespace first,
then in each enclosing one. So it names the root TelperionProbe.runCheck in a plain callback; inside a composite
section, whose helpers all sit in `namespace TelperionK.<ns>`, it names that section's own
TelperionK.<ns>.TelperionProbe.runCheck. The guard and the `let e` line sit in one definition, so their two names
resolve alike.

Text tests only. What Lean does with it is the closing run's to show (REGISTERED, 94263bfc condition 3): n8's F reads
the sentence and its outputs hold no panic line; every other subject's NEGATION line equals the G7-7 run's saved one.
By reading the pinned toolchain, the guard fires, on the inconclusive side, for a module's own data definition (a
data projection function is one in Lean, mkProjections, and so are casesOn, recOn, noConfusion and matchers), opaque
constant and data recursor (G7-8i). It would fire for a module's own axiom, which is unreachable through any door
today: the replay refuses a module's axiom first. It does not fire for a module's own constructors (the spike
measures them), inductive types or theorems, for a recursor into Prop only (a proof, which the compiler erases), or
for a primitive projection node."""
from __future__ import annotations

import re

from telperion import vacuity_probes
from telperion.checks import negation_probe, vacuity_sections
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel.sections import ProbeSection, S3Section

RUNCHECK = "``TelperionProbe.runCheck"
LET_E = f"      let e ← mkAppOptM {RUNCHECK} #[tgt', inst, toExpr cfg]\n"
LET_ACT = "      let act ← unsafe evalExpr (IO TelperionProbe.Outcome)\n"
SENTENCE = "the check would run {c}, a constant the replay added without compiled code"   # G7-8i (bb P2)
GUARD = (
    "      let env ← getEnv\n"
    "      let mut stuck : Option Name := none\n"
    "      for c in e.getUsedConstants do\n"
    f"        if stuck.isNone && !TelperionProbe.isLib env c && c != {RUNCHECK} then\n"
    "          if let some ci := env.find? c then\n"
    "            if ci matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _ | .recInfo _ then\n"      # G7-8i
    "              let p ← isProp ci.type\n"
    "              let tf ← isTypeFormerType ci.type\n"
    "              if !p && !tf then stuck := some c\n"
    "      if let some c := stuck then\n"
    f'        TelperionReplay.line s!"NEGATION UNAVAILABLE {SENTENCE}"\n'
    "        return\n"
)
WITNESS = "⟨4, by norm_num, trivial⟩"
#: a TelperionProbe name with ONE backtick: a literal Lean does not resolve
_ONE_TICK = re.compile(r"(?<!`)`TelperionProbe\b")


def _renders() -> dict[str, str]:
    return {"probe": negation_probe.render_callback("TpK.t", None),
            "probe witnessed": negation_probe.render_callback("TpK.t", WITNESS),
            "S3": vacuity_probes.render_callback("TpK.t", None),
            "S3 witnessed": vacuity_probes.render_callback("TpK.t", WITNESS)}


def _composite() -> str:
    spec = ProbeSpec("TpK", "TpK.t")
    return K.render_composite([ProbeSection(spec), S3Section(spec)])


def _block(text: str) -> list[str]:
    """The lines between the text's one `let e` line and its `let act ← unsafe evalExpr` line."""
    assert text.count(LET_E) == 1 and text.count(LET_ACT) == 1
    i = text.index(LET_E) + len(LET_E)
    return text[i:text.index(LET_ACT, i)].splitlines()


def _exclusion(block: list[str]) -> str:
    cond = [ln for ln in block if ln.lstrip().startswith("if stuck.isNone ")]
    assert len(cond) == 1
    return cond[0]


def test_the_guard_sits_between_the_test_and_its_compile():
    for name, text in _renders().items():
        assert _block(text) == GUARD.splitlines(), name


def test_it_excludes_only_runcheck_by_the_let_e_lines_resolved_name():
    for name, text in _renders().items():
        cond = _exclusion(_block(text))
        assert "!TelperionProbe.isLib env c" in cond, name
        assert cond.endswith(f" && c != {RUNCHECK} then"), name
        assert not _ONE_TICK.search("\n".join(_block(text))), name
        # the plain callback: runCheck is defined once, at the root TelperionProbe namespace
        assert text.count("\nnamespace TelperionProbe\n") + text.startswith("namespace TelperionProbe\n") == 1, name
        assert text.count("\ndef runCheck ") == 1 and "namespace TelperionK" not in text, name


def test_in_a_composite_each_section_excludes_its_own_runcheck():
    """Each section's body (its `namespace TelperionK.<ns>` ... `end`) defines one TelperionProbe namespace with one
    runCheck, and holds its one `def run` with the `let e` line, the guard and the evalExpr line in a row. Lean
    resolves the guard's double-backtick name innermost first, so in each section it is that section's runCheck. This
    asserts the structure, not Lean's resolution, which is by reading (the delta, section 2.1)."""
    text = _composite()
    sections = re.findall(r"^namespace (TelperionK\.\w+)\n(.*?)^end \1\n", text, re.M | re.S)
    assert [ns for ns, _ in sections] == ["TelperionK.Probe0", "TelperionK.S3_1"]
    outside = re.sub(r"^namespace (TelperionK\.\w+)\n.*?^end \1\n", "", text, flags=re.M | re.S)
    assert "def runCheck" not in outside and "namespace TelperionProbe" not in outside
    for ns, body in sections:
        assert body.count("\nnamespace TelperionProbe\n") == 1 and body.count("\ndef runCheck ") == 1, ns
        assert body.count("\ndef run ") + body.count("\ndef run:") == 1, ns
        assert body.count(LET_E + GUARD + LET_ACT) == 1, ns
        block = _block(body)
        assert _exclusion(block).endswith(f" && c != {RUNCHECK} then"), ns
        assert not _ONE_TICK.search("\n".join(block)), ns


def test_only_a_data_definition_opaque_axiom_or_recursor_stops_it():                       # G7-8i (bb Q-3)
    """Each action in its own statement (bb 94263bfc condition 2: no action inside a boolean operand)."""
    for name, text in _renders().items():
        b = [ln.strip() for ln in _block(text)]
        i = b.index("if ci matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _ | .recInfo _ then")
        assert b[i + 1:i + 4] == ["let p ← isProp ci.type", "let tf ← isTypeFormerType ci.type",
                                  "if !p && !tf then stuck := some c"], name


def test_it_prints_one_unavailable_line_and_returns():
    for name, text in _renders().items():
        b = _block(text)
        assert b[-3:] == ["      if let some c := stuck then",
                          f'        TelperionReplay.line s!"NEGATION UNAVAILABLE {SENTENCE}"',
                          "        return"], name
        assert sum("NEGATION UNAVAILABLE" in ln for ln in b) == 1, name


def test_the_line_reads_as_a_failed_compile_read():
    """No Python change: the probe reads PROBE_ONLY with its note, S3's F inconclusive (not evaluable on replay)."""
    said = SENTENCE.replace("{c}", "TpK.bound")
    r = negation_probe.classify(["PREMISES 1", "FALSE FAILED linarith failed", f"NEGATION UNAVAILABLE {said}"])
    assert r.verdict == "PROBE_ONLY"
    assert ("negation probe could not evaluate the statement on the replayed environment (module definitions have no "
            f"compiled code there): {said}") in r.detail
    c = vacuity_sections.columns(["PREMISES 1", "FALSE FAILED linarith failed", f"NEGATION UNAVAILABLE {said}",
                                  "ELAB PASS", "TRIV NONE", "HEAD OK Eq", "V8 PASS",
                                  "V5 DONE empty= unknown= skipped="], False)
    assert c.F == f"inconclusive(not evaluable on replay: {said})"
    assert c.verdict == "PROBE_ONLY" and c.discrepancy is None
