"""G7-8d (G7_CLOSE_NOTE v0.1 section 2.4; bb 6b259c94 with z-1 and z-3; Q-2: (c) folded into (b), with a1b its row):
INNER's atoms read in depth.

TelperionInner.unopened read an atom's arguments only at the top: propArg, an argument that is a proposition or a
function into Prop that is not a local variable. It now also runs the witness probe's TelperionProbe.dataProblem on
every argument, instance arguments included. A proposition or predicate anywhere inside an argument (by its type), or
a non-library constant or structure, makes the head UNOPENED; a proof is skipped. It only adds UNOPENED, never removes
one (fail closed). The action is the whole condition of its own `if` (bb z-3), so nothing is hoisted past an operator.

dataProblem is the TELE text's own copy of the probe's helper: negation_probe._HELPERS_TEMPLATE is rendered in the
plain TELE callback and in each TELE section, before TelperionInner. So the name resolves in every render, to that
copy (the RED console's render-both-ways step, by a model of Lean's rule); the tests below assert that structure, not
Lean's resolution.

Text tests only. What it reads on Lean is the closing run's to show: REGISTERED, a2c, n5 and a1b UNREACHED and a1a, n3
and n1 unchanged; MEASURED, a2b and c2, and (z-1) the 35, 17 and 16 before and after with the argument dataProblem
named; (z-3) the D rows not past the 6.8e9 line at four theorems."""
from __future__ import annotations

import re

from telperion.checks import negation_probe
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel import telescope as T
from telperion.kernel.sections import ProbeSection, S3Section

TOP = ("  for a in e.getAppArgs do\n"
       "    if ← propArg a then return true\n")
DEEP = ("  for a in e.getAppArgs do\n"
        "    if (← TelperionProbe.dataProblem a).isSome then return true\n")
END = "  return false\n"


def _def(block: str, name: str) -> str:
    m = re.search(rf"(?m)^(?:partial )?def {re.escape(name)}\b", block)
    assert m, name
    return block[m.start():].split("\n\n", 1)[0] + "\n"


def _inner(text: str) -> str:
    assert text.count("namespace TelperionInner\n") == 1 and text.count("end TelperionInner\n") == 1
    return text.split("namespace TelperionInner\n", 1)[1].split("end TelperionInner\n", 1)[0]


def _helper(name: str) -> str:
    """The probe's own text of a TelperionProbe helper, as negation_probe renders it."""
    return _def(negation_probe._HELPERS_TEMPLATE, name)


def test_unopened_reads_every_argument_in_depth_after_the_top_level_rule():
    u = _def(_inner(T._INNER), "unopened")
    assert u.endswith(TOP + DEEP + END)
    assert u.count("TelperionProbe.dataProblem") == 1


def _tele_texts() -> dict[str, str]:
    """The plain TELE callback, and the TELE section's body in a composite without and with a probe section."""
    spec = ProbeSpec("TpK", "TpK.t")
    out = {"plain TELE callback": T.render_tele_callback("TpK.t")}
    for name, plan in (("[S3, TELE]", [S3Section(spec), T.TeleSection(spec)]),
                       ("[probe, S3, TELE]", [ProbeSection(spec), S3Section(spec), T.TeleSection(spec)])):
        text = K.render_composite(plan)
        tele = re.findall(r"^namespace (TelperionK\.Tele_\d+)\n(.*?)^end \1\n", text, re.M | re.S)
        assert len(tele) == 1, name
        out[f"{name} {tele[0][0]}"] = tele[0][1]
    return out


def test_every_tele_render_declares_the_probes_helper_before_its_inner_walk():
    """In each TELE text: one TelperionProbe block holding the probe's own dataProblem (its text exactly), before the
    one TelperionInner block whose unopened calls it."""
    dp = _helper("dataProblem")
    for name, text in _tele_texts().items():
        assert text.count("namespace TelperionProbe\n") == 1 and text.count("end TelperionProbe\n") == 1, name
        probe = text.split("namespace TelperionProbe\n", 1)[1].split("end TelperionProbe\n", 1)[0]
        assert probe.count(dp) == 1, name
        assert text.index("end TelperionProbe\n") < text.index("namespace TelperionInner\n"), name
        assert _def(_inner(text), "unopened").endswith(TOP + DEEP + END), name
