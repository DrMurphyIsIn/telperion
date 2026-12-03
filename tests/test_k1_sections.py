"""K-1 K1-3 (sheet v0.3 §1, Q-1): each Lean-side check renders a SECTION from the same callback text it renders today.

A section is `namespace TelperionK.<Ns>`, then today's callback text with its one `def TelperionReplay.callback`
renamed `def run` (parameters kept), then `end TelperionK.<Ns>`. Every helper the callback defines (e.g.
TelperionProbe.target) is then namespaced per section, so two sections never clash. The single-check renderers are
unchanged in output: tests/test_k1_render_fixtures.py still holds. The probe and S3 sections take no witness (Q-1 d)."""
from __future__ import annotations

import inspect
import re

import pytest

from telperion.checks import audit, fingerprint, lean_replay, negation_probe, vacuity_sections
from telperion.checks.audit import AuditSpec

NONCE = "0123456789abcdef0123456789abcdef"
OLD = "def TelperionReplay.callback"


def _expected(callback: str, ns: str) -> str:
    return f"namespace TelperionK.{ns}\n\n" + callback.replace(OLD, "def run", 1) + f"\nend TelperionK.{ns}\n"


SPEC = AuditSpec(imports=("TpK",), targets=("TpK.t",))
CASES = {
    "audit": (lambda: audit.render_audit_section(SPEC, NONCE, "Audit"),
              lambda: audit.render_audit_callback(SPEC, NONCE), "Audit"),
    "fp_type": (lambda: fingerprint.render_fingerprint_section(["TpK.t"], NONCE, "Fingerprint"),
                lambda: fingerprint.render_fingerprint_callback(["TpK.t"], NONCE), "Fingerprint"),
    "fp_value_declared": (lambda: fingerprint.render_fingerprint_section(["TpK.t"], NONCE, "Fp2", mode="value",
                                                                         list_declared=True),
                          lambda: fingerprint.render_fingerprint_callback(["TpK.t"], NONCE, mode="value",
                                                                          list_declared=True), "Fp2"),
    "probe": (lambda: negation_probe.render_probe_section("TpK.t", "Probe0"),
              lambda: negation_probe.render_callback("TpK.t", None), "Probe0"),
    "s3": (lambda: vacuity_sections.render_s3_section("TpK.t", "S3_0"),
           lambda: vacuity_sections.render_callback("TpK.t", None), "S3_0"),
}


@pytest.mark.parametrize("name", sorted(CASES))
def test_a_section_is_the_callback_renamed_inside_its_namespace(name):
    section, callback, ns = CASES[name]
    text = section()
    assert text == _expected(callback(), ns)
    assert text.count(f"namespace TelperionK.{ns}\n") == 1 and text.endswith(f"\nend TelperionK.{ns}\n")
    assert len(re.findall(r"^def run[ (:]", text, re.M)) == 1 and OLD not in text   # (`def runCheck` is a helper)


def test_the_closure_parameter_is_kept():
    assert "def run (c : TelperionReplay.Closure) : TermElabM Unit" in audit.render_audit_section(SPEC, NONCE, "A")
    assert "def run (c : TelperionReplay.Closure)" in fingerprint.render_fingerprint_section(["T.t"], NONCE, "F",
                                                                                            list_declared=True)
    assert "def run : TermElabM Unit" in negation_probe.render_probe_section("T.t", "P")


def test_two_probe_sections_do_not_share_a_helper_name():
    a = negation_probe.render_probe_section("TpK.t", "Probe0")
    b = negation_probe.render_probe_section("TpK.s", "Probe1")
    assert "namespace TelperionK.Probe0" in a and "namespace TelperionK.Probe1" in b
    assert "def TelperionProbe.target" in a and "def TelperionProbe.target" in b   # each inside its own namespace


@pytest.mark.parametrize("ns", ["", "probe0", "Probe 0", "P.Q", "P-1", "0P", "Probe«x»"])
def test_a_bad_namespace_is_refused(ns):
    with pytest.raises(ValueError, match="section namespace"):
        lean_replay.as_section("def TelperionReplay.callback : TermElabM Unit := pure ()\n", ns)


@pytest.mark.parametrize("src", ["def other : Nat := 0\n",
                                 "def TelperionReplay.callback : A := a\ndef TelperionReplay.callback : B := b\n"])
def test_a_callback_text_without_exactly_one_callback_is_refused(src):
    with pytest.raises(ValueError, match="exactly once"):
        lean_replay.as_section(src, "Ok")


def test_probe_and_s3_sections_take_no_witness():
    for fn in (negation_probe.render_probe_section, vacuity_sections.render_s3_section):
        assert "witness" not in inspect.signature(fn).parameters


def test_section_refusals_pass_through():
    with pytest.raises(ValueError, match="not a plain Lean name"):
        negation_probe.render_probe_section("Foo bar", "P")
    with pytest.raises(ValueError, match="nonce must be alphanumeric"):
        audit.render_audit_section(SPEC, "ab-c", "A")
    with pytest.raises(ValueError, match="fingerprint mode"):
        fingerprint.render_fingerprint_section(["T.t"], NONCE, "F", mode="bogus")
