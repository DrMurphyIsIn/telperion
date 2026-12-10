"""K-1 K1-1 (sheet v0.3 Q-7): byte-identity fixtures for every Lean-side renderer K-1 refactors, frozen from the
merged tree (telperion/k1 at the K1-0 merge c6f5247) BEFORE any K-1 code change. K1-2 (the moves) and K1-3
(render_section) must leave every fixture byte-identical. A difference is a STOP to bb; a fixture moves only for a
named ruling, with the removal control (the old line put back gives the old md5s) shown in the commit's console
(G7-7c: the eight fixtures that carry the probe's text, for its atomProblem line, by bb's ruling ccc13985; G7-8c: the
same eight, for the F guard in the NEGATION check, by bb's ruling 94263bfc).

Covered, each render branch:
- fingerprint.render_fingerprint_callback: mode type / value x list_declared off / on;
- closure_audit.render_audit_callback: the default spec and one variant per spec field (recursors off, scan
  patterns, absent constants, absent module prefixes, closure_out, allowed axioms);
- negation_probe.render_callback and vacuity_probes.render_callback (the S3 callback): no witness / a witness; every
  S3 PATCH matches exactly once;
- lean_replay.render_replay_script around one callback: allow_sorry off / on x callback_takes_closure off / on.
And the refusals: each renderer's ValueError inputs, with the exact message (REFUSALS below), since parity on passing
inputs does not test refusals.

Fixtures live in tests/fixtures/k1_render/<case>.lean, with their md5s in MANIFEST.json (itself md5-pinned here).
`python tests/test_k1_render_fixtures.py --write` creates them (create-exclusive: it refuses to overwrite)."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import pytest

from telperion import closure_audit, vacuity_probes
from telperion.checks import fingerprint, lean_replay, negation_probe
from telperion.closure_audit import AuditSpec

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests" / "fixtures" / "k1_render"
MANIFEST = FIX / "MANIFEST.json"
MANIFEST_MD5 = "abe51a1d1c9797656ca9511dcdf2cb14"   # G7-8i; G7-8c d8a35855; G7-7c e1a5199c; frozen at c6f5247 22a33084

NONCE = "0123456789abcdef0123456789abcdef"
TARGETS = ["TpK.t", "TpK.s"]
WITNESS = "⟨4, by norm_num, trivial⟩"
_BASE = AuditSpec(imports=("TpK",), targets=("TpK.t", "TpK.s"))


def _audit(**kw) -> str:
    from dataclasses import replace
    return closure_audit.render_audit_callback(replace(_BASE, **kw), NONCE)


def _replay(allow_sorry: bool, closure: bool) -> str:
    cb = negation_probe.render_callback("TpK.t", None)
    return lean_replay.render_replay_script(["Mathlib"], ["TpK"], ["/trusted/lib/lean"], cb, NONCE,
                                            ["/trusted/lib/lean", "/untrusted/build/lib/lean"],
                                            allow_sorry=allow_sorry, callback_takes_closure=closure)


CASES = {
    "fp_type": lambda: fingerprint.render_fingerprint_callback(TARGETS, NONCE, mode="type"),
    "fp_value": lambda: fingerprint.render_fingerprint_callback(TARGETS, NONCE, mode="value"),
    "fp_type_declared": lambda: fingerprint.render_fingerprint_callback(TARGETS, NONCE, mode="type",
                                                                        list_declared=True),
    "fp_value_declared": lambda: fingerprint.render_fingerprint_callback(TARGETS, NONCE, mode="value",
                                                                         list_declared=True),
    "audit_default": lambda: _audit(),
    "audit_no_recursors": lambda: _audit(include_recursors=False),
    "audit_scan": lambda: _audit(scan_patterns=("tpbox", "nat.le_mul")),
    "audit_absent_consts": lambda: _audit(absent_constants=("sorryAx", "TpK.bad")),
    "audit_absent_modules": lambda: _audit(absent_module_prefixes=("TpNeg", "Mathlib.Tactic.Linarith")),
    "audit_closure_out": lambda: _audit(closure_out="/abs/closure.txt"),
    "audit_allowed_axioms": lambda: _audit(allowed_axioms=("propext",)),
    "probe_plain": lambda: negation_probe.render_callback("TpK.t", None),
    "probe_witness": lambda: negation_probe.render_callback("TpK.t", WITNESS),
    "s3_plain": lambda: vacuity_probes.render_callback("TpK.t", None),
    "s3_witness": lambda: vacuity_probes.render_callback("TpK.t", WITNESS),
    "replay_plain": lambda: _replay(False, False),
    "replay_sorry": lambda: _replay(True, False),
    "replay_closure": lambda: _replay(False, True),
    "replay_sorry_closure": lambda: _replay(True, True),
}

# name -> (callable, the exact ValueError message today)
REFUSALS = {
    "fp_bad_mode": (lambda: fingerprint.render_fingerprint_callback(TARGETS, NONCE, mode="bogus"), None),
    "fp_bad_target": (lambda: fingerprint.render_fingerprint_callback(["Foo..bar"], NONCE), None),
    "fp_empty_target": (lambda: fingerprint.render_fingerprint_callback([""], NONCE), None),
    "audit_bad_nonce": (lambda: closure_audit.render_audit_callback(_BASE, "ab-c"), None),
    "audit_bad_target": (lambda: _audit(targets=("Foo.01",)), None),
    "audit_empty_target": (lambda: _audit(targets=("",)), None),
    "audit_empty_component": (lambda: _audit(targets=("Foo..bar",)), None),
    "probe_bad_name": (lambda: negation_probe.render_callback("Foo bar", None), None),
    "probe_empty_component": (lambda: negation_probe.render_callback("Foo..bar", None), None),
    "s3_bad_name": (lambda: vacuity_probes.render_callback("Foo bar", None), None),
    "replay_bad_nonce": (lambda: lean_replay.render_replay_script(["Mathlib"], ["TpK"], ["/t"], "", "ab-c"), None),
    "replay_bad_module": (lambda: lean_replay.render_replay_script(["Mathlib"], ["Foo bar"], ["/t"], "", NONCE), None),
    "replay_placeholder_module": (lambda: lean_replay.render_replay_script(["Mathlib"], ["Foo.__TAG__"], ["/t"], "",
                                                                           NONCE), None),
}


def _message(fn) -> str | None:
    try:
        fn()
    except ValueError as exc:
        return str(exc)
    return None


def _md5(b: bytes) -> str:
    return hashlib.md5(b).hexdigest()


def _manifest() -> dict:
    return json.loads(MANIFEST.read_text(encoding="utf-8"))


def write() -> None:
    """Create the fixtures and MANIFEST.json from the CURRENT renderers (create-exclusive)."""
    FIX.mkdir(parents=True, exist_ok=False)
    files = {}
    for name, fn in CASES.items():
        data = fn().encode("utf-8")
        with open(FIX / f"{name}.lean", "xb") as fh:
            fh.write(data)
        files[name] = _md5(data)
    refusals = {name: _message(fn) for name, (fn, _) in REFUSALS.items()}
    assert all(refusals.values()), {k: v for k, v in refusals.items() if not v}
    with open(MANIFEST, "x", encoding="utf-8") as fh:
        json.dump({"frozen_at": "c6f5247", "files": files, "refusals": refusals}, fh, indent=1, sort_keys=True,
                  ensure_ascii=False)
        fh.write("\n")


def test_manifest_is_pinned():
    assert MANIFEST_MD5 is not None, "pin MANIFEST_MD5 after the first --write"
    assert _md5(MANIFEST.read_bytes()) == MANIFEST_MD5


def test_manifest_covers_every_case_and_refusal():
    m = _manifest()
    assert set(m["files"]) == set(CASES) and set(m["refusals"]) == set(REFUSALS)
    for name, md5 in m["files"].items():
        assert _md5((FIX / f"{name}.lean").read_bytes()) == md5, name


@pytest.mark.parametrize("name", sorted(CASES))
def test_render_is_byte_identical_to_the_frozen_fixture(name):
    assert CASES[name]().encode("utf-8") == (FIX / f"{name}.lean").read_bytes(), name


@pytest.mark.parametrize("name", sorted(REFUSALS))
def test_refusal_message_is_unchanged(name):
    want = _manifest()["refusals"][name]
    with pytest.raises(ValueError) as exc:
        REFUSALS[name][0]()
    assert str(exc.value) == want


def test_every_s3_patch_matches_the_probe_text_exactly_once():
    for witness in (None, WITNESS):
        src = negation_probe.render_callback("TpK.t", witness)
        for old, _new in vacuity_probes.PATCHES:
            assert src.count(old) == 1, old[:80]


def test_the_branches_differ():
    """Each variant renders different text from its base (a branch that renders the same is not covered)."""
    texts = {name: fn() for name, fn in CASES.items()}
    for a, b in (("fp_type", "fp_value"), ("fp_type", "fp_type_declared"), ("fp_value", "fp_value_declared"),
                 ("probe_plain", "probe_witness"), ("s3_plain", "s3_witness"), ("replay_plain", "replay_sorry"),
                 ("replay_plain", "replay_closure"), ("replay_sorry", "replay_sorry_closure")):
        assert texts[a] != texts[b], (a, b)
    for v in ("audit_no_recursors", "audit_scan", "audit_absent_consts", "audit_absent_modules",
              "audit_closure_out", "audit_allowed_axioms"):
        assert texts[v] != texts["audit_default"], v


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        write()
        print(_md5(MANIFEST.read_bytes()))
