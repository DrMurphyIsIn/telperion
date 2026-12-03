"""K-1 K1-5b (bb REVIEW_K1_3_4_5_62c7eec 6ed767a6, P-1..P-4): fixes to check_built and the demux, with no Lean.

- P-1: an AUDIT or FP section that RAISED or holds a foreign line is the sheet's row 2 (ERROR for every theorem),
  not AUDIT_FAIL "no verdict" or ERROR(fingerprint).
- P-2: row 12 (WITNESSED, the only passing row) needs olean_sha256, olean_closure and trusted_env_sha256 PRESENT
  (not None, closure not empty) on both sides; else ERROR(binding).
- P-3: a BEGIN or END marker with trailing text is a malformed marker: PROTOCOL. Only RAISED carries a message.
- P-4: check_built refuses an empty theorem list or a repeated theorem with ValueError BEFORE any replay runs."""
from __future__ import annotations

from pathlib import Path

import pytest

from telperion.checks import lean_replay
from telperion.kernel import composite as K
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import KernelPipeline

import test_k1_composite as C
import test_k1_pipeline as T


# ---------------------------------------------------------------- P-1
def _make(audit_body=None, fp_body=None):
    def make(a, f):
        audit = audit_body(a) if audit_body else T._audit(a)
        fp = fp_body(f) if fp_body else T._fp(f)
        return T._out(T._sec("AUDIT", 0, audit) + T._sec("FP", 1, fp) + T._sec("PROBE", 2, T.PROBE_ONLY))
    return make


@pytest.mark.parametrize("name,make,needle", [
    ("audit raised", _make(audit_body=lambda a: T._audit(a)[:3] + [("SEC AUDIT 0 RAISED boom", True)]), "AUDIT"),
    ("audit foreign", _make(audit_body=lambda a: T._audit(a) + [("FALSE PROVED axioms=[]", True)]), "AUDIT"),
    ("fp raised", _make(fp_body=lambda f: [("SEC FP 1 RAISED boom", True)]), "FP"),
    ("fp foreign", _make(fp_body=lambda f: T._fp(f) + [("PREMISES 0", True)]), "FP"),
])
def test_p1_an_audit_or_fp_section_error_is_row2_for_every_theorem(monkeypatch, name, make, needle):
    v = T._check(monkeypatch, T.Fake(make)).theorems["TpK.t"]
    assert (v.verdict, v.passing) == ("ERROR", False), (name, v)
    assert needle in v.detail and ("RAISED" in v.detail or "foreign" in v.detail), v.detail


# ---------------------------------------------------------------- P-2
def _classify_witnessed(monkeypatch):
    from telperion.checks.negation_probe import ProbeResult
    monkeypatch.setattr(P.negation_probe, "classify_replay",
                        lambda r, spec: ProbeResult("WITNESSED", "witness proved", r.olean_sha256, r.olean_closure,
                                                    r.axioms))


@pytest.mark.parametrize("olean,closure,env", [(None, T.CLOSURE, T.ENV), (T.OLEAN, [], T.ENV),
                                               (T.OLEAN, T.CLOSURE, None)])
def test_p2_witnessed_needs_every_digest_present_on_both_sides(monkeypatch, olean, closure, env):
    _classify_witnessed(monkeypatch)

    class Empty(T.Fake):                     # the composite reports the same missing digest as the witnessed run
        def __call__(self, target, callback, **kw):
            r = super().__call__(target, callback, **kw)
            if r is not None and "TelperionK.runSection" in callback:
                r.olean_sha256, r.olean_closure, r.trusted_env_sha256 = olean, closure, env
            return r
    fake = Empty(T._witness_plan, witnessed=T._witnessed(olean=olean, closure=closure, env=env))
    cv = T._check(monkeypatch, fake, witnesses={"TpK.t": "⟨4, rfl⟩"})
    assert T._one(cv) == ("ERROR(binding)", False)


def test_p2_witnessed_with_every_digest_present_still_passes(monkeypatch):
    _classify_witnessed(monkeypatch)
    cv = T._check(monkeypatch, T.Fake(T._witness_plan, witnessed=T._witnessed()), witnesses={"TpK.t": "⟨4, rfl⟩"})
    assert T._one(cv) == ("WITNESSED", True)


# ---------------------------------------------------------------- P-3
@pytest.mark.parametrize("bad", ["SEC AUDIT 0 BEGIN x", "SEC AUDIT 0 END trailing"])
def test_p3_begin_or_end_with_trailing_text_is_protocol(bad):
    good = C.GOOD
    items = [(bad, True) if t == bad.rsplit(" ", 1)[0] else (t, g) for t, g in good]
    assert items != good
    slices, why = K.split_sections(C._out(items), C.TAG, C.PLAN)
    assert slices is None and why and "malformed" in why


def test_p3_raised_still_carries_its_message():
    items = C._sec("AUDIT", 0, C._audit_lines()) + [("SEC FP 1 BEGIN", True), ("SEC FP 1 RAISED a message", True),
                                                    ("SEC FP 1 END", True)] + C._sec("PROBE", 2, C.PROBE_LINES)
    slices, why = K.split_sections(C._out(items), C.TAG, C.PLAN)
    assert why is None and slices[1].raised == "a message"


# ---------------------------------------------------------------- P-4
@pytest.mark.parametrize("theorems,match", [([], "at least one theorem"), (["TpK.t", "TpK.t"], "repeated")])
def test_p4_empty_or_repeated_theorems_raise_before_any_replay(monkeypatch, theorems, match):
    monkeypatch.setattr(lean_replay, "run_replay", lambda *a, **k: pytest.fail("a replay ran"))
    with pytest.raises(ValueError, match=match):
        KernelPipeline.check_built("TpK", theorems, project=Path("/p"), trusted_env=Path("/env"))
