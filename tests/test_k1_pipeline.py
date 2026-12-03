"""K-1 K1-5 (sheet v0.3 §3, Q-10, Q-11, S-4): KernelPipeline.check_built and CheckVerdict, with no Lean.

check_built runs ONE composite replay (AUDIT, FP, the witness-free probes) of one built module, plus one separate
replay per WITNESSED theorem (Q-1 d), and returns a CheckVerdict: per theorem a verdict from the table below (first
match wins) and the module facts. It prints nothing and makes no acceptance claim; `passing` is data for K-5.

| # | condition | verdict | passing |
|---|---|---|---|
| 1 | env refused (below floor, no manifest, unset) | ERROR(INFRA) | no |
| 2 | composite PROTOCOL, or a section ERROR/RAISED for this theorem | ERROR | no |
| 3 | the replay FAILED (a refusal) | REFUSED(<text>) | no |
| 4 | missing from the audit's targets, or the audit verdict is not PASS | AUDIT_FAIL | no |
| 5 | its axioms not a subset of the module list | ERROR(axioms) | no |
| 6 | its axioms include a refused or non-clean axiom | AXIOMS_UNCLEAN | no |
| 7 | no fingerprint for it | ERROR(fingerprint) | no |
| 8 | probe VACUOUS / REFUTED | VACUOUS / REFUTED | no |
| 9 | probe UNEXAMINED | UNEXAMINED | no |
| 10 | probe PROBE_ONLY | PROBE_ONLY | no |
| 11 | a WITNESSED separate run whose olean_sha256, olean_closure or trusted_env_sha256 differs (S-4) | ERROR(binding) | no |
| 12 | probe WITNESSED from a separate run bound to the composite (S-4) | WITNESSED | yes |
| 13 | anything else | ERROR | no |"""
from __future__ import annotations

import inspect
import re
from pathlib import Path

import pytest

from telperion.checks import lean_replay
from telperion.checks.audit import PROTOCOL_VERSION
from telperion.checks.lean_replay import ReplayResult
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import CheckVerdict, KernelPipeline

TAG = "TR0123456789abcdef0123456789abcdef"
CLOSURE = [["TpK", "olean", "c" * 64]]
OLEAN, ENV = "d" * 64, "e" * 64


class Fake:
    """A run_replay stand-in: renders nothing, returns the composite output `make(nonces)` builds, and a separate
    witnessed run's result for a non-composite callback."""

    def __init__(self, make, witnessed=None, status="OK", detail="modules=[TpK] constants=3 declared=[] axioms=[propext]",
                 axioms=("propext",)):
        self.make, self.witnessed, self.status, self.detail, self.axioms = make, witnessed, status, detail, axioms
        self.calls = []

    def __call__(self, target, callback, **kw):
        self.calls.append((target, callback, kw))
        if "TelperionK.runSection" not in callback:
            return self.witnessed
        anonce = re.search(r'def nonce : String := "([0-9a-f]+)"', callback).group(1)
        fnonce = re.search(r'FP-DONE \{tpNonce\}', callback) and re.search(r'tpNonce : String := "([0-9a-f]+)"',
                                                                          callback).group(1)
        out = self.make(anonce, fnonce)
        lines = [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", out)][1:-1]
        r = ReplayResult(self.status, self.detail, lines if self.status == "OK" else [], out, list(self.axioms), [],
                         OLEAN, CLOSURE, ENV)
        r.tag = TAG
        return r


def _audit(anonce, targets=("TpK.t",), verdict="PASS", axioms=("propext",)):
    rows = [("protocol", PROTOCOL_VERSION), ("lean_version", "4.35.0"), ("include_recursors", "true")]
    rows += [("target", t, "theorem", "1 = 1") for t in targets]
    rows += [("closure_size", "3"), ("per_root", "TpK", "1"), ("absent_const", "sorryAx", "false"),
             ("closure_axioms", *axioms)]
    rows += [("axioms", t, *axioms) for t in targets]
    rows += [("axioms_consistent", "true"), ("verdict", verdict)]
    return [("@@" + anonce + "\t" + "\t".join(r), True) for r in rows]


def _fp(fnonce, targets=("TpK.t",)):
    out = []
    for t in targets:
        out += [(f"FP-BEGIN {fnonce} {t}", False), ("(stmt)", False), (f"FP-END {fnonce} {t}", False)]
    return out + [(f"FP-DONE {fnonce}", False)]


PROBE_ONLY = [("PREMISES 0", True), ("FALSE FAILED x", True), ("NEGATION SUCCESS", True)]
VACUOUS = [("PREMISES 1", True), ("FALSE PROVED axioms=[]", True), ("NEGATION SUCCESS", True)]


def _sec(key, i, body):
    return [(f"SEC {key} {i} BEGIN", True), *body, (f"SEC {key} {i} END", True)]


def _out(items):
    rows = [f"{TAG}-REPLAY OK modules=[TpK] constants=3 declared=[] axioms=[propext]"]
    rows += [(f"{TAG}-{t}" if tagged else t) for t, tagged in items] + [f"{TAG}-DONE"]
    return "\n".join(rows) + "\n"


def _good(probe=PROBE_ONLY, targets=("TpK.t",), audit_kw=None):
    def make(a, f):
        items = _sec("AUDIT", 0, _audit(a, targets, **(audit_kw or {}))) + _sec("FP", 1, _fp(f, targets))
        items += _sec("PROBE", 2, probe)
        return _out(items)
    return make


def _check(monkeypatch, fake, theorems=("TpK.t",), **kw) -> CheckVerdict:
    monkeypatch.setattr(lean_replay, "run_replay", fake)
    return KernelPipeline.check_built("TpK", list(theorems), project=Path("/p"), trusted_env=Path("/env"), **kw)


def _one(cv: CheckVerdict, t="TpK.t"):
    v = cv.theorems[t]
    return v.verdict, v.passing


# ---------------------------------------------------------------- the composite call
def test_one_composite_replay_with_the_q3_rule(monkeypatch):
    fake = Fake(_good())
    cv = _check(monkeypatch, fake)
    (target, cb, kw), = fake.calls
    assert target == ["TpK"] and list(kw["trusted_imports"]) == ["Mathlib"] and kw["callback_takes_closure"] is True
    assert kw["allow_sorry"] is True and kw["timeout"] == 3600 and "allow_excepted" not in kw
    assert kw["heartbeats"] == P.DEFAULT_HEARTBEATS * 3
    assert cb.count("TelperionK.runSection") == 3 and cb.count("def runSection") == 1   # three calls, one definition
    assert (cv.olean_sha256, cv.olean_closure, cv.trusted_env_sha256) == (OLEAN, CLOSURE, ENV)


# ---------------------------------------------------------------- the table, row by row
def test_row1_env_refused_is_infra(monkeypatch):
    fake = Fake(_good(), status="ERROR", detail="cannot set up the replay: trusted env toolchain x below floor y")
    assert _one(_check(monkeypatch, fake)) == ("ERROR(INFRA)", False)


def test_row2_protocol_is_error(monkeypatch):
    fake = Fake(lambda a, f: _good()(a, f).replace(f"{TAG}-SEC FP 1 END\n", ""))
    v = _check(monkeypatch, fake).theorems["TpK.t"]
    assert (v.verdict, v.passing) == ("ERROR", False) and "PROTOCOL" in v.detail


def test_row2_raised_probe_section_is_error(monkeypatch):
    fake = Fake(_good(probe=[("PREMISES 0", True), ("SEC PROBE 2 RAISED boom", True)]))
    v = _check(monkeypatch, fake).theorems["TpK.t"]
    assert (v.verdict, v.passing) == ("ERROR", False) and "RAISED" in v.detail


def test_row3_a_refusal_is_refused(monkeypatch):
    fake = Fake(_good(), status="FAILED", detail="the module declares the axiom TpK.bad; refusing")
    v = _check(monkeypatch, fake).theorems["TpK.t"]
    assert v.verdict == "REFUSED(the module declares the axiom TpK.bad; refusing)" and not v.passing


def test_row4_audit_fail_and_missing_target(monkeypatch):
    assert _one(_check(monkeypatch, Fake(_good(audit_kw={"verdict": "FAIL"}))))[0] == "AUDIT_FAIL"
    def make(a, f):                                 # the audit and the fingerprint know only t and s
        items = _sec("AUDIT", 0, _audit(a, ("TpK.t", "TpK.s"))) + _sec("FP", 1, _fp(f, ("TpK.t", "TpK.s")))
        for i in (2, 3, 4):
            items += _sec("PROBE", i, PROBE_ONLY)
        return _out(items)
    cv = _check(monkeypatch, Fake(make), theorems=("TpK.t", "TpK.s", "TpK.gone"))
    assert _one(cv, "TpK.gone") == ("AUDIT_FAIL", False)


def test_row5_axioms_not_a_subset_of_the_module_list(monkeypatch):
    fake = Fake(_good(audit_kw={"axioms": ("propext", "Classical.choice")}), axioms=("propext",))
    assert _one(_check(monkeypatch, fake)) == ("ERROR(axioms)", False)


def test_row6_unclean_axioms(monkeypatch):
    fake = Fake(_good(audit_kw={"axioms": ("propext", "TpK.bad")}), axioms=("propext", "TpK.bad"))
    assert _one(_check(monkeypatch, fake)) == ("AXIOMS_UNCLEAN", False)
    fake = Fake(_good(audit_kw={"axioms": ("sorryAx",)}), axioms=("sorryAx",))
    assert _one(_check(monkeypatch, fake)) == ("AXIOMS_UNCLEAN", False)


def test_row7_no_fingerprint(monkeypatch):
    def make(a, f):
        return _out(_sec("AUDIT", 0, _audit(a)) + _sec("FP", 1, [(f"FP-DONE {f}", False)])
                    + _sec("PROBE", 2, PROBE_ONLY))
    assert _one(_check(monkeypatch, Fake(make))) == ("ERROR(fingerprint)", False)


def test_row8_vacuous(monkeypatch):
    assert _one(_check(monkeypatch, Fake(_good(probe=VACUOUS)))) == ("VACUOUS", False)


def test_row10_probe_only_is_not_passing(monkeypatch):
    assert _one(_check(monkeypatch, Fake(_good()))) == ("PROBE_ONLY", False)


def _witnessed(olean=OLEAN, closure=CLOSURE, env=ENV):
    lines = ["PREMISES 2", "FALSE FAILED x", "NEGATION SUCCESS", "WITNESS PROVED axioms=[propext]"]
    return ReplayResult("OK", "modules=[TpK] constants=3 declared=[] axioms=[propext]", lines, "", ["propext"], [],
                        olean, closure, env)


def _witness_plan(a, f):
    return _out(_sec("AUDIT", 0, _audit(a)) + _sec("FP", 1, _fp(f)))


def test_row11_and_12_the_witnessed_binding(monkeypatch):
    def classify(r, spec):
        from telperion.checks.negation_probe import ProbeResult
        return ProbeResult("WITNESSED", "witness proved", r.olean_sha256, r.olean_closure, r.axioms)
    monkeypatch.setattr(P.negation_probe, "classify_replay", classify)
    cv = _check(monkeypatch, Fake(_witness_plan, witnessed=_witnessed()), witnesses={"TpK.t": "⟨4, rfl⟩"})
    assert _one(cv) == ("WITNESSED", True)
    for bad in (_witnessed(olean="0" * 64), _witnessed(closure=[["TpK", "olean", "0" * 64]]), _witnessed(env="0" * 64)):
        cv = _check(monkeypatch, Fake(_witness_plan, witnessed=bad), witnesses={"TpK.t": "⟨4, rfl⟩"})
        assert _one(cv) == ("ERROR(binding)", False)


def test_the_witnessed_theorem_is_not_in_the_composite(monkeypatch):
    fake = Fake(_witness_plan, witnessed=_witnessed())
    _check(monkeypatch, fake, witnesses={"TpK.t": "⟨4, rfl⟩"})
    composite = [c for c in fake.calls if "TelperionK.runSection" in c[1]]
    separate = [c for c in fake.calls if "TelperionK.runSection" not in c[1]]
    assert len(composite) == 1 and "TelperionK.Probe" not in composite[0][1] and len(separate) == 1
    assert separate[0][0] == "TpK" and "⟨4, rfl⟩" in separate[0][1]


def test_row13_anything_else_is_error(monkeypatch):
    monkeypatch.setattr(P.negation_probe, "classify_replay",
                        lambda r, spec: P.negation_probe.ProbeResult("SOMETHING_NEW", "x"))
    assert _one(_check(monkeypatch, Fake(_good())))[0] == "ERROR"


# ---------------------------------------------------------------- Q-11 and the claims
def test_q11_no_excepted_env_and_no_island():
    params = inspect.signature(KernelPipeline.check_built).parameters
    assert "allow_excepted" not in params and "excepted_for" not in params and "island" not in params


def test_q11_a_below_floor_env_is_infra(tmp_path):
    from test_k0b_floor import _env
    env, elan = _env(tmp_path, "leanprover/lean4:v4.32.0")
    cv = KernelPipeline.check_built("TpK", ["TpK.t"], project=tmp_path, trusted_env=env, elan_home=elan)
    v = cv.theorems["TpK.t"]
    assert (v.verdict, v.passing) == ("ERROR(INFRA)", False) and "below floor" in v.detail


def test_check_built_prints_nothing(monkeypatch, capsys):
    _check(monkeypatch, Fake(_good()))
    assert capsys.readouterr() == ("", "")
