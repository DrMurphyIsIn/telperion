"""K-5 K5-1: `telperion check-built`, one kernel replay of a built module, and its `telperion.check/1` JSON
(K5_NOTE v0.3 section 3.1; bb 1174b908 Q-1, c-3, c-6, c-7, c-8; 74b9a952 e-3). No Lean: the replay is
tests/test_k1_pipeline's Fake, standing in for lean_replay.run_replay, and the kernel lock is a recorder.

Exits (bb Q-1): 0 every theorem passes; 13 CHECK_NOT_PASSING; 9 INFRA; 10 INPUT_REFUSED; 11 GATE_ERROR; 2 argparse's.
Never 1 for an answer."""
from __future__ import annotations

import contextlib
import io
import json
import re
from pathlib import Path

import pytest

import telperion.kernel_lock as KL
from telperion import cli
from telperion.checks import lean_replay
from telperion.checks.lean_replay import ReplayResult

import k3_world as KW
import test_k1_pipeline as T

ROOT = Path(__file__).resolve().parents[1]


def CJ():
    """kernel/check_json, imported per test (so each test, not the collection, fails while it is absent)."""
    import importlib
    return importlib.import_module("telperion.kernel.check_json")


class Lock:
    """cli_lock's stand-in: records each take and release; `busy` makes it refuse."""

    def __init__(self, busy=False):
        self.busy, self.taken, self.released = busy, 0, 0

    def __call__(self):
        if self.busy:
            raise KL.LockRefused(KL.BUSY)
        self.taken += 1
        lock = self

        class Held:
            def release(self):
                lock.released += 1
        return Held()


@pytest.fixture
def lock(monkeypatch):
    lk = Lock()
    monkeypatch.setattr(KL, "cli_lock", lk)
    return lk


class Vac:
    """K5-2: the stand-in's composite output gains an S3 and a TELE section per theorem (after the K5-1 sections, in
    the plan's order), and the witnessed S3 callback is answered with S3's lines and a checked witness, at the
    composite's digests. Every call is still recorded on the wrapped stand-in."""

    def __init__(self, inner, theorems):
        self.inner, self.theorems = inner, list(theorems)

    def __call__(self, target, callback, **kw):
        if "TelperionK.runSection" not in callback and "namespace TelperionS3" in callback:
            getattr(self.inner, "calls", []).append((target, callback, kw))
            rows = [f"{T.TAG}-REPLAY OK modules=[TpK] constants=3 declared=[] axioms=[propext]",
                    *[f"{T.TAG}-{ln}" for ln in (*KW.S3_LINES, *KW.WITNESS_LINES)], f"{T.TAG}-DONE"]
            out = "\n".join(rows) + "\n"
            r = ReplayResult("OK", "modules=[TpK] constants=3 declared=[] axioms=[propext]",
                             [ln[len(T.TAG) + 1:] for ln in rows][1:-1], out,
                             ["propext"], [], T.OLEAN, T.CLOSURE, T.ENV)
            r.tag = T.TAG
            return r
        r = self.inner(target, callback, **kw)
        if "TelperionK.runSection" not in callback or r is None or r.status != "OK":
            return r
        rows = r.output.rstrip("\n").split("\n")
        n = r.output.count(" BEGIN")
        extra = []
        for t in self.theorems:
            tele = [f"TELE COUNTS {t} 1 0 1 2", f"TELE FALSE {t} FAILED", f"TELE TRIV {t} NONE",
                    f"TELE V5 {t} DONE self= hyp= unknown= skipped=", f"TELE INNER {t} 0 0 0 0 NONE"]   # G7-2
            extra += [f"{T.TAG}-SEC S3 {n} BEGIN", *[f"{T.TAG}-{ln}" for ln in KW.S3_LINES], f"{T.TAG}-SEC S3 {n} END",
                      f"{T.TAG}-SEC TELE {n + 1} BEGIN", *[f"{T.TAG}-{ln}" for ln in tele],
                      f"{T.TAG}-SEC TELE {n + 1} END"]
            n += 2
        rows = rows[:-1] + extra + rows[-1:]
        out = "\n".join(rows) + "\n"
        lines = [ln[len(T.TAG) + 1:] for ln in rows if ln.startswith(T.TAG + "-")][1:-1]
        r2 = ReplayResult(r.status, r.detail, lines, out, list(r.axioms or []), [], r.olean_sha256, r.olean_closure,
                          r.trusted_env_sha256)
        r2.tag = T.TAG
        return r2


SOURCE = Path(__file__).resolve().parent / "fixtures" / "k5_check_source.lean"


def run(monkeypatch, fake, *extra, theorems=("TpK.t",), module="TpK"):
    monkeypatch.setattr(lean_replay, "run_replay", Vac(fake, theorems) if callable(fake) else fake)
    argv = ["check-built", "--json", "--project", "/p", "--trusted-env", "/env", "--import", module,
            "--file", str(SOURCE)]
    for t in theorems:
        argv += ["--theorem", t]
    argv += list(extra)
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = cli.main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue()


def _doc(monkeypatch, fake, *extra, **kw):
    rc, out, err = run(monkeypatch, fake, *extra, **kw)
    return rc, (json.loads(out) if out.strip() else None), err


# ---------------------------------------------------------------- the JSON
def test_json_has_exactly_the_registered_keys(monkeypatch, lock):
    rc, doc, _err = _doc(monkeypatch, T.Fake(T._good()))
    assert set(doc) == set(CJ().TOP_KEYS) and set(doc["theorems"]["TpK.t"]) == set(CJ().THEOREM_KEYS)
    assert doc["schema"] == "telperion.check/2" and doc["isolated"] is True and doc["module"] == "TpK"   # G7-3
    assert doc["olean_sha256"] == T.OLEAN and doc["trusted_env_sha256"] == T.ENV
    t = doc["theorems"]["TpK.t"]
    assert (t["verdict"], t["passing"], t["probe_verdict"], t["audit_kind"]) == ("PROBE_ONLY", False, "PROBE_ONLY",
                                                                               "theorem")
    assert t["audit_axioms"] == ["propext"] and t["fingerprint"] is not None
    assert CJ().read_check_json(doc) == doc                    # G7-3: the reader returns a copy


def _good_doc(monkeypatch):
    monkeypatch.setattr(KL, "cli_lock", Lock())
    return _doc(monkeypatch, T.Fake(T._good()))[1]


BAD = {
    "unknown top key": lambda d: d.update(extra=1),
    "missing top key": lambda d: d.pop("olean_sha256"),
    "unknown theorem key": lambda d: d["theorems"]["TpK.t"].update(label=1),
    "missing theorem key": lambda d: d["theorems"]["TpK.t"].pop("passing"),
    "passing as an int": lambda d: d["theorems"]["TpK.t"].update(passing=1),
    "verdict as null": lambda d: d["theorems"]["TpK.t"].update(verdict=None),
    "closure as a string": lambda d: d.update(olean_closure="x"),
    "not isolated": lambda d: d.update(isolated=False),
    "another schema": lambda d: d.update(schema="telperion.check/3"),          # G7-3: /1 and /2 read
    "no theorem": lambda d: d.update(theorems={}),
}


@pytest.mark.parametrize("case", list(BAD))
def test_the_check_json_is_read_strictly(monkeypatch, case):
    """bb Q-1: exactly the registered keys, each of its type; isolated true; the schema named."""
    doc = _good_doc(monkeypatch)
    BAD[case](doc)
    with pytest.raises(CJ().CheckJsonRefused):
        CJ().read_check_json(doc)


# ---------------------------------------------------------------- exits
def _witnessed_classify(monkeypatch):
    from telperion.checks.negation_probe import ProbeResult
    from telperion.kernel import pipeline as P
    monkeypatch.setattr(P.negation_probe, "classify_replay",
                        lambda r, spec: ProbeResult("WITNESSED", "witness proved", r.olean_sha256, r.olean_closure,
                                                    r.axioms))


def test_exit_0_when_every_theorem_passes(monkeypatch, lock):
    _witnessed_classify(monkeypatch)
    rc, doc, _ = _doc(monkeypatch, T.Fake(T._witness_plan, witnessed=T._witnessed()), "--witness", "TpK.t=⟨4, rfl⟩")
    assert rc == 0 and doc["theorems"]["TpK.t"]["passing"] is True


FAILING = {
    "probe only": T.Fake(T._good()),
    "vacuous": T.Fake(T._good(probe=T.VACUOUS)),
    "audit fail": T.Fake(T._good(audit_kw={"verdict": "FAIL"})),
    "unclean axioms": T.Fake(T._good(audit_kw={"axioms": ("propext", "TpK.bad")}), axioms=("propext", "TpK.bad")),
}


@pytest.mark.parametrize("case", list(FAILING))
def test_a_failing_theorem_is_13_never_1(monkeypatch, lock, case):
    rc, doc, _ = _doc(monkeypatch, FAILING[case])
    assert rc == 13 and doc["theorems"]["TpK.t"]["passing"] is False


def test_exit_9_when_the_env_cannot_be_set_up(monkeypatch, lock):
    def infra(target, callback, **kw):
        return ReplayResult("ERROR", "cannot set up the replay: no trusted env", [], "", None, [], None, [], None)
    rc, doc, _ = _doc(monkeypatch, infra)
    assert rc == 9 and doc["theorems"]["TpK.t"]["verdict"] == "ERROR(INFRA)"


def test_exit_11_on_a_protocol_error(monkeypatch, lock):
    def make(a, f):
        return T._out(T._sec("AUDIT", 0, T._audit(a)) + [("SEC FP 1 BEGIN", True)])
    rc, doc, _ = _doc(monkeypatch, T.Fake(make))
    assert rc == 11 and doc["theorems"]["TpK.t"]["verdict"] == "ERROR"


# ---------------------------------------------------------------- c-6: the input, before any Lean
REFUSE = {
    "a module name with a quoted component": (["--import", "«TpK»"], ()),
    "a theorem name with a space": ([], ("TpK.t u",)),
    "a theorem given twice": ([], ("TpK.t", "TpK.t")),
    "a witness not THEOREM=TERM": (["--witness", "TpK.t"], ()),
    "a witness for another theorem": (["--witness", "TpK.u=⟨4, rfl⟩"], ()),
    "two witnesses for a theorem": (["--witness", "TpK.t=⟨4, rfl⟩", "--witness", "TpK.t=⟨5, rfl⟩"], ()),
    "a witness of two lines": (["--witness", "TpK.t=⟨4,\nrfl⟩"], ()),
    "a witness with a NUL": (["--witness", "TpK.t=⟨4, rfl⟩\0"], ()),
    "a witness over 2000 characters": (["--witness", "TpK.t=" + "x" * 2001], ()),
    "an empty witness": (["--witness", "TpK.t= "], ()),
}


@pytest.mark.parametrize("case", list(REFUSE))
def test_the_input_is_refused_before_any_lean(monkeypatch, lock, case):
    extra, theorems = REFUSE[case]
    fake = T.Fake(T._good())
    module = "TpK"
    if extra[:1] == ["--import"]:
        module, extra = extra[1], extra[2:]
    rc, out, err = run(monkeypatch, fake, *extra, theorems=theorems or ("TpK.t",), module=module)
    assert (rc, out) == (10, "") and err.startswith("telperion: INPUT_REFUSED"), (rc, err[:200])
    assert fake.calls == [] and lock.taken == 0


def test_a_stale_build_is_refused(monkeypatch, lock, tmp_path):
    src = tmp_path / "TpK.lean"
    src.write_text("theorem t : 1 = 1 := rfl\n")
    monkeypatch.setattr(cli, "_staleness", lambda args, module: {"stale": True})
    fake = T.Fake(T._good())
    rc, out, err = run(monkeypatch, fake, "--file", str(src))
    assert rc == 10 and "stale build" in err and fake.calls == []


def test_names_reach_lean_only_as_data_or_a_checked_name_quotation(monkeypatch, lock):
    """c-6: the theorem name appears in the composite's Lean source only as string literals (the probe and the
    fingerprint) or as a backtick name quotation of checked components (the audit's `` `TpK.t ``), which is why
    name_components runs first: a plain-identifier name cannot close the quotation."""
    fake = T.Fake(T._good())
    run(monkeypatch, fake)
    src = fake.calls[0][1]
    assert '"TpK"' in src and '"t"' in src
    for m in re.finditer(r"TpK\.t", src):
        assert src[m.start() - 1] in "`\"", src[m.start() - 40:m.end() + 10]


# ---------------------------------------------------------------- c-3: sorry, e-3: a sorry witness
def test_a_module_using_sorry_never_passes(monkeypatch, lock):
    fake = T.Fake(T._good(audit_kw={"axioms": ("sorryAx",)}), axioms=("sorryAx",))
    rc, doc, _ = _doc(monkeypatch, fake)
    assert rc == 13 and doc["theorems"]["TpK.t"]["verdict"] == "AXIOMS_UNCLEAN"


def test_no_switch_for_sorry_or_an_island():
    """c-3, Q-11: the command offers no way to allow sorry or select an excepted env."""
    opts = set(re.findall(r"--[a-z-]+", cli_help("check-built")))
    assert opts and not [o for o in opts if "sorry" in o or "island" in o or "except" in o], opts


def cli_help(cmd):
    out = io.StringIO()
    with contextlib.redirect_stdout(out), pytest.raises(SystemExit):
        cli.main([cmd, "--help"])
    return out.getvalue()


def test_a_sorry_witness_cannot_buy_witnessed(monkeypatch, lock):
    """bb e-3: the witness check refuses a term holding sorry (w.hasSorry): with the separate run's line for it, the
    theorem is not WITNESSED and does not pass."""
    lines = ["PREMISES 2", "FALSE FAILED x", "NEGATION SUCCESS", "WITNESS INCOMPLETE mvars=false sorry=true"]
    witnessed = ReplayResult("OK", "modules=[TpK] constants=3 declared=[] axioms=[propext]", lines, "", ["propext"],
                             [], T.OLEAN, T.CLOSURE, T.ENV)
    fake = T.Fake(T._witness_plan, witnessed=witnessed)
    rc, doc, _ = _doc(monkeypatch, fake, "--witness", "TpK.t=sorry")
    separate = [c for c in fake.calls if "TelperionK.runSection" not in c[1]]
    assert "w.hasSorry" in separate[0][1]
    t = doc["theorems"]["TpK.t"]
    assert rc == 13 and t["passing"] is False and t["verdict"] != "WITNESSED"


# ---------------------------------------------------------------- c-7: the lock; Q-4: D6
def test_the_kernel_lock_is_taken_and_released(monkeypatch, lock):
    run(monkeypatch, T.Fake(T._good()))
    assert (lock.taken, lock.released) == (1, 1)


def test_a_busy_lock_is_infra_and_no_lean(monkeypatch):
    monkeypatch.setattr(KL, "cli_lock", Lock(busy=True))
    fake = T.Fake(T._good())
    rc, out, err = run(monkeypatch, fake)
    assert (rc, out) == (9, "") and "INFRA" in err and fake.calls == []


def test_d6_a_trusted_library_target_never_passes(monkeypatch, lock):
    """Q-4 (D6, accepted as intended): the composite refuses a target that resolves to the trusted library."""
    def refused(target, callback, **kw):
        return ReplayResult("FAILED", "the target Mathlib.Order.Basic resolves to the trusted library", [], "", None,
                            [], None, [], None)
    rc, doc, _ = _doc(monkeypatch, refused, module="Mathlib.Order.Basic", theorems=("le_refl",))
    v = doc["theorems"]["le_refl"]
    assert rc == 13 and v["passing"] is False and v["verdict"].startswith("REFUSED(")


# ---------------------------------------------------------------- c-7, c-8: the help; the exit table
def test_the_help_says_no_sandbox_and_a_file_a_caller_can_write():
    text = " ".join(cli_help("check-built").split())
    for phrase in ("NO OS sandbox", "a file a caller can write", "catch inconsistency, not fabrication",
                   "13 CHECK_NOT_PASSING", "kernel lock"):
        assert phrase in text, phrase


def test_the_exit_table_names_13():
    src = (ROOT / "src" / "telperion" / "cli.py").read_text(encoding="utf-8")
    assert "13 CHECK_NOT_PASSING" in src and cli.CHECK_EXIT["CHECK_NOT_PASSING"] == 13
    assert 1 not in cli.CHECK_EXIT.values() and 2 not in cli.CHECK_EXIT.values()
