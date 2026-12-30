"""K-2 K2-7 (K2_SHEET v0.3 §8, U-1, U-2, m-2, m-6, n-7): kernel/verdict.py. A rung's verdict from FIELDS only (T-3),
first matching row wins, on synthetic BuildResults, ReplayResults and section results (no Lean); exit codes;
to_json; and the ledger writer (local, 0600, append-only, never under the real home in tests).

| row | condition | status | exit |
|---|---|---|---|
| 1 | input refused | INPUT_REFUSED | 10 |
| 2 | emit-stage exception | GATE_ERROR | 11 |
| 3 | validate refused a module text | GATE_ERROR | 11 |
| 3t | no tie tactic for the emitter class (§7) | NOT_TIED | 6 |
| 3b | a build: TimeoutExpired, OSError or rc < 0; the replay: timed out, killed, OSError, or its set-up failed | INFRA | 9 |
| 4 | Stmt build failed (rc > 0, or no olean) | GATE_ERROR | 11 |
| 5 | Cert build failed | KERNEL_REJECTED | 5 |
| 6 | Tie build failed | NOT_TIED | 6 |
| 8 | replay FAILED | KERNEL_REJECTED | 5 |
| 9 | replay ERROR (not 3b), composite PROTOCOL, a section RAISED or foreign | GATE_ERROR | 11 |
| 10 | TIE not MATCH | GATE_ERROR | 11 |
| 11 | main's AUDIT axioms refused or not clean | AXIOMS_UNCLEAN | 7 |
| 11b | the whole replayed closure's axioms refused or not clean | AXIOMS_UNCLEAN | 7 |
| 11c | main's axioms not a subset of the closure's | GATE_ERROR | 11 |
| 12 | AUDIT not PASS, or main missing | GATE_ERROR | 11 |
| 13 | no fingerprint for stmt | GATE_ERROR | 11 |
| 14 | everything passed | KERNEL_CHECKED | 0 |"""
from __future__ import annotations

import json
import os
import stat
import subprocess
from dataclasses import replace
from pathlib import Path

import pytest

from telperion.checks.audit import AuditResult, TargetInfo
from telperion.checks.build import BuildResult
from telperion.checks.fingerprint import Fingerprints
from telperion.checks.lean_replay import ReplayResult
from telperion.kernel import verdict as V
from telperion.kernel.sections import TieResult
from telperion.kernel.verdict import RungFacts, judge
from telperion.trust.claims import KERNEL_EXIT, Status

R = "0123456789abcdef"
MAIN, STMT = f"TpK_{R}.main", f"TpK_{R}.stmt"
CERT_THM = "TelperionK.goal.goal"


def ok_build(stage="x"):
    return BuildResult(True, 0, Path(f"/tmp/{stage}.olean"), "")


def bad_build(rc=1, olean=False):
    return BuildResult(False, rc, Path("/tmp/x.olean"), "error: ...")


def ok_replay(axioms=("propext", "Classical.choice", "Quot.sound")):
    return ReplayResult("OK", "modules=[] constants=3 declared=[] axioms=[...]", [], "", list(axioms), [], "d" * 64,
                        [["TpK", "olean", "c" * 64]], "e" * 64)


def audit(verdict="PASS", main_axioms=("propext",), main=True, cert_const=True):
    a = AuditResult(verdict=verdict)
    if main:
        a.targets.append(TargetInfo(MAIN, "theorem", "stmt", list(main_axioms)))
    a.nonlib_modules = {f"TpK_{R}_Cert": [CERT_THM] if cert_const else [], f"TpK_{R}_Tie": [MAIN]}
    return a


def good(**kw) -> RungFacts:
    """R2-1a a-1 (h-1): the one builder of the hand-built judge facts states a rendered provenance and found "guards",
    as pipeline._input does; RungFacts' own defaults grant nothing (no provenance is row 1u)."""
    from telperion.trust import provenance
    base = dict(emitter="SOSEmitter", rand=R, cert_theorem=CERT_THM,
                builds={"stmt": ok_build("s"), "cert": ok_build("c"), "tie": ok_build("t")},
                replay=ok_replay(), audit=audit(), tie=TieResult("MATCH"),
                fps=Fingerprints({STMT: "f" * 64}, mode="value"),
                provenance=provenance.rendered(renderer="R2", renderer_digest="d" * 64, input_sha256="a" * 64,
                                               typed_operations=0, rendered_operations=0), found="guards")
    base.update(kw)
    return RungFacts(**base)


def builds(**kw):
    b = {"stmt": ok_build("s"), "cert": ok_build("c"), "tie": ok_build("t")}
    b.update(kw)
    return b


# ---------------------------------------------------------------- every row
ROWS = [
    ("1", good(input_refused="--namespace with --kernel"), Status.INPUT_REFUSED, "input"),
    ("2", good(emit_error="LintError: x"), Status.GATE_ERROR, "emit"),
    ("3", good(validate_refused="cert: refused token 'sorry'"), Status.GATE_ERROR, "validate"),
    ("3t", good(no_tie_tactic=True), Status.NOT_TIED, "tie_tactic"),
    ("3b", good(builds=builds(stmt=bad_build(rc=-9))), Status.INFRA, "build_stmt"),
    ("3b", good(builds=builds(cert=bad_build(rc=-9))), Status.INFRA, "build_cert"),
    ("3b", good(builds=builds(tie=bad_build(rc=-9))), Status.INFRA, "build_tie"),
    ("3b", good(builds=builds(cert=subprocess.TimeoutExpired("lean", 60))), Status.INFRA, "build_cert"),
    ("3b", good(builds=builds(stmt=OSError("no lean"))), Status.INFRA, "build_stmt"),
    ("3b", good(replay=ReplayResult("ERROR", "cannot set up the replay: manifest mismatch")), Status.INFRA, "replay"),
    ("3b", good(replay=ReplayResult("ERROR", "replay did not finish: timed out")), Status.INFRA, "replay"),
    ("3b", good(replay=ReplayResult("ERROR", "replay did not finish (list run): timed out")), Status.INFRA, "replay"),
    ("3b", good(replay=ReplayResult("ERROR", "lean exited -9: 'killed'")), Status.INFRA, "replay"),
    ("3b", good(replay=ReplayResult("ERROR", "list run: lean exited -15: ''")), Status.INFRA, "replay"),
    ("3b", good(replay=ReplayResult("ERROR", "cannot copy or hash a listed untrusted file into the run dir: x")),
     Status.INFRA, "replay"),
    ("4", good(builds=builds(stmt=bad_build())), Status.GATE_ERROR, "build_stmt"),
    ("4", good(builds=builds(stmt=BuildResult(False, 0, Path("/x"), ""))), Status.GATE_ERROR, "build_stmt"),
    ("5", good(builds=builds(cert=bad_build())), Status.KERNEL_REJECTED, "build_cert"),
    ("5", good(builds=builds(cert=BuildResult(False, 0, Path("/x"), ""))), Status.KERNEL_REJECTED, "build_cert"),
    ("6", good(builds=builds(tie=bad_build())), Status.NOT_TIED, "build_tie"),
    ("6", good(builds=builds(tie=BuildResult(False, 0, Path("/x"), ""))), Status.NOT_TIED, "build_tie"),
    ("8", good(replay=ReplayResult("FAILED", "the untrusted module declares the axiom X; refusing")),
     Status.KERNEL_REJECTED, "replay"),
    ("9", good(replay=ReplayResult("ERROR", "lean exited 1: 'x'")), Status.GATE_ERROR, "replay"),
    ("9", good(replay=ReplayResult("ERROR", "the callback failed: x")), Status.GATE_ERROR, "replay"),
    ("9", good(protocol="BEGIN of TIE 1 out of plan"), Status.GATE_ERROR, "replay"),
    ("9", good(section_errors=("AUDIT section RAISED: maxHeartbeats",)), Status.GATE_ERROR, "replay"),
    ("9", good(replay=None), Status.GATE_ERROR, "replay"),
    ("10", good(tie=TieResult("MISMATCH", "main is not a theorem")), Status.GATE_ERROR, "tie"),
    ("10", good(tie=TieResult("MISSING", "stmt")), Status.GATE_ERROR, "tie"),
    ("10", good(tie=TieResult("ERROR", "x")), Status.GATE_ERROR, "tie"),
    ("10", good(tie=None), Status.GATE_ERROR, "tie"),
    ("11", good(audit=audit(main_axioms=("propext", "sorryAx")), replay=ok_replay(("propext", "sorryAx"))),
     Status.AXIOMS_UNCLEAN, "axioms"),
    ("11", good(audit=audit(main_axioms=("Lean.ofReduceBool",)), replay=ok_replay(("Lean.ofReduceBool",))),
     Status.AXIOMS_UNCLEAN, "axioms"),
    ("11", good(audit=audit(main_axioms=("Foo.ax",)), replay=ok_replay(("Foo.ax",))), Status.AXIOMS_UNCLEAN, "axioms"),
    ("11b", good(replay=ok_replay(("propext", "sorryAx"))), Status.AXIOMS_UNCLEAN, "axioms"),
    ("11c", good(audit=audit(main_axioms=("propext", "Quot.sound")), replay=ok_replay(("propext",))),
     Status.GATE_ERROR, "axioms"),
    ("12", good(audit=audit(verdict="FAIL")), Status.GATE_ERROR, "audit"),
    ("12", good(audit=audit(main=False)), Status.GATE_ERROR, "audit"),
    ("12", good(audit=ValueError("no audit")), Status.GATE_ERROR, "audit"),
    ("13", good(fps=Fingerprints({}, mode="value")), Status.GATE_ERROR, "fingerprint"),
    ("13", good(fps=ValueError("foreign protocol line")), Status.GATE_ERROR, "fingerprint"),
    ("14", good(), Status.KERNEL_CHECKED, "checked"),
]


@pytest.mark.parametrize("row,facts,status,stage", ROWS, ids=[f"row{r[0]}-{i}" for i, r in enumerate(ROWS)])
def test_each_row(row, facts, status, stage):
    v = judge(facts)
    assert (v.row, v.status, v.stage) == (row, status, stage)
    assert v.exit_code == KERNEL_EXIT[status]
    assert v.detail or status is Status.KERNEL_CHECKED


def test_every_row_of_the_table_is_reached():
    assert {r[0] for r in ROWS} == {"1", "2", "3", "3t", "3b", "4", "5", "6", "8", "9", "10", "11", "11b", "11c", "12",
                                    "13", "14"}


def test_u1_rc_minus_9_on_each_build_is_infra_not_11_5_6():
    for stage in ("stmt", "cert", "tie"):
        assert judge(good(builds=builds(**{stage: bad_build(rc=-9)}))).exit_code == 9


# ---------------------------------------------------------------- first match wins
def test_order_input_first():
    assert judge(good(input_refused="x", emit_error="y", replay=None)).row == "1"


def test_order_infra_before_the_build_rows():
    assert judge(good(builds=builds(cert=bad_build(rc=1), tie=bad_build(rc=-9)))).row == "3b"


def test_order_cert_before_tie_and_replay():
    f = good(builds=builds(cert=bad_build(), tie=bad_build()), replay=ReplayResult("FAILED", "x"))
    assert (judge(f).row, judge(f).status) == ("5", Status.KERNEL_REJECTED)


def test_order_axioms_before_audit_verdict():
    """m-6: a sorryAx makes the audit FAIL too; rows 11/11b catch it first, as 7, not 11."""
    f = good(audit=audit(verdict="FAIL", main_axioms=("sorryAx",)), replay=ok_replay(("sorryAx",)))
    assert judge(f).row == "11" and judge(f).exit_code == 7


def test_unbuilt_later_modules_are_not_read():
    """A build that did not run (a later stage after a failure) has no entry; the earlier failure is the verdict."""
    assert judge(good(builds={"stmt": ok_build(), "cert": bad_build()}, replay=None)).row == "5"


# ---------------------------------------------------------------- details, labels, attributed, axioms
def test_axioms_unclean_names_and_main_use():
    v = judge(good(audit=audit(main_axioms=("propext", "sorryAx")), replay=ok_replay(("propext", "sorryAx"))))
    assert v.axioms == ("sorryAx",) and "sorryAx" in v.detail
    w = judge(good(replay=ok_replay(("propext", "sorryAx"))))
    assert w.axioms == ("sorryAx",) and "main does not use it" in w.detail
    assert "main uses it" in judge(good(audit=audit(main_axioms=("propext", "sorryAx")),
                                        replay=ok_replay(("propext", "sorryAx")))).detail


def test_kernel_checked_attributed_and_label():
    v = judge(good())
    assert v.attributed is True and v.label == "KERNEL_CHECKED; vacuity not examined"
    assert v.axioms == ("propext",)
    w = judge(good(audit=audit(cert_const=False)))
    assert w.status is Status.KERNEL_CHECKED and w.attributed is False
    assert w.label == "KERNEL_CHECKED; attributed=false; vacuity not examined"


def test_labels_of_the_failures_are_the_status():
    assert judge(good(builds=builds(tie=bad_build()))).label == "NOT_TIED"
    assert judge(good(builds=builds(tie=bad_build()))).attributed is None


@pytest.mark.parametrize("status,bug", [(Status.GATE_ERROR, True), (Status.KERNEL_REJECTED, True),
                                        (Status.NOT_TIED, False), (Status.AXIOMS_UNCLEAN, False), (Status.INFRA, False),
                                        (Status.INPUT_REFUSED, False), (Status.KERNEL_CHECKED, False)])
def test_telperion_bug(status, bug):
    v = next(judge(f) for _r, f, s, _st in ROWS if s is status)
    assert v.telperion_bug is bug


def test_exit_code_is_the_claims_table():
    for s, c in KERNEL_EXIT.items():
        assert V.exit_code(s) == c
    with pytest.raises(KeyError):
        V.exit_code(Status.CERTIFICATE_EMITTED)


def test_to_json():
    j = judge(good(builds=builds(tie=bad_build())), ).to_json()
    assert j == {"emitter": "SOSEmitter", "status": "NOT_TIED", "exit": 6, "row": "6", "stage": "build_tie",
                 "detail": j["detail"], "telperion_bug": False, "attributed": None, "axioms": None,
                 "label": "NOT_TIED"}
    assert json.loads(json.dumps(judge(good()).to_json()))["attributed"] is True


def test_judge_reads_fields_only():
    """T-3: the build outputs are never searched; a Cert build with 'sorry' in its output is judged by rc."""
    f = good(builds=builds(cert=BuildResult(True, 0, Path("/x"), "declaration uses 'sorry'")))
    assert judge(f).status is Status.KERNEL_CHECKED


# ---------------------------------------------------------------- composite_facts (from K-1's demux)
def test_composite_facts_from_a_protocol_failure():
    from telperion.kernel.prove_plan import prove_sections
    secs = prove_sections(R)
    r = ReplayResult("OK", "x", [], "garbage\n", ["propext"])
    r.tag = "TR" + "0" * 32
    facts = V.composite_facts(secs, r)
    assert facts["protocol"] and facts["section_errors"] == ()
    assert judge(good(**facts)).row == "9"


# ---------------------------------------------------------------- the ledger (n-7, m-2)
def entry(status=Status.NOT_TIED):
    return V.ledger_entry(expression="u - 1", symbols=["u"], name="goal", emitter="SOSEmitter",
                          checked_modules=[{"module": f"TpK_{R}_Stmt", "md5": "0" * 32}], status=status)


def test_ledger_path(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path))
    assert V.ledger_path() == tmp_path / "kernel_ledger.jsonl"
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    assert V.ledger_path() is None
    monkeypatch.delenv("TELPERION_KERNEL_LEDGER")
    monkeypatch.delenv("TELPERION_HOME")
    assert V.ledger_path() == Path.home() / ".telperion" / "kernel_ledger.jsonl"          # computed, not opened


def test_ledger_entry_fields():
    e = entry()
    assert set(e) == {"expression", "symbols", "name", "emitter", "checked_modules", "status", "utc"}
    assert e["status"] == "NOT_TIED" and e["utc"].endswith("+00:00")


def test_ledger_append_only_0600(monkeypatch, tmp_path):
    home = tmp_path / "home"
    monkeypatch.setenv("TELPERION_HOME", str(home))
    p = V.append_ledger(entry())
    assert p == home / "kernel_ledger.jsonl"
    assert stat.S_IMODE(os.stat(p).st_mode) == 0o600
    first = p.read_text(encoding="utf-8")
    V.append_ledger(entry(Status.KERNEL_REJECTED))
    text = p.read_text(encoding="utf-8")
    assert text.startswith(first) and len(text.splitlines()) == 2
    assert [json.loads(ln)["status"] for ln in text.splitlines()] == ["NOT_TIED", "KERNEL_REJECTED"]


@pytest.mark.parametrize("status", [Status.KERNEL_CHECKED, Status.GATE_ERROR, Status.AXIOMS_UNCLEAN, Status.INFRA,
                                    Status.INPUT_REFUSED])
def test_ledger_only_rejected_and_not_tied(monkeypatch, tmp_path, status):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path))
    with pytest.raises(ValueError):
        V.append_ledger(entry(status))
    assert not (tmp_path / "kernel_ledger.jsonl").exists()


def test_ledger_off_writes_nothing(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    assert V.append_ledger(entry()) is None
    assert list(tmp_path.iterdir()) == []


def test_ledger_refuses_a_symlink(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path))
    (tmp_path / "elsewhere").write_text("")
    (tmp_path / "kernel_ledger.jsonl").symlink_to(tmp_path / "elsewhere")
    with pytest.raises(OSError):
        V.append_ledger(entry())
    assert (tmp_path / "elsewhere").read_text() == ""


def test_m2_the_suite_guard_blocks_the_real_ledger(monkeypatch):
    """m-2: tests/conftest.py's autouse guard. With TELPERION_HOME unset the writer resolves the REAL default path,
    and the guarded open refuses it, so no test can write under the real home."""
    monkeypatch.delenv("TELPERION_HOME", raising=False)
    monkeypatch.delenv("TELPERION_KERNEL_LEDGER", raising=False)
    with pytest.raises(RuntimeError, match="real kernel ledger"):
        V.append_ledger(entry())


def test_m2_every_test_runs_with_a_temp_telperion_home():
    home = Path(os.environ["TELPERION_HOME"])
    assert home != Path.home() / ".telperion" and not str(home).startswith(str(Path.home() / ".telperion"))
