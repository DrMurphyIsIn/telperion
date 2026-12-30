"""K-2 K2-9 (K2_SHEET v0.3 §8, T-6, n-3, n-4, n-7; bb's T-6 ruling): `telperion prove --kernel` and JSON v2.

Without --kernel nothing changes (the K-0a goldens in test_k0a_honesty keep holding; here the pipeline is planted to
raise). With it, a FAKE pipeline (no Lean) gives each status: stdout is the single-file re-assembly on
KERNEL_CHECKED and empty otherwise; stderr is one status line from trust.claims (plus the division note and the
earlier-rungs suffix) and a detail line; the exit is the status's; --json is `telperion.prove/4` (/3 before R2-1a
a-1, /2 before K3-6). The fail-closed rows run the REAL pipeline, which stops before any Lean: no trusted env gives
9, --namespace gives 10."""
from __future__ import annotations

import json
import re

import pytest
import sympy as sp

from telperion import prove
from telperion.checks import lean_replay
from telperion.cli import main
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import ProveOutcome
from telperion.kernel.verdict import RungVerdict
from telperion.trust.claims import Status, status_line

D = "d" * 64
REASM = f"/- re-assembly ... olean digest (sha256): {D} -/\n\nimport Mathlib\n\nnamespace TpK_x\nend TpK_x\n"
BLOCK = REASM.replace("import Mathlib\n", "", 1)
V1_KEYS = ("proved", "verdict", "aux_lemma", "emitter", "over_all_reals", "counterexample", "hints", "detail")
K0_KEYS = ("certificate_emitted", "kernel_checked", "kernel_stage", "label", "refusals", "gate_errors")
KERNEL_KEYS = ("toolchain", "env_digest", "policy_digest", "statement_text", "statement_fingerprint", "tie",
               "attributed", "division_total", "axioms", "failure", "attempts", "timings", "olean_sha256",
               "checked_modules", "ledger_errors",       # K2-9b r-3
               "vacuity",                                # K3-6
               "memory_mb",                              # K4-2 (bb p-3): the bound the run used
               "cache",                                  # K4-3: the build cache's state
               "provenance", "hypotheses", "conditional")   # R2-1a a-1: prove/4
CLAIM =re.compile(r"kernel[- ]checked", re.IGNORECASE)


def rv(status, row, stage, detail="", emitter="SOSEmitter", attributed=None, axioms=None):
    return RungVerdict(status, row, stage, detail, emitter, attributed, axioms)


CHECKED = rv(Status.KERNEL_CHECKED, "14", "checked", attributed=True, axioms=("propext",))


def outcome(final, attempts=None, **kw):
    base = dict(final=final, attempts=[final] if attempts is None and final is not None else (attempts or []),
                statement_text="∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)", division_total=False, rand="0" * 16,
                checked_modules=[{"module": "TpK_x_Stmt", "md5": "0" * 32}], toolchain="leanprover/lean4:v4.35.0")
    if final is not None and final.status is Status.KERNEL_CHECKED:
        base.update(reassembly=(REASM, BLOCK), olean_sha256=D, trusted_env_sha256="e" * 64,
                    statement_fingerprint="f" * 64)
    base.update(kw)
    return ProveOutcome(**base)


@pytest.fixture
def fake(monkeypatch):
    seen = {}

    def install(out):
        def prove_(unit, **kw):
            seen["unit"], seen["kw"] = unit, kw
            return out
        monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(prove_))
        return seen
    return install


def run(capsys, argv):
    rc = main(argv)
    out, err = capsys.readouterr()
    return rc, out, err


# ---------------------------------------------------------------- without --kernel: nothing changes
def test_without_the_flag_the_pipeline_is_never_called(capsys, monkeypatch):
    def boom(*a, **k):
        raise AssertionError("KernelPipeline.prove called without --kernel")
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(boom))
    rc, out, err = run(capsys, ["prove", "1 + u"])
    assert rc == 0 and "CERTIFICATE_EMITTED" in err and "theorem goal" in out
    rc, out, _ = run(capsys, ["prove", "1 + u", "--json"])
    resp = json.loads(out)
    assert rc == 0 and "schema" not in resp and "kernel" not in resp and resp["kernel_checked"] is False


def test_help_states_the_flag_and_the_ledger(capsys):
    with pytest.raises(SystemExit):
        main(["prove", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    for words in ("--kernel", "kernel_ledger.jsonl", "TELPERION_KERNEL_LEDGER=off", "stays on this machine"):
        assert words in out, words


# ---------------------------------------------------------------- KERNEL_CHECKED
def test_checked_stdout_stderr_exit(capsys, fake):
    seen = fake(outcome(CHECKED))
    rc, out, err = run(capsys, ["prove", "1 + u", "--kernel"])
    assert rc == 0 and out == REASM
    assert err.splitlines()[0] == status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest=D)
    assert seen["unit"].name == "Goal" and seen["unit"].namespace is None and seen["unit"].expression == "1 + u"


def test_checked_not_attributed(capsys, fake):
    fake(outcome(rv(Status.KERNEL_CHECKED, "14", "checked", attributed=False, axioms=("propext",))))
    rc, _out, err = run(capsys, ["prove", "1 + u", "--kernel"])
    assert rc == 0 and err.splitlines()[0] == status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest=D,
                                                          attributed=False)


def test_division_note_and_earlier_rungs_suffix(capsys, fake):
    first = rv(Status.NOT_TIED, "6", "build_tie", "the tie module did not build (exit 1)", emitter="DirectPolyaEmitter")
    fake(outcome(CHECKED, attempts=[first, CHECKED], division_total=True))
    _rc, _out, err = run(capsys, ["prove", "1 - 1/(u + 2)", "--kernel"])
    assert err.splitlines()[0] == (status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest=D)
                                   + " - note: Lean's `/` is total (x/0 = 0)"
                                   + " (earlier rung(s) failed: 1; see --json attempts)")


# ---------------------------------------------------------------- every other status
FAILS = [
    (rv(Status.KERNEL_REJECTED, "5", "build_cert", "the cert module did not build (exit 1)"),
     status_line(Status.KERNEL_REJECTED, emitter="SOSEmitter"), 5),
    (rv(Status.NOT_TIED, "6", "build_tie", "the tie module did not build (exit 1)"),
     status_line(Status.NOT_TIED, emitter="SOSEmitter"), 6),
    (rv(Status.NOT_TIED, "3t", "tie_tactic", "no tie tactic for PlantedEmitter", emitter="PlantedEmitter"),
     status_line(Status.NOT_TIED, emitter="PlantedEmitter"), 6),
    (rv(Status.AXIOMS_UNCLEAN, "11", "axioms", "main's axioms include ['sorryAx'] (main uses it)",
        axioms=("sorryAx",)), status_line(Status.AXIOMS_UNCLEAN, emitter="SOSEmitter", names="sorryAx"), 7),
    (rv(Status.INFRA, "3b", "setup", "cannot set up the trusted env: no trusted env", emitter=""),
     status_line(Status.INFRA, why="cannot set up the trusted env: no trusted env"), 9),
    (rv(Status.INPUT_REFUSED, "1", "input", "--namespace cannot be used with --kernel", emitter=""),
     status_line(Status.INPUT_REFUSED, why="--namespace cannot be used with --kernel"), 10),
    (rv(Status.GATE_ERROR, "3", "validate", "cert: refused token 'sorry'"),
     status_line(Status.GATE_ERROR, stage="validate"), 11),
    (rv(Status.GATE_ERROR, "10", "tie", "TIE MISMATCH: x"), status_line(Status.GATE_ERROR, stage="tie"), 11),
    (rv(Status.GATE_ERROR, "2", "emit", "certify step raised KeyError: x", emitter="DirectPolyaEmitter"),
     status_line(Status.GATE_ERROR, stage="certify"), 11),
]


@pytest.mark.parametrize("final,line,rc", FAILS, ids=[f[0].row + "-" + f[0].status.value for f in FAILS])
def test_each_failure(capsys, fake, final, line, rc):
    fake(outcome(final))
    got_rc, out, err = run(capsys, ["prove", "1 + u", "--kernel"])
    assert (got_rc, out) == (rc, "")
    lines = err.splitlines()
    assert lines[0] == line and lines[1] == f"telperion: detail: {final.detail}"


@pytest.mark.parametrize("final,_line,_rc", FAILS, ids=[f[0].row + "-" + f[0].status.value for f in FAILS])
def test_t6_no_other_status_line_claims_kernel_checked(capsys, fake, final, _line, _rc):
    """bb's T-6 ruling, carried to K2-9: for every status other than KERNEL_CHECKED, no stderr line matches."""
    fake(outcome(final))
    _rc2, _out, err = run(capsys, ["prove", "1 + u", "--kernel"])
    assert not any(CLAIM.search(ln) for ln in err.splitlines())


def test_t6_only_the_checked_status_line_matches(capsys, fake):
    fake(outcome(CHECKED))
    _rc, _out, err = run(capsys, ["prove", "1 + u", "--kernel"])
    assert [i for i, ln in enumerate(err.splitlines()) if CLAIM.search(ln)] == [0]


# ---------------------------------------------------------------- JSON v2
def j(capsys, argv):
    rc, out, err = run(capsys, argv)
    return rc, json.loads(out), err


def test_json_v2_checked(capsys, fake):
    fake(outcome(CHECKED))
    rc, resp, _err = j(capsys, ["prove", "1 + u", "--kernel", "--json"])
    assert rc == 0
    assert set(resp) == {*V1_KEYS, *K0_KEYS, "schema", "lean_block", "kernel"}
    assert resp["schema"] == "telperion.prove/4" and resp["proved"] is True and resp["verdict"] == "KERNEL_CHECKED"   # R2-1a a-1: prove/4
    assert resp["kernel_checked"] is True and resp["certificate_emitted"] is True and resp["kernel_stage"] == "checked"
    assert resp["label"] == "KERNEL_CHECKED; vacuity not examined"
    assert resp["lean_block"] == BLOCK == resp["aux_lemma"] and resp["emitter"] == "SOSEmitter"
    assert resp["over_all_reals"] is False                     # K2-9b s-1
    k = resp["kernel"]
    assert set(k) == set(KERNEL_KEYS)
    assert (k["olean_sha256"], k["env_digest"], k["statement_fingerprint"]) == (D, "e" * 64, "f" * 64)
    assert k["tie"] == "MATCH" and k["attributed"] is True and k["failure"] is None and k["axioms"] == ["propext"]
    assert k["toolchain"] == "leanprover/lean4:v4.35.0" and re.fullmatch(r"[0-9a-f]{64}", k["policy_digest"])
    assert k["attempts"] == [CHECKED.to_json()]


@pytest.mark.parametrize("final,_line,rc", FAILS, ids=[f[0].row + "-" + f[0].status.value for f in FAILS])
def test_json_v2_failures(capsys, fake, final, _line, rc):
    fake(outcome(final))
    got, resp, _err = j(capsys, ["prove", "1 + u", "--kernel", "--json"])
    assert got == rc and resp["schema"] == "telperion.prove/4"            # K3-6: the user's Q-2; R2-1a a-1: /4
    assert resp["proved"] is False and resp["kernel_checked"] is False and resp["lean_block"] is None
    assert resp["aux_lemma"] is None and resp["verdict"] == final.status.value and resp["label"] == final.status.value
    f = resp["kernel"]["failure"]
    assert f == {"cls": final.status.value, "stage": final.stage, "detail": final.detail,
                 "telperion_bug": final.telperion_bug, "row": final.row}


def test_json_lists_every_attempt_and_the_emit_gate_errors(capsys, fake):
    a1 = rv(Status.GATE_ERROR, "2", "emit", "emit step raised LintError: x", emitter="DirectPolyaEmitter")
    fake(outcome(CHECKED, attempts=[a1, CHECKED], refusals=[("RationalSOSEmitter", "CertificationError")]))
    _rc, resp, _err = j(capsys, ["prove", "1 + u", "--kernel", "--json"])
    assert [a["status"] for a in resp["kernel"]["attempts"]] == ["GATE_ERROR", "KERNEL_CHECKED"]
    assert resp["gate_errors"] == [{"rung": "DirectPolyaEmitter", "stage": "emit", "detail": "emit step raised "
                                                                                             "LintError: x"}]
    assert resp["refusals"] == [{"rung": "RationalSOSEmitter", "type": "CertificationError"}]


# ---------------------------------------------------------------- no rung emitted: K-0b's triage, as today
def test_no_attempt_falls_back_to_the_triage(capsys, fake):
    fake(outcome(None, attempts=[], refusals=[("DirectPolyaEmitter", "CertificationError")]))
    rc, out, err = run(capsys, ["prove", "u - 1", "--kernel"])
    assert rc == 2 and out == "" and "FALSE" in err
    rc, resp, _ = j(capsys, ["prove", "u - 1", "--kernel", "--json"])
    assert rc == 2 and resp["verdict"] == "FALSE" and resp["counterexample"] and resp["kernel_checked"] is False
    assert resp["kernel"]["failure"] is None and resp["kernel"]["attempts"] == [] and resp["kernel_stage"] == "not_run"


# ---------------------------------------------------------------- the real pipeline: fail closed before any Lean
@pytest.fixture
def no_lean(monkeypatch):
    def boom(*a, **k):
        raise AssertionError("Lean reached")
    monkeypatch.setattr(P, "build_module", boom)
    monkeypatch.setattr(P, "run_replay", boom)
    monkeypatch.delenv("TELPERION_LEAN_ENV", raising=False)
    # Row 82: the once-per-process "no Lean lock wrapper" line is marked as already printed, so stderr starts with the
    # verdict line whatever ran before in this process (the file passes alone).
    monkeypatch.setattr(lean_replay, "_WARNED", [True])


def test_no_trusted_env_is_infra(capsys, no_lean):
    rc, out, err = run(capsys, ["prove", "1 + u", "--kernel"])
    assert (rc, out) == (9, "") and err.startswith("telperion: INFRA - the trusted Lean environment could not be used")
    assert "TELPERION_LEAN_ENV" in err


@pytest.mark.parametrize("argv", [["--namespace", "Foo"], ["--name", "goal #exit"], ["--name", "goal x"],
                                  ["--symbols", "u,u"], ["--name", "_root_"]])
def test_input_refused_before_anything(capsys, no_lean, argv):
    rc, out, err = run(capsys, ["prove", "1 + u", "--kernel", *argv])
    assert (rc, out) == (10, "") and err.startswith("telperion: INPUT_REFUSED - the input was refused")


def test_an_unparsable_expression_is_input_refused(capsys, no_lean):
    rc, out, err = run(capsys, ["prove", "u; 1", "--kernel"])
    assert (rc, out) == (10, "") and err.startswith("telperion: INPUT_REFUSED")


# ---------------------------------------------------------------- the rung source the CLI hands the pipeline
U = sp.Symbol("u", nonnegative=True)


def test_kernel_rungs_are_lazy_and_take_the_forced_namespace():
    gen = prove.kernel_rungs(1 + U, (U,), name="goal")(("TelperionK.goal",))
    first = next(gen)
    assert (first.emitter, first.theorem) == ("DirectPolyaEmitter", "goal")
    assert "namespace TelperionK.goal\n" in first.lean and first.lean.count("namespace ") == 1


def test_kernel_rungs_record_refusals_then_emit():
    events = list(prove.kernel_rungs((U - 1) ** 2, (U,), name="goal")(("TelperionK.goal",)))
    assert events[0].refused == "CertificationError" and events[0].emitter == "DirectPolyaEmitter"
    assert events[1].emitter == "SOSEmitter" and events[1].lean


def test_kernel_rungs_emit_what_prove_goal_emits():
    res = prove.prove_goal(1 + U, (U,), name="goal", namespace=("TelperionK.goal",))
    first = next(prove.kernel_rungs(1 + U, (U,), name="goal")(("TelperionK.goal",)))
    assert first.lean == res.lean


def test_the_cli_hands_the_pipeline_its_unit(capsys, fake):
    seen = fake(outcome(CHECKED))
    run(capsys, ["prove", "1 + u", "--kernel", "--name", "goal", "--symbols", "u"])
    unit = seen["unit"]
    assert unit.name == "goal" and [s.name for s in unit.symbols] == ["u"] and unit.expr == 1 + U
    first = next(unit.rungs(("TelperionK.goal",)))
    assert first.emitter == "DirectPolyaEmitter" and first.theorem == "goal"


# ---------------------------------------------------------------- trust.claims: GATE_ERROR at a kernel stage
@pytest.mark.parametrize("stage", ["validate", "build_stmt", "build_cert", "build_tie", "replay", "tie", "axioms",
                                   "audit", "fingerprint", "certify", "emit"])
def test_gate_error_line_at_each_stage(stage):
    """bb s-3 (K2-9b): at a kernel stage Lean WAS emitted and then not shown, so the line says "no Lean shown"; at
    certify and emit (K-0b) it still says "no Lean emitted"."""
    tail = "no Lean emitted" if stage in ("certify", "emit") else "no Lean shown"
    assert status_line(Status.GATE_ERROR, stage=stage) == (
        f"telperion: GATE_ERROR at {stage} - Telperion failed inside its own {stage} step (a Telperion bug, please "
        f"report it); {tail}")


@pytest.mark.parametrize("stage", [None, "", "checked", "input", "setup", "x"])
def test_gate_error_refuses_other_stages(stage):
    with pytest.raises(ValueError):
        status_line(Status.GATE_ERROR, stage=stage)
