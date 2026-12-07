"""K-2 K2-8 (K2_SHEET v0.3 §2, T-7, m-1, n-3, T-3, T-4): KernelPipeline.prove(unit) with fake builds and a fake
replay (no Lean). The promises bb reads K2-8 for (q-5): validate runs on all three texts before any build; `<rand>`
is drawn after emit; the namespace is forced to TelperionK.<name>; allow_sorry=True on this replay only; no
exceptions-file selector; the first-rung-status rule; INFRA stops the rungs."""
from __future__ import annotations

import inspect
import json
import re
import subprocess
from pathlib import Path

import pytest
import sympy as sp

from telperion.checks.audit import PROTOCOL_VERSION
from telperion.checks.build import BuildResult
from telperion.checks.lean_replay import PinnedEnv, ReplayResult
from telperion.kernel import assemble as A
from telperion.kernel import pipeline as P
from telperion.kernel import prove_plan
from telperion.kernel.pipeline import KernelPipeline, ProveUnit, RungEvent
from telperion.kernel.verdict import RungFacts, judge
from telperion.trust.claims import Status

ANONCE, FNONCE = "a" * 32, "f" * 32
U = sp.Symbol("u", nonnegative=True)

CERT = """/- header -/

import Mathlib

namespace TelperionK.goal

theorem goal (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 + u := by
  positivity

end TelperionK.goal
"""


def ev(emitter="DirectPolyaEmitter", lean=CERT, theorem="goal", **kw):
    return RungEvent(emitter=emitter, lean=lean, theorem=theorem, **kw)


class World:
    """The fakes: pinned env, manifest check, builds and the replay, with a call log."""

    def __init__(self, monkeypatch, tmp_path):
        self.log: list = []
        self.builds: list = []
        self.replays: list = []
        self.build_rc: dict = {}          # (rung index, module kind) -> rc, or an exception instance
        self.replay_for: dict = {}        # rung index -> callable(rand) -> ReplayResult
        self.rung = -1
        env = tmp_path / "env"
        self.pinned = PinnedEnv(str(env), "leanprover/lean4:v4.35.0", "/x/bin/lean", "/x/lib/lean",
                                ("/env/a", "/env/b"))
        monkeypatch.setattr(P, "pinned_env", self.pinned_env)
        monkeypatch.setattr(P, "verify_trusted_manifest", lambda pinned, mpath: self.log.append("manifest"))
        monkeypatch.setattr(P, "default_manifest_path", lambda root: Path(root) / "manifest.json")
        monkeypatch.setattr(P, "build_module", self.build)
        monkeypatch.setattr(P, "run_replay", self.replay)
        monkeypatch.setattr(P, "prove_sections",
                            lambda rand: prove_plan.prove_sections(rand, audit_nonce=ANONCE, fp_nonce=FNONCE))
        real_draw = A.draw_rand

        def draw():
            r = real_draw()
            self.log.append(("rand", r))
            return r
        monkeypatch.setattr(A, "draw_rand", draw)
        real_validate = P.validate_module

        def validate(text, kind, **kw):
            self.log.append(("validate", kind))
            return real_validate(text, kind, **kw)
        monkeypatch.setattr(P, "validate_module", validate)

    def pinned_env(self, trusted_env=None, elan_home=None, **kw):
        self.log.append(("pinned_env", kw))
        if isinstance(self.env_error, Exception):
            raise self.env_error
        return self.pinned

    env_error = None

    def build(self, text, module, *, workdir, search, prefix, lean, timeout, memory_mb=None, runner=None):
        kind = module.rsplit("_", 1)[1].lower()
        assert workdir.is_dir() and not (workdir / "src").exists()
        self.log.append(("build", kind))
        self.builds.append({"module": module, "text": text, "search": list(search), "lean": lean, "workdir": workdir})
        rc = self.build_rc.get((self.rung, kind), 0)
        if isinstance(rc, BaseException):
            raise rc
        (workdir / "build").mkdir()
        olean = workdir / "build" / f"{module}.olean"
        if rc == 0:
            olean.write_bytes(b"olean")
        return BuildResult(rc == 0, rc, olean, "")

    def replay(self, targets, callback_src, **kw):
        self.log.append("replay")
        self.replays.append({"targets": list(targets), "src": callback_src, **kw})
        rand = re.fullmatch(r"TpK_([0-9a-f]{16})_Stmt", targets[0]).group(1)
        make = self.replay_for.get(self.rung, good_replay)
        return make(rand)

    def source(self, events):
        """A lazy rung source: logs each emit and the namespace it was given."""
        def rungs(namespace):
            self.log.append(("namespace", namespace))
            for i, e in enumerate(events):
                self.rung = i
                self.log.append(("emitted", i))
                yield e
        return rungs


def composite_output(rand, *, tie="TIE MATCH", main_axioms="propext", closure_axioms="propext", verdict="PASS",
                     cert_const=True):
    main, stmt = f"TpK_{rand}.main", f"TpK_{rand}.stmt"
    rows = [("protocol", PROTOCOL_VERSION), ("lean_version", "4.35.0"), ("include_recursors", "true"),
            ("target", main, "theorem", "stmt"), ("closure_size", "9"), ("per_root", "TelperionK", "1"),
            ("nonlib_module", f"TpK_{rand}_Cert")]
    if cert_const:
        rows.append(("nonlib_const", f"TpK_{rand}_Cert", "TelperionK.goal.goal"))
    rows += [("absent_const", "sorryAx", "false"), ("closure_axioms", closure_axioms), ("axioms", main, main_axioms),
             ("axioms_consistent", "true"), ("verdict", verdict)]
    audit = ["@@" + ANONCE + "\t" + "\t".join(r) for r in rows]
    fp = [f"FP-BEGIN {FNONCE} {stmt}", "(stmt)", f"FP-END {FNONCE} {stmt}", f"FP-DONE {FNONCE}"]
    tag = "TR" + "0" * 32
    lines = ([f"SEC AUDIT 0 BEGIN", *audit, "SEC AUDIT 0 END", "SEC TIE 1 BEGIN", tie, "SEC TIE 1 END",
              "SEC FP 2 BEGIN"])
    out = [f"{tag}-REPLAY OK modules=[] constants=9 declared=[] axioms=[{closure_axioms}]"]
    out += [f"{tag}-{ln}" for ln in lines] + fp + [f"{tag}-SEC FP 2 END", f"{tag}-DONE"]
    output = "\n".join(out) + "\n"
    tagged = [m.group(1) for m in re.finditer(rf"(?m)^{tag}-(.*)$", output)][1:-1]
    r = ReplayResult("OK", "x", tagged, output, closure_axioms.split(","), [], "d" * 64,
                     [[f"TpK_{rand}_Tie", "olean", "c" * 64]], "e" * 64)
    r.tag = tag
    return r


def good_replay(rand):
    return composite_output(rand)


def unit(events_source, name="goal", namespace=None, expr=None, symbols=(U,), expression="1 + u"):
    return ProveUnit(name=name, expression=expression, expr=expr if expr is not None else 1 + U, symbols=symbols,
                     namespace=namespace, rungs=events_source)


def run(world, events, **kw):
    return KernelPipeline.prove(unit(world.source(events), **{k: v for k, v in kw.items() if k in (
        "name", "namespace", "expr", "symbols", "expression")}), trusted_env="/env")


@pytest.fixture
def world(monkeypatch, tmp_path):
    return World(monkeypatch, tmp_path)


# ---------------------------------------------------------------- the happy path and q-5's promises
def test_one_rung_kernel_checked(world):
    out = run(world, [ev()])
    assert out.final.status is Status.KERNEL_CHECKED and out.final.exit_code == 0 and out.final.attributed is True
    assert [a.status for a in out.attempts] == [Status.KERNEL_CHECKED]
    assert out.statement_text == "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)" and out.division_total is False
    text, block = out.reassembly
    assert "d" * 64 in text and "import TpK_" not in text and block == text.replace("import Mathlib\n", "", 1)
    assert [c["module"].rsplit("_", 1)[1] for c in out.checked_modules] == ["Stmt", "Cert", "Tie"]


def test_the_namespace_is_forced(world):
    run(world, [ev()], name="goal")
    assert ("namespace", ("TelperionK.goal",)) in world.log


def test_rand_is_drawn_after_emit_and_validate_runs_on_all_three_before_any_build(world):
    run(world, [ev()])
    log = [x for x in world.log if isinstance(x, tuple) and x[0] in ("emitted", "rand", "validate", "build")]
    assert log[0] == ("emitted", 0) and log[1][0] == "rand"
    kinds = [x[1] for x in log if x[0] == "validate"]
    first_build = next(i for i, x in enumerate(log) if x[0] == "build")
    assert sorted(kinds) == ["cert", "stmt", "tie"]
    assert all(i < first_build for i, x in enumerate(log) if x[0] == "validate")
    assert [x[1] for x in log if x[0] == "build"] == ["stmt", "cert", "tie"]


def test_the_built_texts_are_the_validated_ones(world):
    out = run(world, [ev()])
    texts = {b["module"]: b["text"] for b in world.builds}
    assert texts[f"TpK_{out.rand}_Cert"] == CERT
    assert texts[f"TpK_{out.rand}_Tie"].startswith(f"import Mathlib\nimport TpK_{out.rand}_Stmt\n")


def test_the_tie_build_sees_the_stmt_and_cert_builds(world):
    run(world, [ev()])
    s, c, t = world.builds
    assert s["search"] == ["/env/a", "/env/b"] == c["search"]
    assert t["search"] == ["/env/a", "/env/b", str(s["workdir"] / "build"), str(c["workdir"] / "build")]
    assert all(b["lean"] == "/x/bin/lean" for b in world.builds)


def test_the_replay_call(world):
    out = run(world, [ev()])
    (r,) = world.replays
    r_ = out.rand
    assert r["targets"] == [f"TpK_{r_}_Stmt", f"TpK_{r_}_Cert", f"TpK_{r_}_Tie"]
    assert r["allow_sorry"] is True and r["callback_takes_closure"] is True and r["trusted_imports"] == ["Mathlib"]
    assert r.get("allow_excepted", False) is False and r.get("excepted_for") is None
    assert r.get("allow_axioms", False) is False
    assert [Path(p).parent.name for p in r["untrusted_paths"]] == [f"TpK_{r_}_Stmt", f"TpK_{r_}_Cert",
                                                                   f"TpK_{r_}_Tie"]
    assert 'TelperionK.runSection "TIE" 1 (TelperionK.Tie.run c)' in r["src"]


def test_no_exceptions_selector_anywhere(world):
    run(world, [ev()])
    (call,) = [x for x in world.log if isinstance(x, tuple) and x[0] == "pinned_env"]
    assert call[1] == {}                                             # no allow_excepted, no excepted_for
    src = inspect.getsource(P.KernelPipeline.prove) + inspect.getsource(P._prove_rung)
    assert "excepted" not in src


def test_allow_sorry_true_only_on_the_prove_replay():
    src = inspect.getsource(P)
    assert src.count("allow_sorry=True") == 1
    assert "allow_sorry: bool = True" in inspect.getsource(P.KernelPipeline.check_built)      # K-1 unchanged


def test_no_bypass_parameter():
    # K3-5 adds `vacuity` (the injected label stage; the --kernel door always passes it, q-3) and `strict_vacuity`;
    # K4-4 adds `lock` (the door's lock policy, taken after the input and the set-up; it can only refuse, INFRA 9)
    assert list(inspect.signature(KernelPipeline.prove).parameters) == [
        "unit", "trusted_env", "manifest", "elan_home", "wrapper", "timeout", "memory_mb", "vacuity",
        "strict_vacuity", "lock"]


# ---------------------------------------------------------------- input (row 1) and set-up (3b), before any rung
@pytest.mark.parametrize("kw", [dict(namespace="Foo"), dict(name="goal x"), dict(name="_root_"),
                                dict(expr=sp.sin(U)), dict(name="a.b")])
def test_input_refused_before_anything(world, kw):
    out = run(world, [ev()], **kw)
    assert out.final.status is Status.INPUT_REFUSED and out.final.exit_code == 10
    assert out.attempts == [] and not any(isinstance(x, tuple) and x[0] in ("namespace", "pinned_env", "build")
                                          for x in world.log)


def test_setup_failure_is_infra_before_any_rung(world):
    world.env_error = ValueError("no trusted env: pass trusted_env or set TELPERION_LEAN_ENV")
    out = run(world, [ev()])
    assert out.final.status is Status.INFRA and out.final.stage == "setup" and out.final.exit_code == 9
    assert ("namespace", ("TelperionK.goal",)) not in world.log and world.builds == []


def test_setup_row_in_judge():
    v = judge(RungFacts(emitter="", setup_error="manifest mismatch"))
    assert (v.row, v.status, v.stage) == ("3b", Status.INFRA, "setup")
    assert judge(RungFacts(emitter="", input_refused="x", setup_error="y")).row == "1"


# ---------------------------------------------------------------- rows through the pipeline
def test_validate_refusal_builds_nothing(world):
    out = run(world, [ev(lean=CERT.replace("positivity", "sorry"))])
    assert (out.final.row, out.final.exit_code) == ("3", 11) and world.builds == []


def test_a_bad_tie_text_is_refused_before_any_build(world, monkeypatch):
    monkeypatch.setattr(P, "tie_tactic", lambda cls, name: "first\n  | (#eval 0)")
    out = run(world, [ev()])
    assert out.final.row == "3" and world.builds == []


def test_a_cert_theorem_not_in_the_cert_is_refused(world):
    out = run(world, [ev(theorem="other")])
    assert out.final.row == "3" and world.builds == []


def test_no_tie_tactic_is_not_tied_without_builds(world):
    out = run(world, [ev(emitter="PlantedEmitter")])
    assert (out.final.row, out.final.status) == ("3t", Status.NOT_TIED) and world.builds == []


@pytest.mark.parametrize("kind,rc,row,status", [("stmt", 1, "4", Status.GATE_ERROR), ("cert", 1, "5", Status.KERNEL_REJECTED),
                                                ("tie", 1, "6", Status.NOT_TIED), ("cert", -9, "3b", Status.INFRA),
                                                ("tie", subprocess.TimeoutExpired("lean", 9), "3b", Status.INFRA),
                                                ("stmt", OSError("no exec"), "3b", Status.INFRA)])
def test_build_failures(world, kind, rc, row, status):
    world.build_rc[(0, kind)] = rc
    out = run(world, [ev()])
    assert (out.final.row, out.final.status) == (row, status)
    order = ["stmt", "cert", "tie"]
    assert [b["module"].rsplit("_", 1)[1].lower() for b in world.builds] == order[:order.index(kind) + 1]
    assert world.replays == []


@pytest.mark.parametrize("make,row,status", [
    (lambda r: ReplayResult("FAILED", "the untrusted module declares the axiom X; refusing"), "8", Status.KERNEL_REJECTED),
    (lambda r: ReplayResult("ERROR", "cannot set up the replay: manifest mismatch"), "3b", Status.INFRA),
    (lambda r: ReplayResult("ERROR", "lean exited 1: 'x'"), "9", Status.GATE_ERROR),
    (lambda r: composite_output(r, tie="TIE MISMATCH main is not a theorem"), "10", Status.GATE_ERROR),
    (lambda r: composite_output(r, main_axioms="sorryAx", closure_axioms="sorryAx"), "11", Status.AXIOMS_UNCLEAN),
    (lambda r: composite_output(r, closure_axioms="propext,sorryAx"), "11b", Status.AXIOMS_UNCLEAN),
    (lambda r: composite_output(r, verdict="FAIL"), "12", Status.GATE_ERROR),
])
def test_replay_rows(world, make, row, status):
    world.replay_for[0] = make
    out = run(world, [ev()])
    assert (out.final.row, out.final.status) == (row, status)


def test_attributed_false_is_still_checked(world):
    world.replay_for[0] = lambda r: composite_output(r, cert_const=False)
    out = run(world, [ev()])
    assert out.final.status is Status.KERNEL_CHECKED and out.final.attributed is False


# ---------------------------------------------------------------- rungs (T-7, m-1)
def test_a_passing_rung_stops_the_ladder(world):
    out = run(world, [ev(), ev(emitter="SOSEmitter")])
    assert [a.emitter for a in out.attempts] == ["DirectPolyaEmitter"]
    assert ("emitted", 1) not in world.log                            # rung 2 never even emitted


def test_a_later_rung_after_a_kernel_failure(world):
    world.build_rc[(0, "tie")] = 1
    out = run(world, [ev(), ev(emitter="SOSEmitter")])
    assert [(a.emitter, a.status) for a in out.attempts] == [("DirectPolyaEmitter", Status.NOT_TIED),
                                                            ("SOSEmitter", Status.KERNEL_CHECKED)]
    assert out.final.emitter == "SOSEmitter" and out.final.exit_code == 0


def test_no_rung_passes_the_first_rungs_status(world):
    world.build_rc[(0, "tie")] = 1
    world.build_rc[(1, "cert")] = 1
    out = run(world, [ev(), ev(emitter="SOSEmitter")])
    assert [a.status for a in out.attempts] == [Status.NOT_TIED, Status.KERNEL_REJECTED]
    assert out.final is out.attempts[0]


def test_infra_stops_the_rungs(world):
    world.build_rc[(0, "tie")] = 1
    world.build_rc[(1, "stmt")] = -9
    out = run(world, [ev(), ev(emitter="SOSEmitter"), ev(emitter="RationalSOSEmitter")])
    assert [a.status for a in out.attempts] == [Status.NOT_TIED, Status.INFRA]
    assert out.final.status is Status.INFRA and ("emitted", 2) not in world.log


def test_infra_on_the_first_rung_stops_at_once(world):
    world.replay_for[0] = lambda r: ReplayResult("ERROR", "replay did not finish: timed out")
    out = run(world, [ev(), ev(emitter="SOSEmitter")])
    assert [a.status for a in out.attempts] == [Status.INFRA] and ("emitted", 1) not in world.log


def test_an_emit_gate_error_then_a_passing_rung(world):
    out = run(world, [RungEvent(emitter="DirectPolyaEmitter", stage_error=("emit", "LintError", "x")), ev(
        emitter="SOSEmitter")])
    assert [(a.row, a.status) for a in out.attempts] == [("2", Status.GATE_ERROR), ("14", Status.KERNEL_CHECKED)]
    assert out.final.exit_code == 0


def test_the_first_kernel_stage_status_wins_over_an_earlier_emit_error(world):
    world.build_rc[(1, "cert")] = 1
    out = run(world, [RungEvent(emitter="DirectPolyaEmitter", stage_error=("emit", "LintError", "x")),
                      ev(emitter="SOSEmitter")])
    assert out.final.status is Status.KERNEL_REJECTED


def test_only_emit_errors_give_gate_error(world):
    out = run(world, [RungEvent(emitter="DirectPolyaEmitter", stage_error=("certify", "KeyError", "x"))])
    assert (out.final.row, out.final.exit_code) == ("2", 11)


def test_certify_refusals_are_not_attempts_and_nothing_emitted_is_none(world):
    out = run(world, [RungEvent(emitter="DirectPolyaEmitter", refused="CertificationError")])
    assert out.final is None and out.attempts == [] and out.refusals == [("DirectPolyaEmitter", "CertificationError")]


# ---------------------------------------------------------------- the ledger
def test_rejected_and_not_tied_attempts_go_to_the_ledger(world, monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    world.build_rc[(0, "tie")] = 1
    world.build_rc[(1, "cert")] = 1
    run(world, [ev(), ev(emitter="SOSEmitter")], expression="1 + u")
    lines = [json.loads(ln) for ln in (tmp_path / "home" / "kernel_ledger.jsonl").read_text().splitlines()]
    assert [(e["emitter"], e["status"]) for e in lines] == [("DirectPolyaEmitter", "NOT_TIED"),
                                                           ("SOSEmitter", "KERNEL_REJECTED")]
    assert lines[0]["expression"] == "1 + u" and lines[0]["symbols"] == ["u"] and lines[0]["name"] == "goal"
    assert [c["module"].rsplit("_", 1)[1] for c in lines[0]["checked_modules"]] == ["Stmt", "Cert", "Tie"]


def test_a_checked_rung_writes_no_ledger(world, monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    run(world, [ev()])
    assert not (tmp_path / "home").exists()


def test_a_ledger_write_error_changes_no_verdict(world, monkeypatch):
    def boom(entry):
        raise OSError("disk full")
    monkeypatch.setattr(P, "append_ledger", boom)
    world.build_rc[(0, "tie")] = 1
    out = run(world, [ev()])
    assert out.final.status is Status.NOT_TIED and out.ledger_errors == ["OSError: disk full"]


def test_the_build_dirs_are_temporary(world):
    run(world, [ev()])
    assert all(not b["workdir"].exists() for b in world.builds)
