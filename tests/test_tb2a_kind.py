"""Track B, B-2a (B2_SHEET v0.2 with k-7' as ruled; RED expectation v0.4): the kind of input is declared.

Each place that starts Lean on its caller's text takes a required `input_kind`, tested by confine.kind_of, which
fails closed: OWN only on `is InputKind.OWN`, FOREIGN only on `is InputKind.FOREIGN`, TypeError on anything else
(a str of either value included, since InputKind is a str Enum). FOREIGN at P5 (verify_lean, measure_heartbeats)
goes to run_confined with LEAN_PATH built from pinned_env (no lake, no lakefile read); FOREIGN at P6 (LeanServer)
and P13 (run_closure_audit's direct mode) is refused with F-CLOSED before any spawn; OWN keeps today's path.

Every row here runs on fakes and starts nothing. The rows in group C state their real reach: pinned_env and the
door's own checks (_env, _check_roots, _check_path_values) run as they are; only the backend (confine._backend_for)
and the platform are replaced. The Linux rows of B-2a are in tests/test_tb3_controls.py (H-1, H-2).
"""
from __future__ import annotations

import ast
import json
import os
import subprocess
import types
from pathlib import Path

import pytest

from telperion import confine as C

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
#: the repository's pinned toolchain (sandbox-controls.yml :46)
PINNED = "leanprover/lean4:v4.35.0"
BAD_KINDS = ("foreign", "own", None, 1)
KIND_MSG = r"InputKind"                     # kind_of's message names InputKind; Python's keyword errors do not


# ----------------------------------------------------------------------------------------------- the seams
class SpawnReached(BaseException):
    """BaseException, so no `except Exception` in src can swallow it."""


def _boom(*a, **k):
    raise SpawnReached(f"a spawn seam was reached: {a[:1]!r}")


@pytest.fixture
def no_spawn(monkeypatch):
    """subprocess.run, subprocess.Popen and the door's run_confined all fail the test if called."""
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    monkeypatch.setattr(C, "run_confined", _boom)


class FakeBackend:
    def __init__(self, result=None):
        self.plans = []
        self.checks = []
        self.result = result or C.ConfinedResult(exit=0, stdout="", stderr="", ended_by=None, no_survivor=True)

    def self_check(self, *, toolchain, elaborate_mb):
        self.checks.append((toolchain, elaborate_mb))
        return []

    def run(self, plan):
        self.plans.append(plan)
        return self.result


@pytest.fixture
def linux_fake(monkeypatch):
    """C's reach: the real door with its real checks; only the platform and the backend are replaced."""
    fake = FakeBackend()
    monkeypatch.setattr(C.platform, "system", lambda: "Linux")
    monkeypatch.setattr(C, "_backend_for", lambda system: fake)
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    return fake


def _tc_dir(elan: Path, toolchain: str = PINNED) -> Path:
    return elan / "toolchains" / toolchain.replace("/", "--").replace(":", "---")


def make_env(tmp: Path, monkeypatch, *, packages=("mathlib",), own=True, manifest="default",
             toolchain=PINNED, install=True) -> Path:
    """A built env, faked: lean-toolchain, a lake-manifest.json of ours, one package build dir per package, the own
    build dir; ELAN_HOME at a tmp elan tree whose toolchain dir has bin/lean (executable) and lib/lean."""
    env = tmp / "env"
    env.mkdir(parents=True, exist_ok=True)
    (env / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    for p in packages:
        (env / ".lake" / "packages" / p / ".lake" / "build" / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    if own:
        (env / ".lake" / "build" / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    if manifest == "default":
        manifest = {"version": "1.1.0", "packagesDir": ".lake/packages",
                    "packages": [{"type": "git", "name": p, "url": "https://example.invalid/x", "rev": "0" * 40}
                                 for p in packages]}
    if manifest is not None:
        (env / "lake-manifest.json").write_text(json.dumps(manifest) if not isinstance(manifest, str) else manifest,
                                                encoding="utf-8")
    elan = tmp / "elan"
    if install:
        tc = _tc_dir(elan, toolchain)
        (tc / "bin").mkdir(parents=True, exist_ok=True)
        (tc / "lib" / "lean").mkdir(parents=True, exist_ok=True)
        lean = tc / "bin" / "lean"
        lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        lean.chmod(0o755)
    else:
        elan.mkdir(parents=True, exist_ok=True)
    monkeypatch.setenv("ELAN_HOME", str(elan))
    monkeypatch.delenv("TELPERION_LEAN_ENV", raising=False)
    return env


# --------------------------------------------------------------------------- the 15 functions, minimal calls
def _adapter():
    return types.SimpleNamespace(
        emitter_name="fake", label="a fake adapter", imports_line="import Mathlib", prelude="", allow_axioms=(),
        make_false_cert=lambda: None, make_true_cert=lambda: None,
        emit_call=lambda cert, name: f"theorem {name} : True := trivial")


def _calls(env_dir):
    from telperion import (cert_meta, closure_audit, gap_fill, negative_control, negative_control_harness, repair,
                           signature_gate, simplify, statement_match, verify)
    from telperion.gap_fill import Gap
    from telperion.lean_server import LeanServer
    spec = closure_audit.AuditSpec(imports=("Foo.Bar",), targets=("Foo.main",))
    e = str(env_dir)
    # Each function is bound NOW (RED run 1's lesson): a later spy on the same name, set for another function's next
    # step, must never replace the function this row calls.
    vl, hb, ca = verify.verify_lean, cert_meta.measure_heartbeats, closure_audit.run_closure_audit
    akr, aka = negative_control.assert_kernel_rejects, negative_control_harness.assert_kernel_accepts
    gnc, cs = negative_control_harness.generic_negative_control, signature_gate.check_signatures
    smc, dic = statement_match.statement_match_check, statement_match.def_identity_check
    sp, ruh, vwr = simplify.simplify_proof, simplify.remove_unused_haves, repair.verify_with_repair
    fg, esg = gap_fill.fill_gap, gap_fill.extract_sorry_goals
    return {
        "verify_lean": lambda **k: vl("theorem t : True := trivial", env_dir=e, **k),
        "measure_heartbeats": lambda **k: hb("theorem t : True := trivial", env_dir=e, name="t", **k),
        "LeanServer.elaborate": lambda **k: LeanServer(e).elaborate("theorem t : True := trivial", **k),
        "run_closure_audit": lambda **k: ca(spec, e, **k),
        "assert_kernel_rejects": lambda **k: akr("theorem t : True := trivial", "t", env_dir=e, **k),
        "assert_kernel_accepts": lambda **k: aka("theorem t : True := trivial", "t", env_dir=e, **k),
        "generic_negative_control": lambda **k: gnc(_adapter(), env_dir=e, **k),
        "check_signatures": lambda **k: cs("theorem t : True := trivial", env_dir=e, expected={"t": "True"}, **k),
        "statement_match_check": lambda **k: smc({"t": "True"}, env_dir=e, **k),
        "def_identity_check": lambda **k: dic("f", "(x : Nat)", "x", env_dir=e, **k),
        "simplify_proof": lambda **k: sp("theorem t : True := trivial", env_dir=e, decls=["t"], **k),
        "remove_unused_haves": lambda **k: ruh("theorem t : True := trivial", env_dir=e, decls=["t"], **k),
        "verify_with_repair": lambda **k: vwr("theorem t : True := trivial", env_dir=e, **k),
        "fill_gap": lambda **k: fg(Gap("log79_add_fstar", "Real.log (7/9 : ℝ) + FSTAR + 1/24 ≤ 0"), env_dir=e, **k),
        "extract_sorry_goals": lambda **k: esg("theorem t : True := sorry", env_dir=e, **k),
    }


FUNCS = sorted(_calls("/nonexistent").keys())
assert len(FUNCS) == 15


def _next_step_spies(monkeypatch):
    """r-2: for each function, the next step after its kind_of call; none may be reached on a bad kind."""
    reached = []

    def spy(label):
        def f(*a, **k):
            reached.append(label)
            raise SpawnReached(label)
        return f
    import tempfile

    from telperion import negative_control, negative_control_harness, repair, signature_gate, simplify, verify
    from telperion.checks import lean_replay
    from telperion.lean_server import LeanServer
    for mod, name in ((verify, "verify_lean"), (simplify, "verify_lean"), (negative_control, "verify_lean"),
                      (signature_gate, "verify_lean"), (repair, "verify_with_repair"),
                      (negative_control, "assert_kernel_rejects"),
                      (negative_control_harness, "assert_kernel_rejects"),
                      (negative_control_harness, "assert_kernel_accepts"), (lean_replay, "pinned_env"),
                      (tempfile, "mkstemp"), (tempfile, "TemporaryDirectory"),
                      (LeanServer, "_lsp_start"), (LeanServer, "_elaborate_stdin")):
        monkeypatch.setattr(mod, name, spy(f"{getattr(mod, '__name__', mod)}.{name}"))
    return reached


# ------------------------------------------------------------------------------------- A. the door's helper
def test_A1_kind_of_returns_the_member_itself():
    assert C.kind_of(C.InputKind.OWN) is C.InputKind.OWN
    assert C.kind_of(C.InputKind.FOREIGN) is C.InputKind.FOREIGN


@pytest.mark.parametrize("bad", BAD_KINDS, ids=repr)
def test_A2_kind_of_refuses_anything_else(bad):
    with pytest.raises(TypeError, match=KIND_MSG):
        C.kind_of(bad)


def test_A3_f_closed_is_fixed_and_its_places_are_a_fixed_set():
    assert C.REFUSAL["F-CLOSED"] == "this place is closed for foreign input: {place}"
    assert C.CLOSED_SET == frozenset({"the warm server", "the closure audit's direct mode",
                                     "the mined repository's comparator"})                  # B-2c1 (P3)
    assert not any("{" in p or "}" in p for p in C.CLOSED_SET)


# ---------------------------------------------------------------------------- B. required, and fails closed
@pytest.mark.parametrize("fn", FUNCS)
def test_B1_no_kind_is_a_type_error_and_starts_nothing(fn, tmp_path, no_spawn):
    with pytest.raises(TypeError, match="input_kind"):
        _calls(tmp_path)[fn]()


@pytest.mark.parametrize("bad", BAD_KINDS, ids=repr)
@pytest.mark.parametrize("fn", FUNCS)
def test_B2_a_bad_kind_is_kind_ofs_type_error_before_any_step(fn, bad, tmp_path, no_spawn, monkeypatch):
    call = _calls(tmp_path)[fn]                             # bound before the spies are set
    reached = _next_step_spies(monkeypatch)
    with pytest.raises(TypeError, match=KIND_MSG):
        call(input_kind=bad)
    assert reached == []


# ------------------------------------------------------------------------------ C. P5 FOREIGN through the door
def _verify_foreign(env, **k):
    from telperion import verify
    return verify.verify_lean("theorem t : True := trivial", env_dir=str(env), decls=["t"],
                              input_kind=C.InputKind.FOREIGN, **k)


def test_C1_argv_is_the_pinned_lean_and_no_lake(tmp_path, monkeypatch, linux_fake):
    from telperion.checks.lean_replay import pinned_env
    env = make_env(tmp_path, monkeypatch)
    _verify_foreign(env)
    (plan,) = linux_fake.plans
    p = pinned_env(trusted_env=str(env))
    assert plan.argv == (p.lean, str(plan.scratch / "verify_input.lean"))
    assert not any("lake" in a for a in plan.argv)


def test_C2_the_roots(tmp_path, monkeypatch, linux_fake):
    import telperion.confine_bwrap as B
    env = make_env(tmp_path, monkeypatch)
    _verify_foreign(env)
    (plan,) = linux_fake.plans
    r = plan.roots
    assert r.toolchain.path.resolve() == _tc_dir(tmp_path / "elan").resolve()          # not the elan tree whole (v-9)
    assert r.env.path.resolve() == env.resolve() and r.project.path.resolve() == env.resolve()
    assert tuple(s.path for s in r.system) == tuple(Path(d) for d in B._SYSTEM_DIRS if Path(d).exists())


def test_C3_lean_path_is_the_entries_exactly(tmp_path, monkeypatch, linux_fake):
    from telperion.checks.lean_replay import pinned_env
    env = make_env(tmp_path, monkeypatch)
    _verify_foreign(env)
    (plan,) = linux_fake.plans
    assert plan.env["LEAN_PATH"] == ":".join(pinned_env(trusted_env=str(env)).entries)


def test_C3_no_entries_means_no_lean_path(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch, packages=(), own=False)
    _verify_foreign(env)
    (plan,) = linux_fake.plans
    assert "LEAN_PATH" not in plan.env


def test_C4_nothing_inherited_passes(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch)
    monkeypatch.setenv("FOO_PLANTED", "PLANTED-VALUE")
    monkeypatch.setenv("LEAN_PATH", "/planted/lean/path")
    _verify_foreign(env)
    (plan,) = linux_fake.plans
    assert set(plan.env) <= {"PATH", "HOME", "LANG", "TZ", "LEAN_PATH"}
    values = " ".join(plan.env.values())
    assert "PLANTED-VALUE" not in values and "/planted/lean/path" not in values
    assert str(tmp_path / "elan") not in plan.env.get("HOME", "")


def test_C5_the_text_is_in_the_scratch(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch)
    seen = {}

    def run(plan):
        f = Path(plan.argv[1])
        seen["inside"] = f.resolve().is_relative_to(Path(plan.scratch).resolve())
        seen["text"] = f.read_text(encoding="utf-8")
        linux_fake.plans.append(plan)
        return linux_fake.result
    monkeypatch.setattr(linux_fake, "run", run)
    _verify_foreign(env)
    assert seen["inside"] and seen["text"] == "theorem t : True := trivial\n#print axioms t\n"


def test_C6_one_door_call_and_never_the_e2big_retry(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch)
    linux_fake.result = C.ConfinedResult(exit=1, stdout="could not execute external process", stderr="",
                                         ended_by=None, no_survivor=True)
    _verify_foreign(env)                                  # subprocess.run is _boom: :294 and :320 unreached
    assert len(linux_fake.plans) == 1


def test_C7_the_result_reads_as_the_cold_paths_parse(tmp_path, monkeypatch, linux_fake):
    from telperion import verify
    env = make_env(tmp_path, monkeypatch)
    out = "x.lean:1:0: error: unknown identifier 'foo'\n"
    linux_fake.result = C.ConfinedResult(exit=1, stdout=out, stderr="", ended_by=None, no_survivor=True)
    r = _verify_foreign(env)
    want = verify._parse_output(out, 1, decls=["t"], permitted=verify._MATHLIB_AXIOMS)
    assert (r.okay, r.errors, r.axioms_clean) == (want["okay"], want["errors"], want["axioms_clean"])
    assert r.path == "confined"


def test_C7_an_ending_is_named(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch)
    linux_fake.result = C.ConfinedResult(exit=None, stdout="", stderr="", ended_by="timeout", no_survivor=True)
    r = _verify_foreign(env)
    assert r.okay is False and any("timeout" in str(e) for e in r.errors) and r.path == "confined"


def test_C8_the_env_is_the_argument_not_the_variable(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch)
    other = make_env(tmp_path / "other", monkeypatch, packages=("otherpkg",))
    monkeypatch.setenv("TELPERION_LEAN_ENV", str(other))
    _verify_foreign(env)
    (plan,) = linux_fake.plans
    assert plan.roots.env.path.resolve() == env.resolve()
    assert "otherpkg" not in plan.env.get("LEAN_PATH", "")


@pytest.mark.parametrize("case", ["below_floor", "unreadable", "wrong_form", "not_installed"])
def test_C9_pinned_envs_refusals_reach_the_caller(case, tmp_path, monkeypatch, linux_fake):
    if case == "below_floor":
        env = make_env(tmp_path, monkeypatch, toolchain="leanprover/lean4:v4.20.0")
    elif case == "not_installed":
        env = make_env(tmp_path, monkeypatch, install=False)
    else:
        env = make_env(tmp_path, monkeypatch)
        (env / "lean-toolchain").unlink()
        if case == "unreadable":
            (env / "lean-toolchain").mkdir()
        else:
            (env / "lean-toolchain").write_text("not a toolchain\n", encoding="utf-8")
    with pytest.raises(ValueError):
        _verify_foreign(env)
    assert linux_fake.plans == []


def test_C10_a_package_outside_the_env_is_refused(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch, packages=("mathlib",))
    outside = tmp_path / "outside" / "lib"
    outside.mkdir(parents=True)
    evil = env / ".lake" / "packages" / "evil" / ".lake" / "build" / "lib"
    evil.mkdir(parents=True)
    (evil / "lean").symlink_to(outside, target_is_directory=True)
    m = json.loads((env / "lake-manifest.json").read_text())
    m["packages"].append({"type": "git", "name": "evil", "url": "https://example.invalid/e", "rev": "1" * 40})
    (env / "lake-manifest.json").write_text(json.dumps(m))
    with pytest.raises(C.ConfineRefused) as e:
        _verify_foreign(env)
    assert e.value.code == "F-ROOT" and linux_fake.plans == []


def test_C11a_verify_lean_on_macos_is_f_mac(tmp_path, monkeypatch):
    env = make_env(tmp_path, monkeypatch)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")      # the real door, which refuses first on Darwin
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    with pytest.raises(C.ConfineRefused) as e:
        _verify_foreign(env)
    assert e.value.code == "F-MAC"


def _hb_foreign(env):
    from telperion import cert_meta
    return cert_meta.measure_heartbeats("theorem t : True := trivial", env_dir=str(env), name="t",
                                        input_kind=C.InputKind.FOREIGN)


def test_C11b_measure_heartbeats_on_macos_raises_and_is_never_none(tmp_path, monkeypatch):
    env = make_env(tmp_path, monkeypatch)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    monkeypatch.setattr(subprocess, "run", _boom)
    with pytest.raises(C.ConfineRefused) as e:
        _hb_foreign(env)
    assert e.value.code == "F-MAC"


def test_C11c_measure_heartbeats_missing_env_raises_and_is_never_none(tmp_path, monkeypatch, linux_fake):
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    with pytest.raises(ValueError):
        _hb_foreign(tmp_path / "no-such-env")
    assert linux_fake.plans == []


def test_C12_measure_heartbeats_foreign_has_the_same_shape(tmp_path, monkeypatch, linux_fake):
    from telperion.checks.lean_replay import pinned_env
    env = make_env(tmp_path, monkeypatch)
    seen = {}

    def run(plan):
        seen["text"] = Path(plan.argv[1]).read_text(encoding="utf-8")
        seen["inside"] = Path(plan.argv[1]).resolve().is_relative_to(Path(plan.scratch).resolve())
        linux_fake.plans.append(plan)
        return C.ConfinedResult(exit=0, stdout="info: Used 42 heartbeats\n", stderr="", ended_by=None,
                                no_survivor=True)
    monkeypatch.setattr(linux_fake, "run", run)
    _hb_foreign(env)
    (plan,) = linux_fake.plans
    p = pinned_env(trusted_env=str(env))
    assert plan.argv[0] == p.lean and not any("lake" in a for a in plan.argv)
    assert plan.env["LEAN_PATH"] == ":".join(p.entries)
    assert seen["inside"] and "#count_heartbeats in" in seen["text"]


def test_C13_the_warm_server_is_never_touched_for_foreign(tmp_path, monkeypatch, linux_fake):
    class Tripwire:
        def __getattribute__(self, name):
            raise SpawnReached(f"the server was touched: {name}")
    env = make_env(tmp_path, monkeypatch)
    r = _verify_foreign(env, server=Tripwire())
    assert r.path == "confined" and len(linux_fake.plans) == 1


def _manifest_case(case, tmp_path, monkeypatch):
    if case == "a_missing":
        return make_env(tmp_path, monkeypatch, manifest=None)
    if case == "b_form":
        return make_env(tmp_path, monkeypatch, manifest="{not json")
    if case == "b_form_no_list":
        return make_env(tmp_path, monkeypatch, manifest={"version": "1.1.0"})
    if case == "c_packages_dir":
        return make_env(tmp_path, monkeypatch, manifest={"version": "1.1.0", "packagesDir": "vendor",
                                                         "packages": []})
    if case == "d_path":
        env = make_env(tmp_path, monkeypatch, packages=())
        (env / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
            "packages": [{"type": "path", "name": "sib", "dir": "../sib"}]}))
        return env
    if case == "e1_not_plain":
        env = make_env(tmp_path, monkeypatch, packages=())
        (env / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
            "packages": [{"type": "git", "name": "../..", "url": "https://example.invalid/x", "rev": "0" * 40}]}))
        return env
    if case == "e2_unbuilt":
        env = make_env(tmp_path, monkeypatch, packages=())
        (env / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
            "packages": [{"type": "git", "name": "unbuilt", "url": "https://example.invalid/x", "rev": "0" * 40}]}))
        return env
    raise AssertionError(case)


_C14_WHY = {"a_missing": "it is missing or unreadable", "b_form": "it is not the expected form",
            "b_form_no_list": "it is not the expected form",
            "c_packages_dir": "its packages dir is not .lake/packages",
            "d_path": "a path package is not under .lake/packages",
            "e1_not_plain": "a package name is not a plain name",
            "e2_unbuilt": "a package is not built under .lake/packages"}


@pytest.mark.parametrize("case", ["a_missing", "b_form", "b_form_no_list", "c_packages_dir", "d_path", "e1_not_plain",
                                  "e2_unbuilt"])
def test_C14_the_manifest_refuses_what_the_glob_cannot_see(case, tmp_path, monkeypatch, linux_fake):
    env = _manifest_case(case, tmp_path, monkeypatch)
    with pytest.raises(C.ConfineRefused) as e:
        _verify_foreign(env)
    assert e.value.code == "F-ROOT"
    assert e.value.reason == C.REFUSAL["F-ROOT"].format(name="lake-manifest", why=_C14_WHY[case])
    assert linux_fake.plans == []


def test_C14_f_an_empty_package_list_is_accepted(tmp_path, monkeypatch, linux_fake):
    env = make_env(tmp_path, monkeypatch, packages=())
    _verify_foreign(env)
    assert len(linux_fake.plans) == 1


# ------------------------------------------------------------------------------------------- D. OWN unchanged
class _Recorder:
    def __init__(self):
        self.calls = []

    def run(self, argv, **kw):
        self.calls.append((list(argv), kw))
        return subprocess.CompletedProcess(argv, 0, "", "")


@pytest.fixture
def recorder(monkeypatch):
    rec = _Recorder()
    monkeypatch.setattr(subprocess, "run", rec.run)
    monkeypatch.setattr(C, "run_confined", _boom)
    return rec


def test_D1_verify_lean_own_is_todays_cold_path(tmp_path, recorder):
    from telperion import verify
    r = verify.verify_lean("theorem t : True := trivial", env_dir=str(tmp_path), input_kind=C.InputKind.OWN)
    (argv, kw), = recorder.calls
    assert argv[:3] == ["lake", "env", "lean"] and kw["cwd"] == str(tmp_path)
    assert r.path == "cold"


def test_D2_verify_lean_own_with_a_server_is_warm(tmp_path, recorder):
    from telperion import verify
    server = types.SimpleNamespace(available=lambda: True, elaborate=lambda body, **k: ("", 0))
    r = verify.verify_lean("theorem t : True := trivial", env_dir=str(tmp_path), server=server,
                           input_kind=C.InputKind.OWN)
    assert r.path == "warm" and recorder.calls == []


def test_D3_measure_heartbeats_own_is_todays_argv(tmp_path, recorder):
    from telperion import cert_meta
    cert_meta.measure_heartbeats("theorem t : True := trivial", env_dir=str(tmp_path), name="t",
                                 input_kind=C.InputKind.OWN)
    (argv, kw), = recorder.calls
    assert argv[:3] == ["lake", "env", "lean"] and kw["cwd"] == str(tmp_path)


def test_D4_lean_server_own_is_todays_argv(tmp_path, monkeypatch, recorder):
    from telperion.lean_server import LeanServer
    popened = []

    def popen(argv, **kw):
        popened.append(list(argv))
        raise OSError("no LSP in this row")                           # _lsp_start falls back to --stdin
    monkeypatch.setattr(subprocess, "Popen", popen)
    LeanServer(tmp_path).elaborate("theorem t : True := trivial", input_kind=C.InputKind.OWN)
    assert popened == [["lake", "env", "lean", "--server"]]
    assert recorder.calls[0][0] == ["lake", "env", "lean", "--stdin"]


def test_D5_run_closure_audit_own_is_todays_cmd(tmp_path, recorder):
    from telperion import closure_audit
    spec = closure_audit.AuditSpec(imports=("Foo.Bar",), targets=("Foo.main",))
    closure_audit.run_closure_audit(spec, tmp_path, input_kind=C.InputKind.OWN)
    (argv, kw), = recorder.calls
    assert argv[:3] == ["lake", "env", "lean"] and kw["cwd"] == str(tmp_path)


# ---------------------------------------------------------------------------------------------- E. CLOSED
def test_E1_the_warm_server_is_closed_for_foreign(tmp_path, no_spawn):
    from telperion.lean_server import LeanServer
    with pytest.raises(C.ConfineRefused) as e:
        LeanServer(tmp_path).elaborate("theorem t : True := trivial", input_kind=C.InputKind.FOREIGN)
    assert e.value.code == "F-CLOSED" and e.value.reason.endswith("the warm server")


def test_E2_the_direct_audit_is_closed_before_any_file(tmp_path, no_spawn):
    from telperion import closure_audit
    spec = closure_audit.AuditSpec(imports=("Foo.Bar",), targets=("Foo.main",))
    with pytest.raises(C.ConfineRefused) as e:
        closure_audit.run_closure_audit(spec, tmp_path, input_kind=C.InputKind.FOREIGN)
    assert e.value.code == "F-CLOSED" and e.value.reason.endswith("the closure audit's direct mode")
    assert list(tmp_path.iterdir()) == []


def test_E3_legacy_import_is_refused(tmp_path, no_spawn, capsys):
    from telperion.cli import main
    rc = main(["audit-closure", "--legacy-import", "--project", str(tmp_path), "--import", "Foo.Bar",
               "--target", "Foo.main"])
    assert rc == 2
    assert C.REFUSAL["F-CLOSED"].format(place="the closure audit's direct mode") in capsys.readouterr().out


# ------------------------------------------------------------------------------- F. who passes which kind
def _kind_kw(call: ast.Call):
    for kw in call.keywords:
        if kw.arg == "input_kind":
            return ast.unparse(kw.value)
    return None


#: bb s-1 (RULING_B2A_F3_IDENTITY_SKIP): the wrappers' calls of kernel/identity's own same-named functions. Those take
#: `run` (the wrapper's bound verify_lean) and no kind, and kernel/identity is not edited (k-5); F-5 holds their kind
#: behaviourally. An exact set, not a pattern, so a future `_identity.<another of the 15>(...)` is still read.
IDENTITY_RUNNERS = frozenset({("signature_gate.py", "check_signatures"),
                              ("statement_match.py", "statement_match_check"),
                              ("statement_match.py", "def_identity_check")})


def _identity_runner(rel: str, call: ast.Call) -> bool:
    f = call.func
    return (isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id == "_identity"
            and (rel, f.attr) in IDENTITY_RUNNERS and any(k.arg == "run" for k in call.keywords))


def _src_calls(*, skipped=None):
    """(file, line, function name, the input_kind keyword's text) for every src call of the 15 by name, less the
    IDENTITY_RUNNERS calls, which go to `skipped` when it is a list."""
    out = []
    names = {n.split(".")[-1] for n in FUNCS}
    for p in sorted(SRC.rglob("*.py")):
        rel = p.relative_to(SRC).as_posix()
        for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
            if isinstance(n, ast.Call):
                f = n.func
                name = f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else "")
                if name in names:
                    if _identity_runner(rel, n):
                        if skipped is not None:
                            skipped.append((rel, name))
                        continue
                    out.append((rel, n.lineno, name, _kind_kw(n)))
    return out


DOORS = {("simplify.py", "simplify_proof"), ("gap_fill.py", "fill_gap"), ("verify.py", "verify_lean"),
         ("cli.py", "run_closure_audit")}


@pytest.mark.parametrize("door", sorted(DOORS))
def test_F1_each_door_passes_foreign(door):
    got = [c for c in _src_calls() if (c[0], c[2]) == door]
    assert got and all(c[3] == "InputKind.FOREIGN" for c in got), got


def test_F2_own_is_passed_only_where_the_text_is_ours():
    own = sorted((c[0], c[2]) for c in _src_calls() if c[3] == "InputKind.OWN")
    # B-2c1 (Q-2, bb s-2): the evolve kernel check's text is the emitter's own, rendered whole from a certified family
    assert own == [("evolve/kernel.py", "verify_lean"), ("lean_server.py", "elaborate"),
                   ("negative_control.py", "assert_kernel_rejects")], own


def test_F3_every_other_call_passes_the_callers_kind():
    bad = [c for c in _src_calls()
           if (c[0], c[2]) not in DOORS and c[3] not in ("input_kind", "InputKind.OWN")]
    assert bad == [], bad


def test_F3b_the_skipped_identity_calls_are_exactly_the_three():
    """bb s-2: green by construction; listed with the TABLE rows."""
    skipped = []
    _src_calls(skipped=skipped)
    assert sorted(skipped) == sorted(IDENTITY_RUNNERS), skipped


def _spy_verify(monkeypatch):
    from telperion import negative_control, signature_gate, simplify, verify
    kinds = []

    def spy(content, *, input_kind, **kw):
        kinds.append(input_kind)
        return verify.VerifyResult(okay=False, axioms_clean=False)
    for mod in (verify, simplify, negative_control, signature_gate):
        monkeypatch.setattr(mod, "verify_lean", spy)
    return kinds


def test_F4_fill_gaps_kind_reaches_both_verify_calls(tmp_path, monkeypatch, no_spawn):
    from telperion import gap_fill, repair
    from telperion.gap_fill import Gap
    kinds = _spy_verify(monkeypatch)
    monkeypatch.setattr(repair, "repair_lean", lambda content: (content + "\n", [("a", "b", 1)]))
    gap_fill.fill_gap(Gap("log79_add_fstar", "Real.log (7/9 : ℝ) + FSTAR + 1/24 ≤ 0"), env_dir=str(tmp_path),
                      input_kind=C.InputKind.FOREIGN)
    assert kinds == [C.InputKind.FOREIGN, C.InputKind.FOREIGN]


@pytest.mark.parametrize("fn", ["check_signatures", "statement_match_check", "def_identity_check"])
def test_F5_each_wrappers_kind_reaches_verify_lean(fn, tmp_path, monkeypatch, no_spawn):
    for kind in (C.InputKind.OWN, C.InputKind.FOREIGN):
        kinds = _spy_verify(monkeypatch)
        try:
            _calls(tmp_path)[fn](input_kind=kind)
        except (AttributeError, KeyError, TypeError, ValueError):
            pass                                          # the spy's bare result may not satisfy the check's reading
        assert kinds and set(kinds) == {kind}, (fn, kind, kinds)


@pytest.mark.parametrize("fn", ["assert_kernel_rejects", "assert_kernel_accepts", "generic_negative_control"])
def test_F6_the_negative_controls_pass_their_kind_on(fn, tmp_path, monkeypatch, no_spawn):
    for kind in (C.InputKind.OWN, C.InputKind.FOREIGN):
        kinds = _spy_verify(monkeypatch)
        _calls(tmp_path)[fn](input_kind=kind)
        assert kinds and set(kinds) == {kind}, (fn, kind, kinds)


# ----------------------------------------------------------------- I. the module doors' refusals (bb t-2, green 1)
_DOOR_TEXT = {"verify": "theorem t : True := trivial\n", "simplify": "theorem t : True := trivial\n",
              "gap_fill": "theorem g7 : Real.log (7/4 : ℝ) ≤ 4 * FSTAR := by sorry\n"}


def _door_main(name):
    import importlib
    return importlib.import_module(f"telperion.{name}")._main


def _run_door(name, env, tmp_path, capsys):
    f = tmp_path / "input.lean"
    f.write_text(_DOOR_TEXT[name], encoding="utf-8")
    argv = [str(f), "--env", str(env)] + (["--decl", "t"] if name != "gap_fill" else [])
    rc = _door_main(name)(argv)                       # a traceback would fail the row here
    return rc, capsys.readouterr().out


@pytest.mark.parametrize("name", ["verify", "simplify", "gap_fill"])
def test_I1_each_door_prints_one_refusal_line_and_returns_2(name, tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    # refused by the door on Darwin (F-MAC), with a valid env
    env = make_env(tmp_path / "mac", monkeypatch)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    rc, out = _run_door(name, env, tmp_path, capsys)
    lines = [ln for ln in out.splitlines() if ln.startswith(f"{name}: refused:")]
    assert rc == 2 and len(lines) == 1 and "F-MAC" in lines[0], out
    # refused by pinned_env (no such env), on any platform
    rc, out = _run_door(name, tmp_path / "no-such-env", tmp_path, capsys)
    lines = [ln for ln in out.splitlines() if ln.startswith(f"{name}: refused:")]
    assert rc == 2 and len(lines) == 1, out


def test_I2_gap_fill_never_reads_a_refusal_as_a_skip(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    env = make_env(tmp_path / "mac", monkeypatch)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    for e in (env, tmp_path / "no-such-env"):
        rc, out = _run_door("gap_fill", e, tmp_path, capsys)
        assert rc == 2 and "[skip]" not in out, out


def test_I3_foreign_env_refused_is_a_value_error_with_pinned_envs_message(tmp_path, monkeypatch):
    from telperion import verify
    from telperion.checks.lean_replay import pinned_env
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    missing = tmp_path / "no-such-env"
    with pytest.raises(ValueError) as want:
        pinned_env(trusted_env=str(missing))
    assert issubclass(verify.ForeignEnvRefused, ValueError)
    with pytest.raises(verify.ForeignEnvRefused) as got:
        verify._foreign_setup(missing)
    assert str(got.value) == str(want.value)
