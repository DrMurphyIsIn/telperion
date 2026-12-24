"""R1C backlog row 72 (bb R-511, R-513): the judge (`prove --kernel`) under a sandboxed HOME. No Lean: every row runs on
test_lean_replay._fake_env, whose `lean` is replaced by a stub that writes a marker file if it is ever executed; every
row asserts the marker is absent.

- N1: with no TELPERION_TRUSTED_MANIFEST the trusted manifest is looked for under HOME, and the judge's set-up gives
  INFRA (row 3b) when it is not there (Blocks 2 and 2b's J1/J2).
- N2: TELPERION_TRUSTED_MANIFEST wins: a refusing manifest planted at HOME's path is never read (its control shows it
  IS what HOME gives without the setting).
- N3: the manifest pins WHERE the trusted files are, not only what they hold: a byte-identical copy of the env at
  another path is refused with the original's manifest ("prefixes is"); a manifest built for the copy verifies it,
  and the path-free trusted_env_digest of the two is EQUAL (the control that a copy is the verified env); one changed
  byte makes the digests differ; a manifest built with another elan home is refused ("lean is").
- N4: the kernel lock and the ledger follow TELPERION_HOME, and without it, HOME (computed, never opened).
- N5: the real judge door, `python -m telperion prove 1/2 --kernel --json`, as a child under a sandbox HOME, with the
  parent's guarded PATH (bb g-1): exit 9 INFRA on a missing manifest and on the original's manifest with a copy; no
  shim call logged and the stub lean never run.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import conftest  # noqa: E402
from child_env import child_env  # noqa: E402
from test_lean_replay import _fake_env  # noqa: E402

from telperion import kernel_lock  # noqa: E402
from telperion.checks.lean_replay import (build_trusted_manifest, default_manifest_path, pinned_env,  # noqa: E402
                                          trusted_env_digest, verify_trusted_manifest)
from telperion.kernel import pipeline as P  # noqa: E402
from telperion.kernel import verdict as V  # noqa: E402

VAR = "TELPERION_TRUSTED_MANIFEST"


@pytest.fixture
def world(tmp_path, monkeypatch):
    """A sandbox HOME, the fake env and elan with a marker-writing stub lean, and no manifest setting."""
    env, elan = _fake_env(tmp_path)
    marker = tmp_path / "LEAN_WAS_RUN"
    lean = elan / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "lean"
    lean.write_text(f'#!/bin/sh\ntouch "{marker}"\nexit 1\n')
    lean.chmod(0o755)
    home = tmp_path / "home"
    home.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv(VAR, raising=False)
    w = {"tmp": tmp_path, "env": env, "elan": elan, "home": home, "marker": marker}
    yield w
    assert not marker.exists(), "the stub lean was executed"


def _manifest(w, env, name, elan=None) -> Path:
    out = w["tmp"] / "manifests" / name
    return build_trusted_manifest(env, out, elan_home=elan or w["elan"])


def _clone(w) -> Path:
    dst = w["tmp"] / "clone"
    shutil.copytree(w["env"], dst, symlinks=True)
    return dst


def _infra(r, *needles):
    assert not isinstance(r, tuple), "the set-up passed"
    assert (r.status.value, r.row, r.stage) == ("INFRA", "3b", "setup"), (r.status, r.row, r.stage)
    for n in needles:
        assert n in r.detail, r.detail


# ---------------------------------------------------------------- N1: the default is HOME's
def test_n1a_default_manifest_path_is_under_home(world):
    p = default_manifest_path(world["env"])
    assert p.is_relative_to(world["home"]) and p.parent.name == "trusted-manifests", p
    assert not p.is_relative_to(world["env"])


def test_n1b_setup_without_the_setting_is_infra_naming_home(world):
    r = P._setup(world["env"], None, world["elan"])
    _infra(r, "cannot set up the trusted env: no readable trusted manifest at ", str(world["home"]))


# ---------------------------------------------------------------- N2: the setting wins
def test_n2a_setup_passes_with_the_setting(world, monkeypatch):
    m = _manifest(world, world["env"], "env.json")
    assert not m.is_relative_to(world["home"]) and not m.is_relative_to(world["env"])
    monkeypatch.setenv(VAR, str(m))
    r = P._setup(world["env"], None, world["elan"])
    assert isinstance(r, tuple), getattr(r, "detail", r)
    assert r[0].root == os.path.realpath(world["env"])


def test_n2b_a_refusing_manifest_under_home_is_never_read(world, monkeypatch):
    m = _manifest(world, world["env"], "env.json")
    planted = default_manifest_path(world["env"])
    assert planted.is_relative_to(world["home"]), planted          # the file is HOME's, as N1a holds
    planted.parent.mkdir(parents=True)
    data = json.loads(m.read_text(encoding="utf-8"))
    data["toolchain"] = "leanprover/lean4:v4.99.0"
    planted.write_text(json.dumps(data), encoding="utf-8")
    monkeypatch.setenv(VAR, str(m))
    assert isinstance(P._setup(world["env"], None, world["elan"]), tuple)
    monkeypatch.delenv(VAR)                       # the control: without the setting, HOME's file is the one read
    _infra(P._setup(world["env"], None, world["elan"]), "toolchain is", str(planted))


# ---------------------------------------------------------------- N3: B2, the manifest pins WHERE
def test_n3a_the_originals_manifest_refuses_a_copy_at_another_path(world, monkeypatch):
    m = _manifest(world, world["env"], "env.json")
    clone = _clone(world)
    monkeypatch.setenv(VAR, str(m))
    _infra(P._setup(clone, None, world["elan"]), "prefixes is")


def test_n3b_the_copys_own_manifest_verifies_and_the_digests_are_equal(world, monkeypatch):
    m = _manifest(world, world["env"], "env.json")
    clone = _clone(world)
    mc = _manifest(world, clone, "clone.json")
    monkeypatch.setenv(VAR, str(mc))
    assert isinstance(P._setup(clone, None, world["elan"]), tuple)
    d_orig = trusted_env_digest(pinned_env(world["env"], world["elan"]), m)
    d_clone = trusted_env_digest(pinned_env(clone, world["elan"]), mc)
    assert d_orig == d_clone


def test_n3c_one_changed_byte_makes_the_digests_differ(world):
    m = _manifest(world, world["env"], "env.json")
    clone = _clone(world)
    olean = clone / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    olean.write_bytes(b"mX")
    mc = _manifest(world, clone, "clone.json")
    pc = pinned_env(clone, world["elan"])
    verify_trusted_manifest(pc, mc)               # the copy's manifest still verifies the copy
    assert trusted_env_digest(pinned_env(world["env"], world["elan"]), m) != trusted_env_digest(pc, mc)


def test_n3d_a_manifest_built_with_another_elan_home_is_refused(world, monkeypatch):
    clone = _clone(world)
    elan2 = world["tmp"] / "elan2"
    shutil.copytree(world["elan"], elan2, symlinks=True)
    m2 = _manifest(world, clone, "clone_elan2.json", elan=elan2)
    monkeypatch.setenv(VAR, str(m2))
    _infra(P._setup(clone, None, world["elan"]), "lean is")


# ---------------------------------------------------------------- N4: the lock and the ledger
def test_n4a_lock_dir_follows_telperion_home(world, monkeypatch):
    th = world["tmp"] / "th"
    monkeypatch.setenv("TELPERION_HOME", str(th))
    assert kernel_lock.lock_dir() == str(th)


def test_n4b_without_telperion_home_the_lock_and_ledger_follow_home(world, monkeypatch):
    monkeypatch.delenv("TELPERION_HOME", raising=False)
    monkeypatch.delenv("TELPERION_KERNEL_LEDGER", raising=False)
    assert kernel_lock.lock_dir() == str(world["home"] / ".telperion")
    assert V.ledger_path() == world["home"] / ".telperion" / "kernel_ledger.jsonl"      # computed, not opened
    assert not (world["home"] / ".telperion").exists()


# ---------------------------------------------------------------- N5: the real door as a child (bb g-1)
def _shim_dir() -> Path:
    return conftest._sandbox / "home" / ".elan" / "bin"


def _root_logs() -> set[str]:
    return {p.name for p in Path(conftest.__file__).resolve().parents[1].glob("nolake_blocked_calls_*.log")}


def _judge_child(world, lean_env: Path, manifest: Path | None) -> dict:
    if not conftest.GUARD_ACTIVE:
        pytest.skip("--lean-block: the no-lake guard is off by design")
    shim = _shim_dir()
    tool_dirs = [d for d in os.environ["PATH"].split(os.pathsep) if d and conftest._clean_path(d) == ""]
    assert tool_dirs == [str(shim)], tool_dirs
    env = child_env(HOME=str(world["home"]), TELPERION_HOME=str(world["tmp"] / "th"),
                    TELPERION_LEAN_ENV=str(lean_env), ELAN_HOME=str(world["elan"]))
    env.pop(VAR, None)
    if manifest is not None:
        env[VAR] = str(manifest)
    assert (VAR in env) == (manifest is not None)
    assert env["PATH"] == os.environ["PATH"]
    calls0, logs0 = conftest.blocked_calls(conftest._log), _root_logs()
    p = subprocess.run([sys.executable, "-m", "telperion", "prove", "1/2", "--kernel", "--json"], cwd=world["tmp"],
                       env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120)
    assert conftest.blocked_calls(conftest._log) == calls0 and _root_logs() == logs0
    assert p.returncode == 9, (p.returncode, p.stdout[-500:], p.stderr[-500:])
    return json.loads(p.stdout)


def test_n5a_the_judge_without_a_manifest_setting_is_infra_naming_home(world):
    j = _judge_child(world, world["env"], None)
    assert j["verdict"] == "INFRA" and j["kernel_stage"] == "setup"
    assert "no readable trusted manifest at " in j["detail"] and str(world["home"]) in j["detail"], j["detail"]


def test_n5b_the_judge_with_the_originals_manifest_and_a_copy_is_infra_prefixes(world):
    m = _manifest(world, world["env"], "env.json")
    clone = _clone(world)
    j = _judge_child(world, clone, m)
    assert j["verdict"] == "INFRA" and j["kernel_stage"] == "setup"
    assert "prefixes is" in j["detail"], j["detail"]
