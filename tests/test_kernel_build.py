"""K-0b C8: kernel/build.py's build_module is fingerprint._compile_body generalized; fingerprint calls it. No behaviour
change: the rendered command (prefix, `env`, LEAN_PATH, the pinned lean, --memory, -R/-o, the source), the scrubbed
environment, the cwd and the timeout are byte-identical to what _compile_body passed to run_lean before, checked here
against a fake run_lean through BOTH entry points; and the errors are the same."""
from __future__ import annotations

import os
from pathlib import Path

import pytest

from telperion.checks import build as checks_build
from telperion.checks import fingerprint
from telperion.kernel import build


def _expected(cdir: Path, module: str, search, prefix, lean, memory_mb):
    """The argv _compile_body rendered at 45533c3e (fingerprint.py l.647-649), written out."""
    mem = [f"--memory={int(memory_mb)}"] if memory_mb else []
    return [*prefix, "env", f"LEAN_PATH={os.pathsep.join(search)}", lean, *mem, "-R", str(cdir / "src"), "-o",
            str(cdir / "build" / f"{module}.olean"), str(cdir / "src" / f"{module}.lean")]


@pytest.fixture
def fake_run_lean(monkeypatch):
    calls = []

    def fake(argv, cwd, timeout, env=None):
        calls.append((list(argv), Path(cwd), timeout, dict(env)))
        olean = Path(argv[argv.index("-o") + 1])
        olean.write_bytes(b"olean")
        return 0, "ok"
    monkeypatch.setattr(checks_build, "run_lean", fake)
    monkeypatch.setattr(fingerprint, "run_lean", fake)          # _compile_body passes fingerprint's runner
    monkeypatch.setenv("LEAN_PATH", "/should/be/scrubbed")
    monkeypatch.setenv("LEANFOO", "x")
    return calls


@pytest.mark.parametrize("memory_mb", [8192, None])
@pytest.mark.parametrize("entry", ["build_module", "_compile_body"])
def test_rendered_command_is_unchanged(tmp_path, fake_run_lean, entry, memory_mb):
    search, prefix, lean = ["/t/a", "/t/b"], ["env", "ARDA_LEAN_SLOTS=1", "/x/leanlock.sh"], "/tc/bin/lean"
    cdir = tmp_path / "c"
    cdir.mkdir()
    if entry == "build_module":
        res = build.build_module("theorem t : True := trivial\n", "TpM", workdir=cdir, search=search, prefix=prefix,
                                 lean=lean, timeout=77, memory_mb=memory_mb)
        olean = res.olean
        assert res.ok and res.rc == 0 and res.output == "ok"
    else:
        olean = fingerprint._compile_body("theorem t : True := trivial\n", "TpM", cdir, search, prefix, lean, 77,
                                          memory_mb)
    (argv, cwd, timeout, env), = fake_run_lean
    assert argv == _expected(cdir, "TpM", search, prefix, lean, memory_mb)
    assert cwd == cdir and timeout == 77
    assert not any(k.startswith("LEAN") for k in env) and env.get("PATH") == os.environ.get("PATH")
    assert olean == cdir / "build" / "TpM.olean"
    assert (cdir / "src" / "TpM.lean").read_text(encoding="utf-8") == "theorem t : True := trivial\n"


def test_compile_failure_message_is_unchanged(tmp_path, monkeypatch):
    monkeypatch.setattr(checks_build, "run_lean", lambda argv, cwd, timeout, env=None: (1, "boom"))
    monkeypatch.setattr(fingerprint, "run_lean", lambda argv, cwd, timeout, env=None: (1, "boom"))
    cdir = tmp_path / "c"
    cdir.mkdir()
    with pytest.raises(ValueError, match=r"^body did not compile \(exit 1, no olean written\):\nboom$"):
        fingerprint._compile_body("x", "TpM", cdir, [], [], "lean", 5, None)
    (tmp_path / "d").mkdir()
    res = build.build_module("x", "TpN", workdir=tmp_path / "d", search=[], prefix=[], lean="lean", timeout=5,
                             memory_mb=None)
    assert not res.ok and res.rc == 1 and res.output == "boom"


def test_timeout_message_is_unchanged(tmp_path, monkeypatch):
    import subprocess

    def boom(argv, cwd, timeout, env=None):
        raise subprocess.TimeoutExpired(argv, timeout)
    monkeypatch.setattr(checks_build, "run_lean", boom)
    monkeypatch.setattr(fingerprint, "run_lean", boom)
    cdir = tmp_path / "c"
    cdir.mkdir()
    with pytest.raises(ValueError, match=r"^body compile did not finish: "):
        fingerprint._compile_body("x", "TpM", cdir, [], [], "lean", 5, None)


def test_compile_body_keeps_fingerprints_runner_seam(tmp_path, monkeypatch):
    """fingerprint's tests fake the build by patching fingerprint.run_lean; that seam still governs it."""
    seen = []
    monkeypatch.setattr(checks_build, "run_lean", lambda *a, **k: pytest.fail("build_module's own runner was used"))

    def fake(argv, cwd, timeout, env=None):
        seen.append(argv)
        Path(argv[argv.index("-o") + 1]).write_bytes(b"o")
        return 0, ""
    monkeypatch.setattr(fingerprint, "run_lean", fake)
    cdir = tmp_path / "c"
    cdir.mkdir()
    fingerprint._compile_body("x", "TpM", cdir, [], [], "lean", 5, None)
    assert len(seen) == 1


def test_kernel_build_re_exports_the_l1_implementation():
    """K-0b C11 (bb P-1): the implementation is at L1 (checks/build.py); kernel/build.py re-exports it."""
    assert build.build_module is checks_build.build_module and build.BuildResult is checks_build.BuildResult
