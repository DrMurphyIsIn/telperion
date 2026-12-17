"""The suite-level no-lake guard (tests/conftest.py) fails closed.

A default run (no ``--lean-block``) must not be able to reach lake, lean or elan: they are absent from PATH, HOME and
ELAN_HOME point into an empty sandbox, and any call that still lands on the sandbox's shims is logged and fails the
session. Tests that need a real toolchain carry ``@pytest.mark.lean`` and are skipped unless ``--lean-block`` is given
(an OKed Lean block). Background: 2026-12-02, a default full run made two lake calls and one elan download.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import conftest  # noqa: E402

pytestmark = pytest.mark.skipif(not conftest.GUARD_ACTIVE, reason="--lean-block: the guard is off by design")

TOOLS = ("lake", "lean", "elan", "leanchecker", "lean4export")


@pytest.mark.parametrize("tool", TOOLS)
def test_tool_on_path_is_absent_or_the_sandbox_shim(tool):
    found = shutil.which(tool)
    assert found is None or Path(found).parent == Path.home() / ".elan" / "bin", found


@pytest.mark.parametrize("tool", TOOLS)
def test_bare_call_reaches_only_the_shim(tool, tmp_path):
    """Round One C-5 (bb c5-7, ruling R-78): all five tools have a shim, so leanchecker and lean4export, which raised
    FileNotFoundError before, are refused and logged too. The log is this test's own (LOG_ENV to tmp_path), so the call
    does not fail the session; the row reads the line it caused: the tool and the test's id."""
    log = tmp_path / "calls.log"
    p = subprocess.run([tool, "--version"], capture_output=True, text=True, timeout=10,
                       env={**os.environ, conftest.LOG_ENV: str(log)})
    assert p.returncode == 97 and "BLOCKED" in p.stderr
    line = log.read_text()
    assert f"argv={tool} --version" in line, line
    assert f"test=tests/test_no_lake_guard.py::test_bare_call_reaches_only_the_shim[{tool}]" in line, line


def test_lean_env_ready_is_false_under_the_guard(tmp_path):
    """Even a project that LOOKS built (Mathlib.olean present) is not ready while the guard is on."""
    from lean_env import lean_env_ready
    ml = tmp_path / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    ml.mkdir(parents=True)
    (ml / "Mathlib.olean").write_bytes(b"x")
    assert lean_env_ready(tmp_path) is False


def test_home_and_elan_home_are_the_sandbox():
    real = conftest.REAL_HOME
    assert Path.home() != Path(real)
    assert os.path.expanduser("~") == str(Path.home())
    assert os.environ["ELAN_HOME"] == str(Path.home() / ".elan")
    assert not (Path.home() / ".elan" / "toolchains").exists() or not any((Path.home() / ".elan" / "toolchains").iterdir())


def test_lean_env_var_is_cleared():
    assert "TELPERION_LEAN_ENV" not in os.environ


@pytest.mark.parametrize("tool", ("lake", "lean", "elan"))
def test_home_elan_shim_refuses_and_logs(tool, tmp_path):
    """Code that prepends ~/.elan/bin (verify.py, cert_meta.py, ...) reaches only a shim: exit 97, argv logged."""
    shim = Path.home() / ".elan" / "bin" / tool
    log = tmp_path / "calls.log"
    p = subprocess.run([str(shim), "env", "lean", "x.lean"], capture_output=True, text=True, timeout=10,
                       env={**os.environ, conftest.LOG_ENV: str(log)})
    assert p.returncode == 97
    assert "BLOCKED" in p.stderr
    assert f"{tool} env lean x.lean" in log.read_text()


def test_session_check_reads_the_log(tmp_path):
    log = tmp_path / "calls.log"
    assert conftest.blocked_calls(log) == []
    log.write_text("cwd=/x argv=lake build\n")
    assert conftest.blocked_calls(log) == ["cwd=/x argv=lake build"]


pytest_plugins = ["pytester"]


def test_a_stray_call_fails_the_session(pytester):
    """End to end, in a child pytest run with this conftest: a test that passes but reaches the shim (as
    cert_meta.measure_heartbeats did, returning None) makes the SESSION fail, naming the call."""
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_stray="""
import subprocess
from pathlib import Path

def test_passes_but_calls_lake():
    p = subprocess.run([str(Path.home() / ".elan" / "bin" / "lake"), "env", "lean", "t.lean"], capture_output=True)
    assert p.returncode == 97
""")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider")
    assert res.ret == pytest.ExitCode.TESTS_FAILED
    res.stdout.fnmatch_lines(["*NO-LAKE GUARD*", "*argv=lake env lean t.lean*"])
    # bb N-1: the evidence outlives the sandbox: a create-exclusive copy beside the pytest root
    kept = list(pytester.path.glob("nolake_blocked_calls_*.log"))
    assert len(kept) == 1 and "argv=lake env lean t.lean" in kept[0].read_text()
    res.stdout.fnmatch_lines([f"*kept: {kept[0]}*"])


def test_a_clean_session_keeps_no_log(pytester):
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_clean="def test_ok():\n    assert True\n")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider")
    assert res.ret == 0
    assert not list(pytester.path.glob("nolake_blocked_calls_*.log"))


def test_lean_marker_is_skipped_by_default(pytester):
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_marked="""
import pytest

@pytest.mark.lean
def test_needs_lean():
    raise AssertionError("must not run without --lean-block")
""")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider", "-rs")
    res.assert_outcomes(skipped=1)
    res.stdout.fnmatch_lines(["*needs an OKed Lean block*"])
