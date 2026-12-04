"""Suite-level no-lake guard: a default test run cannot reach lake, lean or elan.

Rule: tests must not reach lake or elan unless a marker says so, and the default run excludes that marker.
On 2026-12-02 a default full run made two lake calls (one cloning Mathlib's dependencies over the network) and one
elan download (elan's default toolchain resolved "stable" in a folder with no lean-toolchain). Passing tests hid
both, because the code under test returns None on failure.

Without ``--lean-block`` (the default):
- every PATH entry holding lake, lean, elan, leanchecker or lean4export is dropped;
- HOME and ELAN_HOME point into a fresh sandbox, so ``~/.elan`` and ``Path.home() / ".elan"`` lookups find no
  toolchain; the sandbox's ``.elan/bin`` holds shims for lake, lean and elan that refuse (exit 97) and log the call.
  That folder goes LAST on PATH: code that adds ``~/.elan/bin`` only when it is missing (closure_audit) then leaves a
  test's own fake lake in front, as on a normal machine;
- TELPERION_NOLAKE_GUARD=1, so tests/lean_env.py's ``lean_env_ready`` reports not-ready and env-guarded tests skip;
- TELPERION_LEAN_ENV is cleared;
- tests marked ``@pytest.mark.lean`` are skipped;
- at the end, any logged shim call FAILS the session, listing each call, and the log is kept beside the pytest root
  as nolake_blocked_calls_<UTC>.log (created exclusively, never overwritten) so the evidence outlives the sandbox.
``--lean-block`` (only inside an OKed Lean block) turns all of this off. Each run sheet that uses it quotes the
block's words.

Limits (stated, not caught): a call through an absolute toolchain path that does not go through HOME or ELAN_HOME
(e.g. a hard-coded /Users/.../.elan path, or /usr/local/bin/lean named directly), and tools outside the shim list
(comparator, nanoda, cargo, ...). Pinning elan's default toolchain stops downloads; it does not stop a stray call,
which only this guard does.
"""
from __future__ import annotations

import os
import shutil
import stat
import tempfile
import time
from pathlib import Path

import pytest

LOG_ENV = "TELPERION_NOLAKE_LOG"
GUARD_ENV = "TELPERION_NOLAKE_GUARD"
TOOLS = ("lake", "lean", "elan", "leanchecker", "lean4export")
SHIMS = ("lake", "lean", "elan")
REAL_HOME = os.environ.get("HOME", "")
GUARD_ACTIVE = False

_SHIM = """#!/bin/sh
echo "cwd=$(pwd) argv=$(basename "$0") $*" >> "${%s:-%s}"
echo "BLOCKED by the Telperion no-lake test guard: $(basename "$0") $* (run inside an OKed Lean block with --lean-block)" >&2
exit 97
"""

_saved: dict[str, str | None] = {}
_sandbox: Path | None = None
_log: Path | None = None


def pytest_addoption(parser):
    parser.addoption("--lean-block", action="store_true", default=False,
                     help="Allow tests to reach lake/lean/elan. Only inside an OKed Lean block.")


def blocked_calls(log) -> list[str]:
    """The shim calls logged in `log` (one per line); [] when the file is absent or empty."""
    p = Path(log)
    if not p.is_file():
        return []
    return [ln for ln in p.read_text().splitlines() if ln.strip()]


def _clean_path(path: str) -> str:
    keep = []
    for d in path.split(os.pathsep):
        if d and not any(os.path.exists(os.path.join(d, t)) for t in TOOLS):
            keep.append(d)
    return os.pathsep.join(keep)


def pytest_configure(config):
    global GUARD_ACTIVE, _sandbox, _log
    config.addinivalue_line("markers", "lean: needs a real lake/lean/elan; skipped unless --lean-block")
    if config.getoption("--lean-block"):
        return
    _sandbox = Path(tempfile.mkdtemp(prefix="tp_nolake_"))
    home = _sandbox / "home"
    bin_dir = home / ".elan" / "bin"
    bin_dir.mkdir(parents=True)
    _log = _sandbox / "blocked_calls.log"
    for t in SHIMS:
        f = bin_dir / t
        f.write_text(_SHIM % (LOG_ENV, _log))
        f.chmod(f.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    for k in ("HOME", "ELAN_HOME", "PATH", "TELPERION_LEAN_ENV", GUARD_ENV):
        _saved[k] = os.environ.get(k)
    os.environ["HOME"] = str(home)
    os.environ["ELAN_HOME"] = str(home / ".elan")
    os.environ["PATH"] = _clean_path(os.environ.get("PATH", "")) + os.pathsep + str(bin_dir)
    os.environ.pop("TELPERION_LEAN_ENV", None)
    os.environ[GUARD_ENV] = "1"
    GUARD_ACTIVE = True


def pytest_collection_modifyitems(config, items):
    if not GUARD_ACTIVE:
        return
    skip = pytest.mark.skip(reason="lean marker: needs an OKed Lean block (--lean-block)")
    for item in items:
        if "lean" in item.keywords and item.get_closest_marker("lean") is not None:
            item.add_marker(skip)


def pytest_sessionfinish(session, exitstatus):
    if not GUARD_ACTIVE or _log is None:
        return
    calls = blocked_calls(_log)
    if calls:
        tr = session.config.pluginmanager.get_plugin("terminalreporter")
        lines = ["NO-LAKE GUARD: tests attempted toolchain calls (mark them @pytest.mark.lean):", *calls]
        kept = Path(session.config.rootpath) / f"nolake_blocked_calls_{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}.log"
        try:
            with open(kept, "x") as fh:
                fh.write("\n".join(calls) + "\n")
            lines.append(f"kept: {kept}")
        except OSError as e:
            lines.append(f"log NOT kept ({kept}: {e}); calls listed above")
        if tr is not None:
            tr.write_line("")
            for ln in lines:
                tr.write_line(ln, red=True)
        session.exitstatus = pytest.ExitCode.TESTS_FAILED


def pytest_unconfigure(config):
    global GUARD_ACTIVE
    if not GUARD_ACTIVE:
        return
    for k, v in _saved.items():
        if v is None:
            os.environ.pop(k, None)
        else:
            os.environ[k] = v
    if _sandbox is not None:
        shutil.rmtree(_sandbox, ignore_errors=True)
    GUARD_ACTIVE = False


# ---------------------------------------------------------------- K-2 m-2: the kernel ledger never under the real home
def _real_ledgers() -> set[str]:
    return {os.path.abspath(os.path.join(h, ".telperion", "kernel_ledger.jsonl"))
            for h in (REAL_HOME, os.path.expanduser("~")) if h}


@pytest.fixture(autouse=True)
def _kernel_ledger_guard(monkeypatch, tmp_path_factory):
    """K2_SHEET v0.3 m-2: every test runs with TELPERION_HOME in pytest's temp dir, and opening the default ledger
    path (~/.telperion/kernel_ledger.jsonl, under the real HOME or the sandbox's) through os.open or open() raises, so
    a test that forgets TELPERION_HOME fails instead of writing the user's ledger. Limit (bb q-2): only os.open and
    builtins.open are guarded; a write through pathlib (Path.write_text, Path.open) or io.open is not caught. The
    ledger writer (kernel/verdict.append_ledger) uses os.open, so today's only writer is covered."""
    import builtins
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path_factory.getbasetemp() / "telperion_home"))
    real = _real_ledgers()
    os_open, b_open = os.open, builtins.open

    def check(path):
        if isinstance(path, (str, bytes, os.PathLike)) and os.path.abspath(os.fsdecode(os.fspath(path))) in real:
            raise RuntimeError(f"a test opened the real kernel ledger {os.fsdecode(os.fspath(path))} (K-2 m-2)")

    def guarded_os_open(path, *a, **k):
        check(path)
        return os_open(path, *a, **k)

    def guarded_open(file, *a, **k):
        check(file)
        return b_open(file, *a, **k)
    monkeypatch.setattr(os, "open", guarded_os_open)
    monkeypatch.setattr(builtins, "open", guarded_open)
