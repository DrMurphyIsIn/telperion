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
- every variable of GATE_VARS (the Lean tests' gate variables, one named tuple: Round One C-5, bb c5-2) is cleared;
- tests marked ``@pytest.mark.lean`` are skipped (the marker is registered once, in pyproject.toml, with
  --strict-markers);
- each shim logs its call with the test that made it (``test=<PYTEST_CURRENT_TEST>``), and there is a shim for each of
  the five tools PATH drops (lake, lean, elan, leanchecker, lean4export);
- at the end, any logged shim call FAILS the session, listing each call, and the log is kept beside the pytest root
  as nolake_blocked_calls_<UTC>.log (created exclusively, never overwritten) so the evidence outlives the sandbox.
``--lean-block`` (only inside an OKed Lean block) turns all of this off. Each run sheet that uses it quotes the
block's words. With ``--lean-block``, ``--lean-record FILE`` (C-5, bb c5-4; off unless given) puts pass-through
wrappers for lake, lean and elan first on PATH: each appends ``test=<id> tool=<tool> argv=...`` to FILE and then runs
the tool found on PATH when the session started. It records what a block's tests call; like the guard, it does not
see a call by absolute path. FILE is written where the flag names it, outside the repository; it holds each call's
arguments, so paths: it is a run file, which the block's after-checks scan too, and it is never committed.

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
SHIMS = TOOLS                                    # bb c5-7: a shim for every tool the PATH clean-up drops
#: Round One C-5 (bb c5-2): every environment variable a Lean test reads as its gate. The guard clears each.
GATE_VARS = ("TELPERION_LEAN_ENV", "TELPERION_LEAN_ENV_RC2", "TELPERION_S3_ZOO_LIB", "TELPERION_MEMORY_CONTROL",
             "TELPERION_CLOSURE_AUDIT_LIVE")
#: Redirected into the sandbox, not cleared.
REDIRECTED = ("HOME", "ELAN_HOME")
RECORDED = ("lake", "lean", "elan")              # the recording mode's wrappers (bb c5-4)
REAL_HOME = os.environ.get("HOME", "")
GUARD_ACTIVE = False

_SHIM = """#!/bin/sh
echo "cwd=$(pwd) argv=$(basename "$0") $* test=${PYTEST_CURRENT_TEST:-none}" >> "${%s:-%s}"
echo "BLOCKED by the Telperion no-lake test guard: $(basename "$0") $* (run inside an OKed Lean block with --lean-block)" >&2
exit 97
"""

_saved: dict[str, str | None] = {}
_sandbox: Path | None = None
_log: Path | None = None


def pytest_addoption(parser):
    parser.addoption("--lean-block", action="store_true", default=False,
                     help="Allow tests to reach lake/lean/elan. Only inside an OKed Lean block.")
    parser.addoption("--lean-record", default=None, metavar="FILE",
                     help="With --lean-block: record each lake/lean/elan call and its test in FILE (off unless given).")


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


_WRAP = """#!/bin/sh
echo "test=${PYTEST_CURRENT_TEST:-none} tool=%s argv=$*" >> "%s"
exec "%s" "$@"
"""
_MISSING = """#!/bin/sh
echo "test=${PYTEST_CURRENT_TEST:-none} tool=%s argv=$* (not found on PATH)" >> "%s"
exit 127
"""
_record_dir: Path | None = None


def _start_recording(record: str) -> None:
    """bb c5-4: wrappers first on PATH for lake, lean and elan. Each real tool is looked up ONCE, here, on the PATH
    this session started with (before the wrappers are added), and its absolute path is written into its wrapper."""
    global _record_dir
    found = {t: shutil.which(t) for t in RECORDED}
    _record_dir = Path(tempfile.mkdtemp(prefix="tp_leanrec_"))
    rec = os.path.abspath(record)
    for t, real in found.items():
        f = _record_dir / t
        f.write_text(_WRAP % (t, rec, real) if real else _MISSING % (t, rec))
        f.chmod(f.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    _saved["PATH"] = os.environ.get("PATH")
    os.environ["PATH"] = str(_record_dir) + os.pathsep + os.environ.get("PATH", "")


def pytest_configure(config):
    global GUARD_ACTIVE, _sandbox, _log
    record = config.getoption("--lean-record")
    if record and not config.getoption("--lean-block"):
        raise pytest.UsageError("--lean-record records a Lean block's calls: it needs --lean-block")
    if config.getoption("--lean-block"):
        if record:
            _start_recording(record)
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
    for k in (*REDIRECTED, "PATH", *GATE_VARS, GUARD_ENV):
        _saved[k] = os.environ.get(k)
    os.environ["HOME"] = str(home)
    os.environ["ELAN_HOME"] = str(home / ".elan")
    os.environ["PATH"] = _clean_path(os.environ.get("PATH", "")) + os.pathsep + str(bin_dir)
    for k in GATE_VARS:
        os.environ.pop(k, None)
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
    global GUARD_ACTIVE, _record_dir
    if _record_dir is not None:                  # the recording mode (with --lean-block): put PATH back
        if _saved.get("PATH") is None:
            os.environ.pop("PATH", None)
        else:
            os.environ["PATH"] = _saved["PATH"]
        shutil.rmtree(_record_dir, ignore_errors=True)
        _record_dir = None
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


# ------------------------------------------------------ R1C certcache (bb's c-3, R-142): no test leaves the cache on
def certify_cache_left_set() -> str | None:
    """What a test left in telperion.certificates' certification-cache global (R1C C-2c moved it there from certify),
    or None. Read from sys.modules only (the lazy package init: nothing is imported here). The cache is meant for ONE
    certify() call; a test that leaves it set makes every later test in this process certify through its folder."""
    import sys
    mod = sys.modules.get("telperion.certificates")
    left = getattr(mod, "_ACTIVE_CACHE", None) if mod is not None else None
    if left is None:
        return None
    return f"left telperion.certificates._ACTIVE_CACHE set (a cache on {getattr(left, 'dir', left)!r})"


@pytest.fixture(autouse=True)
def _certify_cache_frame():
    """The suite-frame row of R-142: after EVERY test, the certification cache is off. A test that leaves it set
    fails at teardown, by name; the global is then reset, so the one leak is reported once, by the test that made
    it."""
    yield
    left = certify_cache_left_set()
    if left is not None:
        import sys
        sys.modules["telperion.certificates"]._ACTIVE_CACHE = None
        pytest.fail(left, pytrace=False)


# --------------------------------------- R1C certcache k-4: no test passes while the certifier disagrees with itself
def certify_fault_count() -> int:
    """How many CertifierInconsistencyError faults this process has counted (telperion.certificates._FAULT_COUNT; R1C
    C-2c moved it there from certify), read from sys.modules only: 0 while it is not loaded (nothing is imported
    here)."""
    import sys
    mod = sys.modules.get("telperion.certificates")
    return int(getattr(mod, "_FAULT_COUNT", 0)) if mod is not None else 0


@pytest.fixture
def certifier_fault_expected(request):
    """A test DECLARES that it makes the certifier disagree with itself on purpose (CertifierInconsistencyError) by
    requesting this fixture. The declaration marks that one test only (its node); the frame then requires the rise."""
    request.node._certifier_fault_expected = True


def certifier_fault_declared(request) -> bool:
    return bool(getattr(request.node, "_certifier_fault_expected", False))


def certify_fault_frame_verdict(rose: int, declared: bool, nodeid: str) -> str | None:
    """The frame's verdict on one test: a failure text, or None. An undeclared rise fails the test by name; so does a
    declared rise that did not happen (a stale declaration cannot hide a later fault)."""
    if rose and not declared:
        return (f"{nodeid}: the certifier disagreed with itself {rose} time(s) during this test "
                "(CertifierInconsistencyError, a fault of the tool), and the test did not declare it")
    if declared and not rose:
        return f"{nodeid}: declared certifier_fault_expected, but no CertifierInconsistencyError was counted"
    return None


@pytest.fixture(autouse=True)
def _certify_fault_frame(request):
    """k-4's standing frame row: the fault count before and after EVERY test, from the loaded module only."""
    before = certify_fault_count()
    yield
    said = certify_fault_frame_verdict(certify_fault_count() - before, certifier_fault_declared(request),
                                       request.node.nodeid)
    if said is not None:
        pytest.fail(said, pytrace=False)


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
