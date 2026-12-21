"""K-4 K4-4: the per-user kernel lock, the MCP door's worker, deadline and reap, and parse_goal's MCP limits, with no
Lean and no mcp import (K4_4_NOTE v0.2 65c74a28; bb's reviews daa56a42 and 1742bd7a: r-1 to r-8, s-1 to s-3, t-1 to t-5).

Fake workers are small Python scripts run as real processes in their own sessions; a "Lean" is a sleeping Python child
started through lean_run.run_lean (so in its own session, recorded when the record variable is set), which writes its
pid to a side file. Tests assert events (a group empty, no build, a line present) and give clocks room (bb t-3).

K4-4b (bb review of 28a8532): anyio comes only with the mcp extra, and two of CI's three test jobs (Python 3.11) do not
install it, so the 11 tests here that run mcp_kernel.call (directly or in a server child) or read anyio skip without it
(bb f-1); in the (3.14, sympy) job, which installs the extra, they run, on Linux (bb f-3). Added: the start window for
every run, in the worker and in both CLI kernel doors (bb f-2, t-1), and bb m-1, m-2, m-3, m-6."""
from __future__ import annotations

import ast
import json
import os
import signal
import subprocess
import sys
import textwrap
import threading
import time
from pathlib import Path

import pytest
import sympy as sp

from telperion import cli
from telperion import prove as prove_mod
from telperion.checks import lean_run
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel_vacuity import vacuity_outcome
from telperion.parsing import ExpressionRefused, parse_goal

from k4_world import BatchWorld, gev
from child_env import child_pythonpath  # noqa: E402  (tests/child_env.py, Round One C-5b)


class _Lazy:
    """A module imported at first use, so that at RED each test fails, not the collection (K4-0's pattern); `.mod` is
    the module itself, for monkeypatch.setattr."""

    def __init__(self, name):
        self._name = name

    @property
    def mod(self):
        import importlib
        return importlib.import_module(self._name)

    def __getattr__(self, attr):
        return getattr(self.mod, attr)


KL = _Lazy("telperion.kernel_lock")
MK = _Lazy("telperion.mcp_kernel")

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
U = sp.Symbol("u", nonnegative=True)


@pytest.fixture(autouse=True)
def _env(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    monkeypatch.setenv("PYTHONPATH", child_pythonpath())
    for v in (KL.WAIT_VAR, MK.DEADLINE_VAR, lean_run.PGID_VAR):
        monkeypatch.delenv(v, raising=False)


def alive(pid: int) -> bool:
    try:
        os.killpg(pid, 0)
        return True
    except (ProcessLookupError, PermissionError):
        return False


def free_now() -> bool:
    """The lock is free: one try from a new description succeeds (and is let go at once)."""
    h = KL.try_take()
    if h is None:
        return False
    h.release()
    return True


def wait_for(pred, limit=20.0):
    end = time.monotonic() + limit
    while time.monotonic() < end:
        if pred():
            return True
        time.sleep(0.05)
    return False


def script(tmp_path, name, body) -> Path:
    p = tmp_path / name
    p.write_text(textwrap.dedent(body), encoding="utf-8")
    return p


HOLDER = """
import sys, time
from telperion import kernel_lock as KL
h = KL.try_take()
print("held" if h else "busy", flush=True)
sys.stdin.read()
"""

SLEEPER = "import os, sys, time; open(sys.argv[1], 'w').write(str(os.getpid())); time.sleep(120)"


def holder(tmp_path):
    p = subprocess.Popen([sys.executable, str(script(tmp_path, "holder.py", HOLDER))], stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE, text=True)
    assert p.stdout.readline().strip() == "held"
    return p


def release(p):
    p.stdin.close()
    p.wait(timeout=10)


# ---------------------------------------------------------------- the lock (section 2)
def test_lock_is_exclusive_across_processes(tmp_path):
    p = holder(tmp_path)
    assert KL.try_take() is None
    release(p)
    h = KL.try_take()
    assert h is not None
    h.release()


def test_lock_released_when_its_last_holder_dies(tmp_path):
    p = holder(tmp_path)
    p.kill()
    p.wait(timeout=10)
    h = KL.try_take()
    assert h is not None
    h.release()


@pytest.mark.parametrize("case", ["fresh", "dir_group_writable", "dir_symlink", "file_symlink"])
def test_lock_place_and_rules(case, tmp_path):
    home = tmp_path / "home"
    if case == "dir_group_writable":
        home.mkdir()
        os.chmod(home, 0o775)
    elif case == "dir_symlink":
        real = tmp_path / "real"
        real.mkdir(mode=0o700)
        home.symlink_to(real)
    elif case == "file_symlink":
        home.mkdir(mode=0o700)
        (home / "kernel.lock").symlink_to(tmp_path / "elsewhere")
    if case == "fresh":
        h = KL.try_take()
        assert h is not None
        h.release()
        assert oct(os.stat(home).st_mode & 0o777) == "0o700"
        assert oct(os.stat(home / "kernel.lock").st_mode & 0o777) == "0o600"
    else:
        with pytest.raises(KL.LockRefused):
            KL.try_take()


def test_existing_home_of_mode_0755_is_accepted(tmp_path):
    home = tmp_path / "home"
    home.mkdir()
    os.chmod(home, 0o755)
    h = KL.try_take()
    assert h is not None
    h.release()


# ---------------------------------------------------------------- the CLI's waiting policy
@pytest.fixture
def door(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


def one_goal(capsys, expr="1 + u", name="ga"):
    rc = cli.main(["prove", expr, "--symbols", "u", "--name", name, "--kernel", "--json"])
    o = capsys.readouterr()
    return rc, json.loads(o.out), o.err


def test_cli_waits_then_infra(door, monkeypatch, tmp_path, capsys):
    p = holder(tmp_path)
    monkeypatch.setenv(KL.WAIT_VAR, "1")
    t0 = time.monotonic()
    rc, j, err = one_goal(capsys)
    took = time.monotonic() - t0
    release(p)
    assert rc == 9 and j["verdict"] == "INFRA" and "waited 1 s" in j["detail"] and door.builds == []
    assert err.count("waiting up to 1 s") == 1 and 1.0 <= took <= 15.0


def test_cli_waits_then_runs(door, monkeypatch, tmp_path, capsys):
    p = holder(tmp_path)
    threading.Timer(0.5, release, args=(p,)).start()
    monkeypatch.setenv(KL.WAIT_VAR, "30")
    rc, j, err = one_goal(capsys)
    assert rc == 0 and j["verdict"] == "KERNEL_CHECKED" and "waiting up to 30 s" in err


@pytest.mark.parametrize("case", ["parse", "validate"])
def test_input_refused_never_waits(case, door, monkeypatch, tmp_path, capsys):
    p = holder(tmp_path)
    monkeypatch.setenv(KL.WAIT_VAR, "30")
    rc, j, err = one_goal(capsys, *(("1 + (", "ga") if case == "parse" else ("1 + u", "goal x")))
    release(p)
    assert rc == 10 and j["verdict"] == "INPUT_REFUSED" and "waiting" not in err


def test_goals_holds_the_lock_for_the_whole_batch(door, monkeypatch, tmp_path, capsys):
    door.knobs["gb"] = {"tie": "TIE MISMATCH main is not a theorem"}
    monkeypatch.setenv("TELPERION_KERNEL_ROUND_MAX", "2")
    events = []
    real_take, real_release = KL.cli_lock, KL.Held.release
    monkeypatch.setattr(KL.mod, "cli_lock", lambda *a, **kw: (events.append("take"), real_take(*a, **kw))[1])

    def rel(self):
        events.append(("release", len(door.builds)))
        return real_release(self)
    monkeypatch.setattr(KL.Held, "release", rel)
    f = tmp_path / "g.jsonl"
    f.write_text("".join(json.dumps({"expression": "1 + u", "symbols": "u", "name": n}) + "\n"
                         for n in ("ga", "gb", "gc")), encoding="utf-8")
    cli.main(["prove", "--kernel", "--goals", str(f), "--json"])
    capsys.readouterr()
    assert events == ["take", ("release", len(door.builds))] and len(door.composites) >= 3


@pytest.mark.parametrize("value", ["abc", "", "86401", "1.5"])
def test_lock_wait_variable_refused(value, door, monkeypatch, capsys):
    monkeypatch.setenv(KL.WAIT_VAR, value)
    rc, j, _err = one_goal(capsys)
    assert rc == 9 and j["kernel_stage"] == "setup" and KL.WAIT_VAR in j["detail"] and door.builds == []


def test_lock_wait_zero_tries_once(door, monkeypatch, tmp_path, capsys):
    p = holder(tmp_path)
    monkeypatch.setenv(KL.WAIT_VAR, "0")
    rc, j, err = one_goal(capsys)
    release(p)
    assert rc == 9 and j["detail"].endswith(KL.BUSY) and "waiting" not in err and door.builds == []


def test_api_takes_no_lock_by_default(monkeypatch, tmp_path):
    p = holder(tmp_path)
    w = BatchWorld(monkeypatch, tmp_path)
    o = KernelPipeline.prove(ProveUnit(name="ga", expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                                       rungs=w.source("ga", [gev("ga")])), trusted_env="/env", vacuity=vacuity_outcome)
    release(p)
    assert o.final.status.value == "KERNEL_CHECKED"


# ---------------------------------------------------------------- parse_goal's limits (section 4.1)
LIMIT_CASES = {"too_long": ("u + " * 600 + "u", "u"), "nine_symbols": ("a + b", "a,b,c,d,e,f,g,h,i"),
               "newline": ("(1 +\nu)", "u"), "exp_bits_20": ("0**(u + 65536)", "u"), "const_bits": ("(u + 1)**200000", "u")}


@pytest.mark.parametrize("case", list(LIMIT_CASES))
def test_parse_goal_limits(case):
    text, syms = LIMIT_CASES[case]
    with pytest.raises(ExpressionRefused):
        parse_goal(text, syms, **MK.MCP_LIMITS)
    parse_goal(text, syms)                              # exp_bits_20: u + 65536 is 2 + 17 + 1 = 20 bits, over 16


def test_parse_goal_defaults_unchanged():
    import inspect
    from telperion.parsing import CONST_BITS_MAX, EXP_BITS_MAX
    ps = inspect.signature(parse_goal).parameters
    assert [ps[k].default for k in ("max_chars", "max_symbols", "one_line", "const_bits", "exp_bits")] == \
        [20000, None, False, CONST_BITS_MAX, EXP_BITS_MAX] and (CONST_BITS_MAX, EXP_BITS_MAX) == (1_000_000, 20)


@pytest.mark.parametrize("case", ["theorem", "by", "eval", "exit_name"])
def test_lean_text_inputs_refused(case, monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    expr, name = {"theorem": ("theorem x : 1 = 1 := by rfl", "ga"), "by": ("u := by", "ga"),
                  "eval": ("#eval u", "ga"), "exit_name": ("1 + u", "#exit")}[case]
    j = cli.kernel_prove_json(expr, "u", name, limits=MK.MCP_LIMITS)
    assert j["verdict"] == "INPUT_REFUSED" and w.builds == []


def test_mcp_limits_reach_parse_goal(monkeypatch):
    import io
    seen = {}
    monkeypatch.setattr(cli, "kernel_prove_json", lambda e, s, n, **kw: seen.update(kw) or {"x": 1})
    monkeypatch.setattr(MK.mod, "install_worker_signals", lambda stream: None)

    class In:
        buffer = io.BytesIO(json.dumps({"expression": "1 + u", "symbols": "u", "name": "ga"}).encode() + b"\n")
    monkeypatch.setattr(sys, "stdin", In)
    monkeypatch.setattr(sys, "stdout", io.StringIO())
    assert MK.worker_main() == 0 and seen.get("limits") == MK.MCP_LIMITS and seen.get("lock") is None


# ---------------------------------------------------------------- the worker, the deadline, the reap (section 3)
OK_WORKER = """
import json, sys
from telperion import mcp_kernel as MK
from telperion.cli import kernel_infra_json
MK.read_request(sys.stdin.buffer)
MK.install_worker_signals(sys.stdin.buffer)
{before}
o = json.loads(kernel_infra_json("FAKE OK"))
sys.stdout.write(json.dumps(o) + "\\n")
"""

LEAN_WORKER = """
import os, signal, sys, json
from telperion import mcp_kernel as MK
from telperion.checks import lean_run
MK.read_request(sys.stdin.buffer)
{signals}
lean_run.run_lean([sys.executable, "-c", {sleeper!r}, {side!r}], ".", 600)
"""


def call(argv, **kw):
    anyio = pytest.importorskip("anyio")                # bb f-1: anyio comes with the mcp extra only
    return anyio.run(lambda: MK.call("1 + u", "u", "ga", argv=argv, **kw))


def lean_worker(tmp_path, side, signals="MK.install_worker_signals(sys.stdin.buffer)"):
    return [sys.executable, str(script(tmp_path, "lw.py", LEAN_WORKER.format(signals=signals, sleeper=SLEEPER,
                                                                             side=str(side))))]


def test_deadline_kills_the_worker_and_its_lean_groups(monkeypatch, tmp_path):
    """A worker that ignores SIGTERM: the parent's SIGKILL ends it, and the recorded Lean is reaped by the parent."""
    monkeypatch.setenv(MK.DEADLINE_VAR, "2")
    monkeypatch.setattr(MK.mod, "GRACE", 0.5)
    side = tmp_path / "lean.pid"
    out = json.loads(call(lean_worker(tmp_path, side, "signal.signal(signal.SIGTERM, signal.SIG_IGN)")))
    assert out["verdict"] == "INFRA" and "deadline (2 s)" in out["detail"]
    assert side.exists() and not alive(int(side.read_text()))


def test_an_in_process_timeout_does_not_end_the_call(monkeypatch, tmp_path):
    """The worker swallows its own alarm, as parse_goal's last catch would; only the kill ends the call."""
    monkeypatch.setenv(MK.DEADLINE_VAR, "3")
    monkeypatch.setattr(MK.mod, "GRACE", 0.5)
    w = script(tmp_path, "swallow.py", """
        import signal, sys, time
        from telperion import mcp_kernel as MK
        MK.read_request(sys.stdin.buffer)
        def boom(*a):
            raise TimeoutError("in-process")
        signal.signal(signal.SIGALRM, boom)
        signal.alarm(1)
        try:
            time.sleep(100)
        except Exception:
            pass
        time.sleep(100)
        """)
    out = json.loads(call([sys.executable, str(w)]))
    assert out["verdict"] == "INFRA" and "deadline (3 s)" in out["detail"]


def test_lock_held_until_the_groups_are_gone(monkeypatch, tmp_path):
    monkeypatch.setenv(MK.DEADLINE_VAR, "2")
    monkeypatch.setattr(MK.mod, "GRACE", 0.5)
    seen = []
    real = lean_run.reap_group

    def spy(pgid, grace):
        seen.append(KL.try_take() is None)              # still held at every reap
        return real(pgid, grace)
    monkeypatch.setattr(lean_run, "reap_group", spy)
    side = tmp_path / "lean.pid"
    call(lean_worker(tmp_path, side, "signal.signal(signal.SIGTERM, signal.SIG_IGN)"))
    assert len(seen) >= 2 and all(seen) and not alive(int(side.read_text()))
    h = KL.try_take()
    assert h is not None
    h.release()


SERVER = """
import anyio, json, sys
from telperion import mcp_kernel as MK
argv = json.loads(sys.argv[1])
anyio.run(lambda: MK.call("1 + u", "u", "ga", argv=argv))
"""


def test_lock_not_free_while_the_worker_lives_after_the_server_is_killed(tmp_path):
    """bb r-1: SIGKILL the server mid-call; the worker still holds the lock's description."""
    pytest.importorskip("anyio")                        # bb f-1: the SERVER child imports anyio
    side = tmp_path / "lean.pid"
    srv = subprocess.Popen([sys.executable, str(script(tmp_path, "srv.py", SERVER)),
                            json.dumps(lean_worker(tmp_path, side))], start_new_session=True)
    assert wait_for(side.exists)
    srv.kill()
    srv.wait(timeout=10)
    assert KL.try_take() is None                        # held: the worker lives and holds it
    assert wait_for(lambda: not alive(int(side.read_text())))
    assert wait_for(free_now)


def test_worker_reaps_and_ends_on_stdin_eof(tmp_path):
    pytest.importorskip("anyio")                        # bb f-1: the SERVER child imports anyio
    side = tmp_path / "lean.pid"
    srv = subprocess.Popen([sys.executable, str(script(tmp_path, "srv.py", SERVER)),
                            json.dumps(lean_worker(tmp_path, side))], start_new_session=True)
    assert wait_for(side.exists)
    srv.kill()
    srv.wait(timeout=10)
    assert wait_for(lambda: not alive(int(side.read_text())), 30)
    assert wait_for(free_now, 30)


# ---------------------------------------------------------------- the pgid record (r-3), run_lean (r-6)
def test_run_lean_pgid_record(monkeypatch, tmp_path):
    rec = tmp_path / "rec"
    lean_run.run_lean([sys.executable, "-c", "pass"], tmp_path, 30)
    assert not rec.exists()
    monkeypatch.setenv(lean_run.PGID_VAR, str(rec))
    lean_run.run_lean([sys.executable, "-c", "pass"], tmp_path, 30)
    lines = rec.read_text().splitlines()
    assert len(lines) == 2 and lines[0].startswith("start ") and lines[1] == "end " + lines[0][6:]


def test_pgid_record_read_after_the_worker_group_is_empty(monkeypatch, tmp_path):
    """A worker that records a Lean only after the parent's SIGTERM: the parent's read comes after, so it is reaped.
    K4-5b (bb's review of 36c2102): the worker writes the Lean's pid itself, before the record, and the sleeper writes
    to os.devnull. Before, the sleeper wrote the side file as its first statement, and a reap that reached it earlier
    left no file, so the test failed though the reap did its job (2 failures in 18 runs of a loaded plant set)."""
    monkeypatch.setenv(MK.DEADLINE_VAR, "2")
    monkeypatch.setattr(MK.mod, "GRACE", 3.0)
    side = tmp_path / "late.pid"
    w = script(tmp_path, "late.py", f"""
        import os, signal, subprocess, sys, time
        from telperion import mcp_kernel as MK
        from telperion.checks import lean_run
        MK.read_request(sys.stdin.buffer)
        def late(*a):
            p = subprocess.Popen([sys.executable, "-c", {SLEEPER!r}, os.devnull], start_new_session=True)
            open({str(side)!r}, "w").write(str(p.pid))
            lean_run._record(os.environ[lean_run.PGID_VAR], f"start {{p.pid}}")
            os._exit(0)
        signal.signal(signal.SIGTERM, late)
        time.sleep(100)
        """)
    call([sys.executable, str(w)])
    assert wait_for(side.exists, 5) and not alive(int(side.read_text()))


def test_pgid_variable_not_in_leans_environment(monkeypatch, tmp_path):
    monkeypatch.setenv(lean_run.PGID_VAR, str(tmp_path / "rec"))
    rc, out = lean_run.run_lean([sys.executable, "-c", f"import os; print(os.environ.get({lean_run.PGID_VAR!r}))"],
                                tmp_path, 30)
    assert rc == 0 and out.strip() == "None"


@pytest.mark.parametrize("case", ["malformed", "groups_0_and_1", "own_and_parent"])
def test_pgid_record_read_strictly(case, tmp_path):
    rec = tmp_path / "rec"
    if case == "malformed":
        rec.write_text("start 4242\nbogus\n")
        groups, ok = MK.read_record(str(rec))
        assert not ok and groups == [4242]
    elif case == "groups_0_and_1":
        assert MK.safe_groups([0, 1, 4242]) == [4242]
    else:
        assert MK.safe_groups([os.getpgrp(), os.getpgid(os.getppid()), 4242]) == [4242]


def test_pgid_record_opened_nofollow_and_a_failed_record_reaps(monkeypatch, tmp_path):
    target = tmp_path / "target"
    target.write_text("")
    rec = tmp_path / "rec"
    rec.symlink_to(target)
    monkeypatch.setenv(lean_run.PGID_VAR, str(rec))
    side = tmp_path / "s.pid"
    with pytest.raises(OSError):
        lean_run.run_lean([sys.executable, "-c", SLEEPER, str(side)], tmp_path, 30)
    assert target.read_text() == "" and (not side.exists() or not alive(int(side.read_text())))


WINDOW_WORKER = """
import os, sys, time
from telperion import mcp_kernel as MK
from telperion.checks import lean_run
real = lean_run._record
def slow(path, line):
    if line.startswith("start"):
        open({mark!r}, "w").write("in window")
        time.sleep(2)
    real(path, line)
lean_run._record = slow
MK.read_request(sys.stdin.buffer)
MK.install_worker_signals(sys.stdin.buffer)
lean_run.run_lean([sys.executable, "-c", {sleeper!r}, {side!r}], ".", 600)
"""


@pytest.mark.parametrize("how", ["sigterm", "eof"])
def test_worker_never_ends_between_a_start_and_its_record(how, tmp_path):
    """bb r-7, in the real threaded shape (the EOF watcher alive): an ending during the window waits for the record."""
    rec, side, mark = tmp_path / "rec", tmp_path / "lean.pid", tmp_path / "mark"
    w = script(tmp_path, "ww.py", WINDOW_WORKER.format(mark=str(mark), sleeper=SLEEPER, side=str(side)))
    env = dict(os.environ, **{lean_run.PGID_VAR: str(rec)})
    p = subprocess.Popen([sys.executable, str(w)], stdin=subprocess.PIPE, env=env, start_new_session=True)
    p.stdin.write(json.dumps({"expression": "1", "symbols": "u", "name": "ga"}).encode() + b"\n")
    p.stdin.flush()
    assert wait_for(mark.exists)
    if how == "sigterm":
        os.kill(p.pid, signal.SIGTERM)
    else:
        p.stdin.close()
    p.wait(timeout=30)
    lines = rec.read_text().splitlines()
    assert lines and lines[0].startswith("start ")                     # the record was written before the end
    assert wait_for(lambda: side.exists() and not alive(int(side.read_text())))


GAP_WORKER = """
import os, sys, time, types
from telperion import mcp_kernel as MK
from telperion.checks import lean_run
rec, mark = os.environ[lean_run.PGID_VAR], {mark!r}
real = time.monotonic
def mono():
    if not os.path.exists(mark) and os.path.exists(rec) and open(rec).read().startswith("start "):
        open(mark, "w").write(open(rec).read().split()[1])
        time.sleep(2)
    return real()
lean_run.time = types.SimpleNamespace(monotonic=mono, sleep=time.sleep)
MK.read_request(sys.stdin.buffer)
MK.install_worker_signals(sys.stdin.buffer)
lean_run.run_lean([sys.executable, "-c", {sleeper!r}, {side!r}], ".", 600)
"""


def test_worker_eof_just_after_the_record_still_reaps(tmp_path):
    """bb f-2: the server is gone (stdin EOF) just after the start line is written and before the reaping try: the
    worker still reaps its Lean before it ends (no server is left to reap by the record)."""
    rec, side, mark = tmp_path / "rec", tmp_path / "lean.pid", tmp_path / "mark"
    w = script(tmp_path, "gw.py", GAP_WORKER.format(mark=str(mark), sleeper=SLEEPER, side=str(side)))
    env = dict(os.environ, **{lean_run.PGID_VAR: str(rec)})
    p = subprocess.Popen([sys.executable, str(w)], stdin=subprocess.PIPE, env=env, start_new_session=True)
    p.stdin.write(json.dumps({"expression": "1", "symbols": "u", "name": "ga"}).encode() + b"\n")
    p.stdin.flush()
    assert wait_for(mark.exists)
    p.stdin.close()
    p.wait(timeout=30)
    pid = int(mark.read_text())
    assert wait_for(lambda: not alive(pid), 5)
    assert rec.read_text().splitlines() == [f"start {pid}", f"end {pid}"]


def test_popen_failure_acts_on_a_held_signal(monkeypatch, tmp_path):
    """bb f-2: a signal held in the window while Popen raises is acted on at once, not left for a later run."""
    monkeypatch.setattr(lean_run, "_WINDOW", {"open": False, "pending": None})
    seen = {}

    def popen(*a, **kw):
        seen["open"] = lean_run._WINDOW["open"]          # the window covers the Popen of every run (f-2)
        lean_run.defer_or_exit(signal.SIGTERM, None)    # so the signal is held here, not acted on inside Popen
        seen["held"] = True
        raise OSError("no such program")
    monkeypatch.setattr(lean_run.subprocess, "Popen", popen)
    with pytest.raises(SystemExit) as e:
        lean_run.run_lean(["nothing"], tmp_path, 30)
    assert seen == {"open": True, "held": True} and e.value.code == 128 + signal.SIGTERM
    assert lean_run._WINDOW == {"open": False, "pending": None}


def test_run_lean_reaps_on_keyboard_interrupt(monkeypatch, tmp_path):
    side = tmp_path / "s.pid"
    real = subprocess.Popen.wait
    state = {"raised": False}

    def wait(self, timeout=None):
        if not state["raised"] and side.exists():
            state["raised"] = True
            raise KeyboardInterrupt
        return real(self, timeout=timeout)
    monkeypatch.setattr(subprocess.Popen, "wait", wait)
    with pytest.raises(KeyboardInterrupt):
        lean_run.run_lean([sys.executable, "-c", SLEEPER, str(side)], tmp_path, 60)
    assert state["raised"] and not alive(int(side.read_text()))


def test_end_line_failure_keeps_the_first_exception(monkeypatch, tmp_path):
    """K4-5 (bb n-1): an end line that cannot be written does not replace the exception that ended the run."""
    side, rec = tmp_path / "s.pid", tmp_path / "rec"
    monkeypatch.setenv(lean_run.PGID_VAR, str(rec))
    real_record, real_wait = lean_run._record, subprocess.Popen.wait
    state = {"raised": False}

    def record(path, line):
        if line.startswith("end "):
            raise OSError("the record cannot be written")
        real_record(path, line)

    def wait(self, timeout=None):
        if not state["raised"] and side.exists():
            state["raised"] = True
            raise SystemExit(128 + signal.SIGTERM)
        return real_wait(self, timeout=timeout)
    monkeypatch.setattr(lean_run, "_record", record)
    monkeypatch.setattr(subprocess.Popen, "wait", wait)
    with pytest.raises(SystemExit):
        lean_run.run_lean([sys.executable, "-c", SLEEPER, str(side)], tmp_path, 60)
    assert state["raised"] and not alive(int(side.read_text()))


def test_kernel_door_resets_a_stale_window(monkeypatch):
    """K4-5 (bb n-2): a window left open by an earlier interrupted run is closed when a kernel door starts."""
    monkeypatch.setattr(lean_run, "_WINDOW", {"open": True, "pending": signal.SIGTERM})
    with cli._kernel_signals():
        assert lean_run._WINDOW == {"open": False, "pending": None}


def test_stderr_tail_masks_before_the_cut():
    """K4-5 (bb n-3): a home path that the 300-character cut would split is masked whole first."""
    import tempfile
    home = os.path.expanduser("~")
    with tempfile.TemporaryFile() as f:
        f.write(("A" + home + "/w.py" + "x" * (300 - len("/w.py") - 4)).encode())
        t = MK.stderr_tail(f)
    assert "~/w.py" in t and home[-4:] + "/w.py" not in t


def _tail_of(data: str) -> str:
    import tempfile
    with tempfile.TemporaryFile() as f:
        f.write(data.encode("utf-8"))
        return MK.stderr_tail(f)


def _pieces(home: str) -> list[str]:
    """The tails of the home path that a cut could leave: 3 characters or more."""
    return [home[s:] for s in range(1, len(home) - 2)]


def test_stderr_tail_no_piece_with_many_whole_home_paths():
    """K4-5b (bb a-1): a home path, then six or seventy whole ones (each masked shortens the text), then filler: no
    tail of the home path is in the detail, wherever the start of the read cuts a path."""
    home = os.path.expanduser("~")
    for copies in (6, 70):
        for m in range(0, 1400, 7):
            t = _tail_of("Q" * 6000 + home + ("/" + home) * copies + "x" * m)
            assert not [p for p in _pieces(home) if p in t], (copies, m)


def test_stderr_tail_no_piece_with_multibyte_characters():
    """K4-5b (bb a-1): a home path cut by the start of the read, then three-byte characters (the read is counted in
    bytes, the cut in characters): no tail of the home path is in the detail, wherever the cut falls."""
    home = os.path.expanduser("~")
    for k in range(0, 700, 3):
        t = _tail_of("Q" * 6000 + home + "\u2200" * k)
        assert not [p for p in _pieces(home) if p in t], k
        assert k < 300 or t.endswith("\u2200" * 300), k              # the whole `size` characters are kept


@pytest.mark.parametrize("case", ["lowers", "zero", "over"])
def test_deadline_variable(case, monkeypatch):
    monkeypatch.setenv(MK.DEADLINE_VAR, {"lowers": "5", "zero": "0", "over": "1201"}[case])
    if case == "lowers":
        assert MK.read_deadline() == 5
    else:
        with pytest.raises(ValueError):
            MK.read_deadline()


@pytest.mark.parametrize("case", ["two_objects", "not_prove3", "over_1_mib"])
def test_worker_output_accepted_strictly(case):
    ref = set(json.loads(cli.kernel_infra_json("x")))
    good = json.loads(cli.kernel_infra_json("x"))
    data = {"two_objects": (json.dumps(good) + "\n" + json.dumps(good)).encode(),
            "not_prove3": json.dumps({"schema": "telperion.prove/2"}).encode(),
            "over_1_mib": json.dumps(dict(good, detail="x" * (MK.OUT_MAX + 1))).encode()}[case]
    assert MK.accept_output(json.dumps(good).encode(), ref) == good and MK.accept_output(data, ref) is None


# ---------------------------------------------------------------- the CLI on SIGTERM and SIGHUP (r-8)
CLI_CHILD = """
import os, signal, subprocess, sys, threading, time, types
from telperion import cli
from telperion import prove as prove_mod
from telperion.checks import lean_run
from telperion.kernel import batch as batch_mod
from telperion.kernel.pipeline import KernelPipeline
side, signum, door, gap, goals = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
mark = side + ".mark"                                   # the Lean's pid, written when the gap is reached
before = signal.getsignal(signum)
state = {"pid": None}
RealPopen = subprocess.Popen
class GapPopen(RealPopen):
    def __init__(self, *a, **kw):
        super().__init__(*a, **kw)
        state["pid"] = self.pid
        if gap == "in_popen":                           # after the fork, before Popen returns
            open(mark, "w").write(str(self.pid))
            time.sleep(2)
subprocess.Popen = GapPopen
real = time.monotonic
def mono():
    if gap == "before_try" and state["pid"] is not None and not os.path.exists(mark):
        open(mark, "w").write(str(state["pid"]))      # after Popen returned, before the reaping try (28a8532)
        time.sleep(2)
    return real()
lean_run.time = types.SimpleNamespace(monotonic=mono, sleep=time.sleep)
def lean_run_with_fire(lock):
    held = lock()
    try:
        def fire():
            while not os.path.exists(side if gap == "none" else mark):
                time.sleep(0.05)
            os.kill(os.getpid(), signum)
        threading.Thread(target=fire, daemon=True).start()
        lean_run.run_lean([sys.executable, "-c", SLEEPER, side], ".", 60)
    finally:
        held.release()
def fake_prove(unit, *, lock=None, **kw):
    lean_run_with_fire(lock)
def fake_batch(units, *, lock=None, **kw):
    lean_run_with_fire(lock)
    return []
KernelPipeline.prove = staticmethod(fake_prove)
batch_mod.prove_batch = fake_batch
prove_mod.kernel_rungs = lambda expr, syms, name: None
argv = (["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"] if door == "one" else
        ["prove", "--kernel", "--goals", goals, "--json"])
try:
    cli.main(argv)
except BaseException as e:
    print("restored" if signal.getsignal(signum) == before else "not restored", type(e).__name__, flush=True)
    raise
"""


def run_cli_child(tmp_path, sig, door, gap):
    signum = getattr(signal, sig)
    side = tmp_path / "s.pid"
    goals = tmp_path / "g.jsonl"
    goals.write_text(json.dumps({"expression": "1 + u", "symbols": "u", "name": "ga"}) + "\n", encoding="utf-8")
    child = script(tmp_path, "clichild.py", CLI_CHILD.replace("SLEEPER, side]", repr(SLEEPER) + ", side]"))
    p = subprocess.run([sys.executable, str(child), str(side), str(signum), door, gap, str(goals)],
                       capture_output=True, text=True, timeout=60)
    pid = int((side if gap == "none" else Path(str(side) + ".mark")).read_text())
    return signum, p, pid


@pytest.mark.parametrize("door", ["one", "goals"])
@pytest.mark.parametrize("sig", ["SIGTERM", "SIGHUP"])
def test_cli_signal_reaps_the_running_lean_and_frees_the_lock(sig, door, tmp_path):
    """bb r-8, t-1, in a child process: SIGTERM or SIGHUP during a CLI kernel run (one goal, or --goals) ends it with
    128 + n, after the running Lean is reaped; the lock is then free and the previous handler restored."""
    signum, p, pid = run_cli_child(tmp_path, sig, door, "none")
    assert p.returncode == 128 + signum and p.stdout.split() == ["restored", "SystemExit"], \
        (p.returncode, p.stdout, p.stderr[-500:])
    assert not alive(pid) and free_now()


@pytest.mark.parametrize("case", ["one-in_popen-SIGTERM", "one-before_try-SIGTERM", "one-in_popen-SIGINT",
                                  "goals-in_popen-SIGHUP"])
def test_cli_signal_in_the_start_window_still_reaps(case, tmp_path):
    """bb f-2, in a child process: a signal that lands after the fork inside Popen, or after Popen returned and before
    the reaping try, still ends the run only after its Lean is reaped (SIGINT as KeyboardInterrupt)."""
    door, gap, sig = case.split("-")
    signum, p, pid = run_cli_child(tmp_path, sig, door, gap)
    want = ["restored", "KeyboardInterrupt"] if sig == "SIGINT" else ["restored", "SystemExit"]
    assert p.stdout.split() == want, (p.returncode, p.stdout, p.stderr[-500:])
    assert sig == "SIGINT" or p.returncode == 128 + signum
    assert wait_for(lambda: not alive(pid), 5) and free_now()


# ---------------------------------------------------------------- s-1, s-2, s-3
def test_lean_cannot_use_the_lock_descriptor(tmp_path):
    out = tmp_path / "fstat.txt"
    w = script(tmp_path, "fdw.py", f"""
        import os, sys
        from telperion import mcp_kernel as MK
        from telperion import kernel_lock as KL
        from telperion.checks import lean_run
        MK.read_request(sys.stdin.buffer)
        ino = os.stat(os.path.join(KL.lock_dir(), KL.LOCK_NAME)).st_ino
        def same(n):
            try:
                return os.fstat(n).st_ino == ino
            except OSError:
                return False
        fd = next(n for n in range(3, 256) if same(n))
        probe = "import os, sys\\ntry:\\n    s = os.fstat(int(sys.argv[1])).st_ino == int(sys.argv[2])\\nexcept OSError:\\n    s = 'EBADF'\\nopen(sys.argv[3], 'w').write(str(s))"
        lean_run.run_lean([sys.executable, "-c", probe, str(fd), str(ino), {str(out)!r}], ".", 30)
        """)
    call([sys.executable, str(w)])
    assert out.read_text() in ("EBADF", "False")


def test_worker_stderr_bounded_and_off_the_server_stdout(monkeypatch, tmp_path, capfd):
    w = script(tmp_path, "noisy.py", OK_WORKER.format(before="sys.stderr.write('x' * (1024 * 1024)); "
                                                             "sys.stderr.flush()"))
    out = json.loads(call([sys.executable, str(w)]))
    captured = capfd.readouterr()
    assert out["detail"] == "FAKE OK" and captured.out == "" and "xxxx" not in captured.err


def test_flock_error_is_infra_not_a_traceback(door, monkeypatch, capsys):
    """bb m-2: an flock error other than "busy" is the lock refusing (INFRA 9), not a traceback."""
    import errno

    def bad(fd, op):
        raise OSError(errno.ENOLCK, "No locks available")
    monkeypatch.setattr(KL.mod.fcntl, "flock", bad)
    rc, j, _err = one_goal(capsys)
    assert rc == 9 and "flock failed" in j["detail"] and door.builds == []


def test_worker_start_failure_is_infra(tmp_path):
    """bb m-2: a worker that cannot be started is INFRA 9 after the reap, and the lock is free after."""
    out = json.loads(call([str(tmp_path / "no-such-worker")]))
    assert out["verdict"] == "INFRA" and "could not be started" in out["detail"] and free_now()


def test_worker_crash_stderr_tail_in_detail(tmp_path):
    """bb m-3: the last of the worker's stderr is in the INFRA detail, with the home directory written as ~."""
    home = os.path.expanduser("~")
    w = script(tmp_path, "crash.py", f"""
        import sys
        from telperion import mcp_kernel as MK
        MK.read_request(sys.stdin.buffer)
        sys.stderr.write("x" * 5000 + " boom in " + {home!r} + "/w.py")
        """)
    out = json.loads(call([sys.executable, str(w)]))
    assert out["verdict"] == "INFRA" and "; its stderr ends: xxxx" in out["detail"]
    assert out["detail"].endswith("x boom in ~/w.py") and home not in out["detail"]


def test_open_process_has_pass_fds():
    """bb m-6: the anyio in use has pass_fds on open_process (mcp_kernel.call passes the lock's descriptor)."""
    import inspect
    anyio = pytest.importorskip("anyio")
    assert "pass_fds" in inspect.signature(anyio.open_process).parameters


@pytest.mark.parametrize("case", ["checked", "refused"])
def test_mcp_json_matches_the_cli_json(case, door, capsys):
    """bb m-1: _cmd_prove_kernel keeps its own parse and pipeline call; kernel_prove_json (the worker's) must give the
    same telperion.prove/3 object (no limits, so nothing differs). Each run's own values aside: the timings, the fresh
    TpK_<rand> names, and the digests of what holds them (module md5s, the olean sha256)."""
    import re

    def norm(o):
        t = re.sub(r"TpK_[0-9a-f]{16}", "TpK_R", json.dumps(o))
        return json.loads(re.sub(r"\b[0-9a-f]{64}\b", "H64", re.sub(r"\b[0-9a-f]{32}\b", "H32", t)))
    expr = "1 + u" if case == "checked" else "1 + ("
    rc, j, _err = one_goal(capsys, expr)
    k = cli.kernel_prove_json(expr, "u", "ga")
    assert (rc, j["verdict"]) == ((0, "KERNEL_CHECKED") if case == "checked" else (10, "INPUT_REFUSED"))
    for o in (j, k):
        o["kernel"].pop("timings")
    assert norm(k) == norm(j)


def test_worker_reads_one_request_line():
    r, w = os.pipe()
    os.write(w, json.dumps({"expression": "1", "symbols": "u", "name": "ga"}).encode() + b"\nmore")
    os.close(w)
    with os.fdopen(r, "rb") as stream:
        req = MK.read_request(stream)
        assert req["name"] == "ga" and stream.read() == b"more"


# ---------------------------------------------------------------- the surface (static; section 5)
def _imports(path: Path) -> set:
    """The telperion modules a file imports (relative, or absolute under telperion), by dotted name."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    out = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.level:
            out |= {a.name for a in n.names} if n.module is None else {n.module}
        elif isinstance(n, ast.ImportFrom) and (n.module or "").startswith("telperion"):
            out.add(n.module[len("telperion."):])
    return out


def test_only_prove_kernel_reaches_the_kernel():
    srv = SRC / "telperion" / "mcp_server.py"
    assert not [m for m in _imports(srv) if m.split(".")[0] in ("kernel", "kernel_lock")]
    tree = ast.parse(srv.read_text(encoding="utf-8"))
    users = {f.name for f in tree.body if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef))
             for n in ast.walk(f) if isinstance(n, ast.ImportFrom) and n.module in ("mcp_kernel",)}
    kernelish = {f.name for f in tree.body if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef))
                 for n in ast.walk(f) if isinstance(n, ast.ImportFrom) and (n.module or "").startswith("kernel")}
    assert users == {"prove_kernel"} and kernelish == set()
    assert _imports(SRC / "telperion" / "mcp_kernel.py") <= {"cli", "checks", "kernel_lock"}
    assert _imports(SRC / "telperion" / "kernel_lock.py") == set()


def test_no_tool_takes_lean_text_but_audit_lean():
    tree = ast.parse((SRC / "telperion" / "mcp_server.py").read_text(encoding="utf-8"))
    lean_params = {(f.name, a.arg) for f in tree.body if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef))
                   for a in f.args.args if "lean" in a.arg.lower()}
    assert lean_params == {("audit_lean", "lean_text")}


def test_help_states_the_lock(capsys):
    with pytest.raises(SystemExit):
        cli.main(["prove", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    for phrase in ("One kernel check at a time per user and TELPERION_HOME", "the other commands that run Lean do not",
                   "TELPERION_KERNEL_LOCK_WAIT", "Ctrl-C, SIGTERM and SIGHUP end a run after its running Lean is reaped",
                   "leanlock, when present"):
        assert phrase in out, phrase
