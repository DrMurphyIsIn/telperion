"""Run a Lean command (``[wrapper..., <pinned lean>, ...]``) so that nothing it spawns outlives it. The one runner of
the checks (negation_probe, fingerprint, lean_replay). Two properties, both so that a daemon left behind by a compiled
body cannot act after the run:

* the process GROUP is reaped after EVERY run (SIGTERM, a short grace, SIGKILL), not only on timeout;
* only the leader is waited for. Output goes to unnamed temporary files, not pipes, so a daemon that inherited
  stdout cannot keep the run open (``communicate`` would wait for its EOF, i.e. for the daemon to finish its work).
  Stdin, when given, is fed through a pipe by a thread, so it is never on disk.

A process that calls ``setsid`` leaves the group and is not reaped: this is not a sandbox.

K-4 K4-4 (bb r-6): the group is also reaped when ANY exception leaves the wait (KeyboardInterrupt and the CLI kernel
doors' SIGTERM/SIGHUP included), before the exception leaves run_lean. And (bb r-3, r-7) when TELPERION_LEAN_PGID_FILE
is set (only the MCP worker sets it), each run records ``start <pgid>`` after its Popen and ``end <pgid>`` after its
reap, one O_APPEND write each to a file opened with O_NOFOLLOW (0600); the variable is removed from the Lean child's
environment.

K4-4b (bb f-2): EVERY run marks a start window, from just before its Popen until it is inside the try whose
`except BaseException` reaps (after the start line, when there is one). `defer_or_exit` is the handler of the MCP
worker (SIGTERM, installed in its main thread; its stdin-EOF watcher ends it by sending itself SIGTERM) and of the CLI
kernel doors (SIGTERM, SIGHUP and SIGINT, while the door runs). A signal inside the window is held and acted on once
the run is inside that try, so it ends the run through the reap; one that arrives while Popen raises is acted on at
once (no Lean was started). Outside the window the handler ends the run at once (SystemExit 128 + n; KeyboardInterrupt
for SIGINT), and every such point is before the window, inside the try, or after the reap. So neither the worker nor
a CLI kernel door ends between a Lean's start and its record or its reap. A blocked signal is not used: a blocked
SIGTERM would be inherited by every Lean through fork and exec, whereas a handler is reset at exec. Without the
handler (the other commands, Python's default SIGINT), the window changes nothing: only defer_or_exit reads it
(K4-5b, bb d-2). One window per process: run_lean called from a second thread while another run is in its window
would break it (signal handlers run in the main thread; no thread of the kernel path calls run_lean today).

Limits, stated: SIGKILL (no handler can run); a process that calls setsid; and a process group id reused after its
group ended and before a reap that names it (the reap after a leader was waited; bb m-4). Not measured here (bb f-3's
reading): on Linux a group whose only member is an unwaited leader accepts signals, so reap_group would wait out its
grace twice before the leader is waited (macOS answers EPERM at once): a slower return, not a Lean left running.
"""
from __future__ import annotations

import os
import signal
import subprocess
import tempfile
import threading
import time
from pathlib import Path

PGID_VAR = "TELPERION_LEAN_PGID_FILE"
#: bb r-7, f-2: open from just before a run's Popen until the run is inside its reaping try; a signal that arrives
#: while it is open is held in "pending" and acted on there.
_WINDOW = {"open": False, "pending": None}


def _end(signum: int):
    """The ending a signal asks for: KeyboardInterrupt for SIGINT (as Python's default handler), else
    SystemExit(128 + n)."""
    if signum == signal.SIGINT:
        raise KeyboardInterrupt
    raise SystemExit(128 + signum)


def defer_or_exit(signum, _frame) -> None:
    """The handler of the MCP worker (SIGTERM) and of the CLI kernel doors (SIGTERM, SIGHUP, SIGINT), main thread only:
    inside a run's start window, defer; else end the run at once (`_end`), which run_lean's reap on any exit turns into
    a reaped Lean."""
    if _WINDOW["open"]:
        _WINDOW["pending"] = signum
        return
    _end(signum)


def _act_on_pending() -> None:
    """Close the window; then end the run if a signal was held in it."""
    _WINDOW["open"] = False
    sig, _WINDOW["pending"] = _WINDOW["pending"], None
    if sig is not None:
        _end(sig)


def _record(path: str, line: str) -> None:
    """One O_APPEND write of `line` to the pgid record (O_NOFOLLOW, 0600)."""
    fd = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        os.write(fd, (line + "\n").encode("ascii"))
    finally:
        os.close(fd)


def _feed(pipe, data: str) -> None:
    try:
        pipe.write(data.encode("utf-8"))
        pipe.close()
    except (BrokenPipeError, OSError):
        pass


def reap_group(pgid: int, grace: float) -> None:
    """SIGTERM the process group, wait up to `grace` s for it to empty, then SIGKILL it (and wait again).

    EPERM counts as empty: macOS returns it when the only members left are zombies (an unwaited leader), and a group
    with any live member of ours accepts the signal."""
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(pgid, sig)
        except (ProcessLookupError, PermissionError):
            return
        deadline = time.monotonic() + grace
        while time.monotonic() < deadline:
            try:
                os.killpg(pgid, 0)
            except (ProcessLookupError, PermissionError):
                return
            time.sleep(0.05)


#: The most output a run may write, per stream (final review M4); more is OutputLimitExceeded.
MAX_OUTPUT = 64 * 1024 * 1024


class OutputLimitExceeded(OSError):
    """A run wrote more than its output bound to stdout or stderr; the run was killed. Callers that catch OSError
    report it as ERROR, like a run that did not finish."""


def run_lean(cmd: list[str], cwd: Path, timeout: int, input: str | None = None,
             env: dict[str, str] | None = None, max_output: int = MAX_OUTPUT) -> tuple[int, str]:
    """(returncode, stdout + stderr) of `cmd` in its own session, with `input` on stdin if given and `env` as its
    environment if given. When the leader exits, the rest of its process group is reaped (1 s grace). On the
    wall-clock timeout the whole group gets SIGTERM (leanlock's trap then frees its slot) and, 5 s later, SIGKILL;
    TimeoutExpired is then re-raised. Output is bounded: once stdout or stderr holds more than `max_output` bytes
    (checked every 0.2 s while the run lasts, and at its end) the group is reaped the same way and
    OutputLimitExceeded is raised."""
    record = os.environ.get(PGID_VAR)
    if record is not None:                              # K4-4: Lean never sees where the parent reads
        env = {k: v for k, v in (os.environ if env is None else env).items() if k != PGID_VAR}
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        def too_big() -> bool:
            return max(os.fstat(out.fileno()).st_size, os.fstat(err.fileno()).st_size) > max_output
        feeder, started = None, False
        _WINDOW["open"], _WINDOW["pending"] = True, None     # bb r-7, f-2: from before the Popen to inside the try
        try:
            p = subprocess.Popen(cmd, cwd=cwd, env=env,
                                 stdin=subprocess.PIPE if input is not None else subprocess.DEVNULL,
                                 stdout=out, stderr=err, start_new_session=True)
        except BaseException:                           # no Lean started: a held signal is acted on now
            _act_on_pending()
            raise
        try:
            try:
                if record is not None:
                    _record(record, f"start {p.pid}")   # a failure here is reaped below, with no end line
                    started = True
            finally:
                _act_on_pending()                       # inside the try: a held signal ends the run through the reap
            if input is not None:
                feeder = threading.Thread(target=_feed, args=(p.stdin, input), daemon=True)
                feeder.start()
            deadline = time.monotonic() + timeout
            while True:
                try:
                    p.wait(timeout=max(0.0, min(0.2, deadline - time.monotonic())))
                    break
                except subprocess.TimeoutExpired:
                    if too_big():
                        reap_group(p.pid, 5.0)
                        p.wait()
                        raise OutputLimitExceeded(f"the run wrote more than {max_output} bytes of output") from None
                    if time.monotonic() >= deadline:
                        reap_group(p.pid, 5.0)
                        p.wait()
                        raise subprocess.TimeoutExpired(cmd, timeout) from None
        except BaseException:                           # bb r-6: reap on ANY exit, then let it go on
            reap_group(p.pid, 5.0)
            try:
                p.wait(timeout=10)
            except BaseException:                       # noqa: BLE001 -- the first exception is the one raised
                pass
            if started:
                try:
                    _record(record, f"end {p.pid}")
                except OSError:                         # K4-5 (bb n-1): the first exception is the one raised
                    pass
            raise
        finally:
            if feeder is not None:
                feeder.join(timeout=5)
        reap_group(p.pid, 1.0)
        if record is not None:
            _record(record, f"end {p.pid}")
        if too_big():
            raise OutputLimitExceeded(f"the run wrote more than {max_output} bytes of output")
        out.seek(0)
        err.seek(0)
        text = out.read().decode("utf-8", "replace") + err.read().decode("utf-8", "replace")
    return p.returncode, text
