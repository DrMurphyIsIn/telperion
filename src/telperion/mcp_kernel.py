"""The MCP tool prove_kernel's door (K-4 K4-4; K4_SHEET v0.4 section 4; K4_4_NOTE v0.2 65c74a28; bb's reviews
daa56a42 and 1742bd7a). It imports nothing from mcp, so it is tested without the optional extra.

`call(expression, symbols, name)` (awaited by the async tool, so the server's event loop never blocks):
1. the deadline: DEADLINE_MAX (1200 s), lowered by TELPERION_MCP_DEADLINE (digits, 1 to 1200; else INFRA 9);
2. the lock: ONE try (kernel_lock.try_take). Held: INFRA 9 "another kernel check is running", before the input is
   read, so a malformed input then gets 9, not 10. No worker starts;
3. the worker: `python -m telperion.mcp_kernel --worker`, in a new session, with close_fds and the lock's descriptor
   passed in (pass_fds): the server and the worker hold the same open file description, so the lock is freed only when
   both are gone, and a server killed mid-call does not free it while the worker lives (bb r-1). The request is ONE
   line on its stdin, which stays open; its end of file means the server is gone (bb s-3). Its stdout and stderr go to
   temporary files, never to the server's stdout (the protocol channel of a stdio server; bb s-2);
4. the wait, under the deadline. At the deadline, on cancellation (the request's cancel scope), and on any other
   exception, the reap runs in a shielded scope: the worker's group (SIGTERM, grace, SIGKILL) until it is empty; then
   the Lean process record is read (bb r-3 a: only now, so no line can follow the read) and every started Lean group
   with no end line is reaped; only then is the lock descriptor closed;
5. the answer: the worker's stdout only as exactly one JSON object of at most 1 MiB with the telperion.prove/4 keys
   (R2-1a a-1), whose rendered statement's renderer digest is the current one (h-2: a same-run object);
   anything else is INFRA 9 (bb t-2), whose detail ends with the last 300 bytes of the worker's stderr, the home
   directory written as ~ (K4-4b, bb m-3). A worker that cannot be started or sent its request is INFRA 9 too (bb
   m-2), after the same reap.
The record is read strictly (bb r-3 d): every line `start <digits>` or `end <digits>`, else the call is INFRA 9 after
reaping what parses; group 0 or 1, the server's own group and its parent's are never signalled.

The worker (`worker_main`) installs lean_run.defer_or_exit for SIGTERM in its main thread and starts one watcher thread
that reads its stdin to end of file and then sends the worker SIGTERM. A SIGTERM inside a Lean's start window (from
before its Popen until run_lean is inside its reaping try, after the record line; bb r-7, f-2) is deferred until then,
so the worker never ends between starting a Lean and recording or reaping it; outside the window it ends the run
through run_lean's reap on any exit.

`pass_fds` on anyio.open_process (bb m-6): present in the anyio we test with (4.15.1; mcp 1.30.0 asks anyio>=4.5);
which anyio first had it is not checked here, and a test fails wherever the installed anyio lacks it.

Limits, stated: a SIGKILL of BOTH the server and the worker while a Lean runs leaves that Lean alive to its own end,
bounded by its --memory and with no timeout over it; a process that calls setsid leaves every group recorded; a
process group id reused by the system between a group's end and a reap that names it (the worker's group after it was
waited, or a recorded Lean whose end line was not written) would be signalled, which safe_groups cannot see (bb m-4).
On Linux the reap of an unwaited leader waits out its grace (lean_run's docstring). This is not a sandbox."""
from __future__ import annotations

import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading

from . import kernel_lock
from .checks import lean_run

#: The tool's limits for parse_goal (the CLI keeps parse_goal's defaults).
MCP_LIMITS = {"max_chars": 2000, "max_symbols": 8, "one_line": True, "exp_bits": 16, "const_bits": 100_000}
DEADLINE_VAR = "TELPERION_MCP_DEADLINE"
DEADLINE_MAX = 1200
OUT_MAX = 1024 * 1024
GRACE = 5.0
WORKER_ARGV = [sys.executable, "-m", "telperion.mcp_kernel", "--worker"]
_RECORD_LINE = re.compile(r"(start|end) ([0-9]+)")


def read_deadline() -> int:
    raw = os.environ.get(DEADLINE_VAR)
    if raw is None:
        return DEADLINE_MAX
    if not re.fullmatch(r"[0-9]+", raw) or not 1 <= int(raw) <= DEADLINE_MAX:
        raise ValueError(f"{DEADLINE_VAR} must be an integer from 1 to {DEADLINE_MAX} (seconds), not {raw[:40]!r}")
    return int(raw)


def read_record(path: str) -> tuple[list[int], bool]:
    """(the started groups with no end line, the record is well formed)."""
    started, ended, ok = [], set(), True
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    except FileNotFoundError:
        return [], True
    except OSError:
        return [], False
    with os.fdopen(fd, "rb") as fh:
        data = fh.read(OUT_MAX)
    for line in data.decode("ascii", "replace").splitlines():
        m = _RECORD_LINE.fullmatch(line)
        if not m:
            ok = False
            continue
        (started.append if m.group(1) == "start" else ended.add)(int(m.group(2)))
    return [g for g in dict.fromkeys(started) if g not in ended], ok


def safe_groups(groups) -> list[int]:
    """Never group 0 or 1, this process's own group, or its parent's (bb r-3 d)."""
    own = {0, 1, os.getpgrp()}
    try:
        own.add(os.getpgid(os.getppid()))
    except OSError:
        pass
    return [g for g in groups if g > 1 and g not in own]


def finish(pid: int | None, record: str, held) -> bool:
    """The reap, in order (module docstring, step 4). Returns whether the record was well formed."""
    try:
        if pid is not None:
            lean_run.reap_group(pid, GRACE)
        groups, ok = read_record(record)
        for g in safe_groups(groups):
            lean_run.reap_group(g, GRACE)
        return ok
    finally:
        held.release()


def stderr_tail(stream, size: int = 300) -> str:
    """The last `size` characters of the worker's stderr for an INFRA detail (bb m-3): "" if empty, else "; its stderr
    ends: ..." with the home directory written as ~. The home directory is masked BEFORE the cut (K4-5, bb n-3), and
    no piece of it is kept (K4-5b, bb a-1): the read reaches back 4 * size + 4 * len(home) + 16 bytes (enough for
    `size` characters of up to 4 bytes each, plus a whole home path); after the mask no whole home path is left, so
    an unmasked piece can only be one cut by the start of the read, within its first len(home) characters, which are
    dropped when the read did not start at the beginning."""
    home = os.path.expanduser("~")
    home = home if home and home != "~" else ""
    try:
        stream.seek(0, os.SEEK_END)
        n = stream.tell()
        start = max(0, n - (4 * size + 4 * len(home) + 16))
        stream.seek(start)
        text = stream.read().decode("utf-8", "replace")
    except OSError:
        return ""
    if home:
        text = text.replace(home, "~")
        if start > 0:
            text = text[len(home):]
    text = text[-size:].strip()
    return f"; its stderr ends: {text}" if text else ""


def accept_output(data: bytes, reference_keys: set) -> dict | None:
    """The worker's stdout as one prove/4 object, or None (bb t-2). R2-1a a-1 (h-2): the object is this call's own,
    so a rendered statement's renderer digest must be the current one (cli.render_digest); a stored object of another
    renderer version is a well-formed record of its time, but never this call's answer."""
    if len(data) > OUT_MAX:
        return None
    try:
        obj = json.loads(data.decode("utf-8"))
    except (ValueError, UnicodeDecodeError):
        return None
    if not isinstance(obj, dict) or obj.get("schema") != "telperion.prove/4" or set(obj) != reference_keys:
        return None
    k = obj.get("kernel")
    prov = k.get("provenance") if isinstance(k, dict) else None
    if isinstance(prov, dict) and prov.get("kind") == "rendered":
        from .cli import render_digest
        if prov.get("renderer_digest") != render_digest():
            return None
    return obj


async def call(expression: str, symbols: str, name: str, *, argv: list[str] | None = None) -> str:
    """prove_kernel's whole call (module docstring)."""
    import anyio

    from .cli import kernel_infra_json

    try:
        deadline = read_deadline()
        held = kernel_lock.try_take()
    except ValueError as exc:
        return kernel_infra_json(str(exc))
    if held is None:
        return kernel_infra_json(kernel_lock.BUSY)
    reference = set(json.loads(kernel_infra_json("x")))
    workdir = tempfile.mkdtemp(prefix="telperion_mcp_")
    record = os.path.join(workdir, "pgids")
    env = dict(os.environ, **{lean_run.PGID_VAR: record})
    out_f, err_f = tempfile.TemporaryFile(), tempfile.TemporaryFile()
    proc, answer, well_formed = None, None, True
    try:
        try:
            try:
                proc = await anyio.open_process(argv or WORKER_ARGV, stdin=subprocess.PIPE, stdout=out_f,
                                                stderr=err_f, env=env, start_new_session=True, pass_fds=(held.fd,))
                request = json.dumps({"expression": expression, "symbols": symbols, "name": name}) + "\n"
                await proc.stdin.send(request.encode("utf-8"))
            except Exception as exc:                     # bb m-2: INFRA after the reap, not a tool error
                answer = kernel_infra_json(f"the worker could not be started or sent its request "
                                           f"({type(exc).__name__})")
            else:
                with anyio.move_on_after(deadline) as scope:
                    await proc.wait()
                if scope.cancelled_caught:
                    answer = kernel_infra_json(f"the call's deadline ({deadline} s) passed; its processes were killed")
        finally:
            with anyio.CancelScope(shield=True):
                well_formed = await anyio.to_thread.run_sync(finish, proc.pid if proc else None, record, held)
                if proc is not None:
                    try:
                        await proc.stdin.aclose()
                    except Exception:                    # noqa: BLE001 -- the worker is already gone
                        pass
        if not well_formed:
            return kernel_infra_json("the Lean process record is malformed; what parsed was reaped")
        if answer is not None:
            return answer
        out_f.seek(0)
        obj = accept_output(out_f.read(OUT_MAX + 1), reference)
        if obj is None:
            return kernel_infra_json("the worker's output is not one prove/4 object" + stderr_tail(err_f))
        return json.dumps(obj)
    finally:
        out_f.close()
        err_f.close()
        shutil.rmtree(workdir, ignore_errors=True)


def read_request(stream) -> dict:
    """ONE line from the worker's stdin (bb s-3): {"expression", "symbols", "name"}, all strings."""
    line = stream.readline(64 * 1024)
    req = json.loads(line.decode("utf-8"))
    if not isinstance(req, dict) or set(req) != {"expression", "symbols", "name"} or \
            not all(isinstance(v, str) for v in req.values()):
        raise ValueError("the request is not one {expression, symbols, name} line")
    return req


def _watch_eof(stream) -> None:
    """The worker's watcher: stdin's end of file means the server is gone; end through the SIGTERM path.

    K4-5e (bb c-1): it reads the DESCRIPTOR, taken once from the stream, with os.read, so it holds no reader lock. It
    used to read the BufferedReader, and at interpreter shutdown, after worker_main had returned, finalization closed
    that reader while this daemon thread was blocked in it holding its lock: the worker aborted after its answer was
    written. An OSError on the descriptor counts as end of file. (bb c-4) Any bytes read_request's readline read ahead
    stay in the reader; the server sends exactly one line, so the watcher only ever waits for the end of file."""
    fd = stream.fileno()
    while True:
        try:
            if not os.read(fd, 4096):
                break
        except OSError:
            break
    os.kill(os.getpid(), signal.SIGTERM)


def install_worker_signals(stream) -> threading.Thread:
    """The worker's ending paths (module docstring): the handler first, then the one watcher thread."""
    signal.signal(signal.SIGTERM, lean_run.defer_or_exit)
    t = threading.Thread(target=_watch_eof, args=(stream,), daemon=True)
    t.start()
    return t


def worker_main() -> int:
    stdin = sys.stdin.buffer
    req = read_request(stdin)
    install_worker_signals(stdin)
    from .cli import kernel_prove_json

    obj = kernel_prove_json(req["expression"], req["symbols"], req["name"], limits=MCP_LIMITS, lock=None)
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":                                # pragma: no cover -- the worker's entry
    if sys.argv[1:] == ["--worker"]:
        sys.exit(worker_main())
    sys.exit("telperion.mcp_kernel: run as the MCP tool's worker only (--worker)")
