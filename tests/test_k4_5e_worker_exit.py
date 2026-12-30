"""K-4 K4-5e (bb FIT, the note is his message, c-1..c-5): the MCP worker ends cleanly after a successful call.

At 28a8532..7725ea4 the worker's stdin watcher read `sys.stdin.buffer`, so at interpreter shutdown, after worker_main
returned, finalization closed that BufferedReader while the daemon watcher thread was blocked inside its read holding
the reader's lock, and the worker aborted (SIGABRT, "Fatal Python error: _enter_buffered_busy") after its JSON was
written and flushed. The server does not read the worker's return code, so no verdict changed; no test asserted the
worker's exit. Now the watcher reads the descriptor itself (os.read on the fd, no reader lock; an OSError counts as end
of file). No Lean: the worker runs on k4_world's fake world."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import textwrap
from pathlib import Path
from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)

ROOT = Path(__file__).resolve().parents[1]

WORKER = """
import sys
from pathlib import Path
sys.path.insert(0, {tests!r})
import pytest
from k4_world import BatchWorld, gev
from telperion import mcp_kernel as MK
from telperion import prove as prove_mod
mp = pytest.MonkeyPatch()
w = BatchWorld(mp, Path({tmp!r}))
mp.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
sys.exit(MK.worker_main())
"""


def test_worker_exits_zero_after_a_successful_call(tmp_path):
    """c-3: a real worker process, its stdin HELD OPEN by the parent until the worker has exited (as the server holds
    it): return code 0, one prove/4 line on stdout, no "Fatal Python error" on stderr."""
    script = tmp_path / "worker.py"
    script.write_text(textwrap.dedent(WORKER.format(tests=str(ROOT / "tests"), tmp=str(tmp_path / "world"))),
                      encoding="utf-8")
    (tmp_path / "world").mkdir()
    env = child_env(TELPERION_HOME=str(tmp_path / "home"),
               TELPERION_KERNEL_LEDGER="off", PYTHONDONTWRITEBYTECODE="1")
    env.pop("TELPERION_LEAN_PGID_FILE", None)
    p = subprocess.Popen([sys.executable, str(script)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, env=env)
    p.stdin.write(json.dumps({"expression": "1 + u", "symbols": "u", "name": "ga"}).encode() + b"\n")
    p.stdin.flush()
    try:
        rc = p.wait(timeout=120)                        # stdin still open: the worker must end on its own
        out, err = p.stdout.read().decode(), p.stderr.read().decode()
    finally:
        p.stdin.close()
    lines = out.splitlines()
    assert "Fatal Python error" not in err, err[-600:]
    assert rc == 0, (rc, err[-600:])
    assert len(lines) == 1 and json.loads(lines[0])["schema"] == "telperion.prove/4"   # R2-1a a-1: prove/4
    assert json.loads(lines[0])["verdict"] == "KERNEL_CHECKED"
