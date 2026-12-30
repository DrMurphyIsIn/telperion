"""K-4 K4-4: the MCP tool prove_kernel (K4_4_NOTE v0.2 65c74a28; bb 1742bd7a). Needs the optional `mcp` extra, so this
whole module is one skipped item without it. K4-4b (bb f-3, which corrects 28a8532's statement and bb's own t-4): CI's
(3.14, sympy) job installs the extra, so this module runs in CI there, on Linux; the two 3.11 jobs skip it. These are
fakes: the K-4 block's B7 stays the only run against real Lean.

The tool is an `async def` (mcp 1.30.0 runs a plain-function tool on the server's event loop, F-c), so a second call
to the same server is answered INFRA while the first is in flight; a cancelled call is killed and reaped."""
from __future__ import annotations

import inspect
import json
import os
import subprocess
import sys
import textwrap
import time
from pathlib import Path

import pytest

pytest.importorskip("mcp")

import anyio  # noqa: E402

from telperion import mcp_server as S  # noqa: E402
from telperion.checks import lean_run  # noqa: E402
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

SRC = Path(__file__).resolve().parents[1] / "src"
SLEEPER = "import os, sys, time; open(sys.argv[1], 'w').write(str(os.getpid())); time.sleep(120)"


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


def worker(tmp_path, name, body) -> list[str]:
    p = tmp_path / name
    p.write_text(textwrap.dedent(body), encoding="utf-8")
    return [sys.executable, str(p)]


OK = """
import json, sys, time
from telperion import mcp_kernel as MK
from telperion.cli import kernel_infra_json
MK.read_request(sys.stdin.buffer)
MK.install_worker_signals(sys.stdin.buffer)
{before}
sys.stdout.write(json.dumps(json.loads(kernel_infra_json("FAKE OK"))) + "\\n")
"""

LEAN = """
import sys
from telperion import mcp_kernel as MK
from telperion.checks import lean_run
MK.read_request(sys.stdin.buffer)
MK.install_worker_signals(sys.stdin.buffer)
lean_run.run_lean([sys.executable, "-c", {sleeper!r}, {side!r}], ".", 600)
"""


def text_of(result) -> str:
    if isinstance(result, tuple):
        result = result[0]
    if isinstance(result, dict):
        return result.get("result", json.dumps(result))
    return "".join(getattr(c, "text", "") for c in result)


def test_prove_kernel_signature():
    ps = inspect.signature(S.prove_kernel).parameters
    assert list(ps) == ["expression", "symbols", "name"] and all(p.annotation in (str, "str") for p in ps.values())


def test_prove_kernel_is_async():
    assert inspect.iscoroutinefunction(S.prove_kernel)


def test_returns_prove3_json(monkeypatch, tmp_path):
    monkeypatch.setattr(MK.mod, "WORKER_ARGV", worker(tmp_path, "ok.py", OK.format(before="")))
    j = json.loads(anyio.run(S.prove_kernel, "1 + u", "u", "ga"))
    assert j["schema"] == "telperion.prove/4" and j["detail"] == "FAKE OK"   # R2-1a a-1: prove/4


def test_second_call_to_the_same_server_refused_while_the_first_runs(monkeypatch, tmp_path):
    started = tmp_path / "started"
    monkeypatch.setattr(MK.mod, "WORKER_ARGV", worker(tmp_path, "slow.py", OK.format(
        before=f"open({str(started)!r}, 'w').write('1'); time.sleep(4)")))
    got = {}

    async def main():
        async with anyio.create_task_group() as tg:
            async def first():
                got["first"] = text_of(await S.mcp.call_tool("prove_kernel", {"expression": "1 + u"}))
            tg.start_soon(first)
            with anyio.fail_after(30):
                while not started.exists():
                    await anyio.sleep(0.05)
            got["second"] = text_of(await S.mcp.call_tool("prove_kernel", {"expression": "1 + u"}))
            got["first_done_when_second_answered"] = "first" in got
    anyio.run(main)
    second = json.loads(got["second"])
    assert second["verdict"] == "INFRA" and second["detail"].endswith(KL.BUSY)
    assert not got["first_done_when_second_answered"] and json.loads(got["first"])["detail"] == "FAKE OK"


def test_call_to_a_second_server_refused(monkeypatch, tmp_path):
    marker = tmp_path / "worker_started"
    monkeypatch.setattr(MK.mod, "WORKER_ARGV", worker(tmp_path, "mark.py", f"open({str(marker)!r}, 'w').write('1')"))
    holder = subprocess.Popen([sys.executable, "-c", "import sys\nfrom telperion import kernel_lock as KL\n"
                               "h = KL.try_take(); print('held' if h else 'busy', flush=True); sys.stdin.read()"],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert holder.stdout.readline().strip() == "held"
    j = json.loads(anyio.run(S.prove_kernel, "1 + u", "u", "ga"))
    holder.stdin.close()
    holder.wait(timeout=10)
    assert j["verdict"] == "INFRA" and j["detail"].endswith(KL.BUSY) and not marker.exists()


def test_client_cancel_kills_and_reaps_the_run(monkeypatch, tmp_path):
    side = tmp_path / "lean.pid"
    monkeypatch.setattr(MK.mod, "WORKER_ARGV", worker(tmp_path, "lean.py", LEAN.format(sleeper=SLEEPER, side=str(side))))
    monkeypatch.setattr(MK.mod, "GRACE", 1.0)

    async def main():
        async with anyio.create_task_group() as tg:
            tg.start_soon(S.prove_kernel, "1 + u", "u", "ga")
            with anyio.fail_after(30):
                while not side.exists():
                    await anyio.sleep(0.05)
            tg.cancel_scope.cancel()
    anyio.run(main)
    assert not alive(int(side.read_text()))
    h = KL.try_take()
    assert h is not None
    h.release()


def test_prove_kernel_docstring():
    doc = " ".join((S.prove_kernel.__doc__ or "").split())
    for phrase in ("the result is an unconditional answer only when proved is true",     # R2-1a a-1 (2.9.2)
                   "A minute or more per goal (measured on one machine; less than half of that is Lean)",
                   "Lean runs on generated text with no OS sandbox",
                   "One kernel check at a time per user and TELPERION_HOME",
                   "before its input is read, so a malformed input then gets 9, not 10", "at most 1200 s",
                   "If the client cancels the call", "without cancelling leaves the run to finish"):
        assert phrase in doc, phrase


def test_discharge_goal_has_no_kernel():
    assert "kernel" not in inspect.signature(S.discharge_goal).parameters


def test_tool_limits_applied(monkeypatch):
    j = json.loads(anyio.run(S.prove_kernel, "u + " * 600 + "u", "u", "ga"))
    assert j["verdict"] == "INPUT_REFUSED" and "longer than 2000 characters" in j["detail"]


def test_instructions_text():
    text = S.mcp.instructions or ""
    assert "prove_kernel alone gives a kernel check" in text and "No tool here compiles Lean" not in text
