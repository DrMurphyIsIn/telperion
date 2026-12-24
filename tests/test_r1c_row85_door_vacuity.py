"""R1C backlog row 85 (bb R-481): every kernel door passes the vacuity function, so the kernel verdict's label
"vacuity not examined" (the path with no vacuity function) cannot reach a door unseen.

`prove --kernel` (one goal) is pinned by tests/test_k3_kernel_vacuity.py::test_the_kernel_door_passes_vacuity_outcome.
This file pins the other three routes the same way: the pipeline entry is replaced by a recorder, the REAL door is
called, and the keyword `vacuity` must be `telperion.kernel_vacuity.vacuity_outcome` itself.
- D-B: `prove --kernel --json --goals FILE` (cli._cmd_prove_goals -> kernel.batch.prove_batch);
- D-M: the MCP kernel worker (mcp_kernel.worker_main -> cli.kernel_prove_json -> KernelPipeline.prove);
- D-T: the tactic's version-2 kernel route (tactic._discharge_v2 -> cli.kernel_prove_json -> KernelPipeline.prove).
"""
from __future__ import annotations

import io
import json
import sys

import pytest

from telperion import kernel_vacuity as KV
from telperion.kernel import pipeline as P


class _Stop(Exception):
    """Raised by the recorders: nothing past the pipeline entry runs."""


def _recorder(seen: dict):
    def record(*_a, **kw):
        seen.update(kw)
        raise _Stop()
    return record


def test_d_b_the_goals_door_passes_vacuity_outcome(tmp_path, monkeypatch):
    from telperion import cli
    from telperion.kernel import batch
    seen: dict = {}
    monkeypatch.setattr(batch, "prove_batch", _recorder(seen))
    f = tmp_path / "goals.jsonl"
    f.write_text(json.dumps({"expression": "1 + u", "symbols": "u", "name": "ga"}) + "\n", encoding="utf-8")
    with pytest.raises(_Stop):
        cli.main(["prove", "--kernel", "--json", "--goals", str(f)])
    assert seen.get("vacuity") is KV.vacuity_outcome


def test_d_m_the_mcp_worker_passes_vacuity_outcome(monkeypatch):
    from telperion import mcp_kernel
    seen: dict = {}
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(_recorder(seen)))
    monkeypatch.setattr(mcp_kernel, "install_worker_signals", lambda stream: None)

    class In:
        buffer = io.BytesIO(json.dumps({"expression": "1 + u", "symbols": "u", "name": "ga"}).encode() + b"\n")
    monkeypatch.setattr(sys, "stdin", In)
    monkeypatch.setattr(sys, "stdout", io.StringIO())
    with pytest.raises(_Stop):
        mcp_kernel.worker_main()
    assert seen.get("vacuity") is KV.vacuity_outcome


def test_d_t_the_tactic_kernel_route_passes_vacuity_outcome(monkeypatch):
    from telperion import tactic
    seen: dict = {}
    monkeypatch.setattr(P.KernelPipeline, "prove", staticmethod(_recorder(seen)))
    with pytest.raises(_Stop):
        tactic._discharge_v2("1 + u", "u", "ga")
    assert seen.get("vacuity") is KV.vacuity_outcome
