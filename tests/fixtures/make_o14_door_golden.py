"""O-14 (O14_NOTE v0.3 r-6, a-7): writes tests/fixtures/o14_door_golden.json, the accepted controls' answers on the
CLI doors probe, diagnose, ties, hunt and sonc and on the four MCP tools that run them, made before any src change of
its step (O-14 commit 1 at e291dd7; remade for O-14b2 with sonc's polynomial C-1, bb f-2). The file records the
commit, the interpreter and sympy versions; tests/test_o14_doors.py's T-2 and T-6 compare against it and skip, with
the reason, when Python's major.minor or sympy's version differ (bb f-1; an answer's formatting can move with sympy).
hunt runs with its default seed (hunt_minimum's own random.Random(0)) and diagnose with its own seeded search, so a
given argv is deterministic.
Usage (from the repository root): python tests/fixtures/make_o14_door_golden.py"""
from __future__ import annotations

import contextlib
import io
import json
import platform
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))

import sympy as sp  # noqa: E402

from telperion import cli  # noqa: E402

CONTROLS = {"C-1": "(1 + u)/(u + 1) - 1/(u + 2)", "C-2": "u - 1", "C-3": "(u - 1)**2"}
#: O-14b2 (bb f-2): sonc's C-1 is a polynomial (an answer, not sonc's old PolynomialError on a rational function)
SONC_CONTROLS = {**CONTROLS, "C-1": "u**2 - 2*u + 2"}
CLI_ARGV = {
    "probe": lambda e: ["probe", e, "--symbols", "u"],
    "diagnose": lambda e: ["diagnose", e, "--symbols", "u", "--trials", "50"],
    "ties": lambda e: ["ties", e, "--symbols", "u"],
    "hunt": lambda e: ["hunt", e, "--symbols", "u", "--iters", "5", "--restarts", "1"],
    "sonc": lambda e: ["sonc", e, "--symbols", "u"],
}
MCP_CALLS = {
    "polya_probe": lambda e: ("polya_probe", {"expression": e, "symbols": "u"}),
    "diagnose": lambda e: ("diagnose", {"target": e, "symbols": "u", "trials": 50}),
    "ties": lambda e: ("ties", {"expression": e, "symbols": "u"}),
    "hunt": lambda e: ("hunt", {"expression": e, "symbols": "u", "iters": 5}),
}


def run_cli(argv: list) -> dict:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = cli.main(argv)
        except SystemExit as e:
            rc = e.code
        except Exception as e:  # noqa: BLE001 -- recorded, so a control that raises at the base is a finding
            return {"argv": argv, "raises": type(e).__name__}
    return {"argv": argv, "rc": rc, "stdout": out.getvalue()}


def run_mcp(tool: str, kwargs: dict) -> dict:
    from telperion import mcp_server as S
    try:
        return {"tool": tool, "kwargs": kwargs, "text": getattr(S, tool)(**kwargs)}
    except Exception as e:  # noqa: BLE001
        return {"tool": tool, "kwargs": kwargs, "raises": type(e).__name__}


def main() -> None:
    head = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    golden = {"generated_at_commit": head, "python": platform.python_version(), "sympy": sp.__version__,
              "cli": {door: {c: run_cli(f(e)) for c, e in (SONC_CONTROLS if door == "sonc" else CONTROLS).items()}
                      for door, f in CLI_ARGV.items()},
              "mcp": {tool: {c: run_mcp(*f(CONTROLS[c])) for c in ("C-1", "C-2")} for tool, f in MCP_CALLS.items()}}
    path = ROOT / "tests" / "fixtures" / "o14_door_golden.json"
    path.write_text(json.dumps(golden, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"wrote {path.name} at {head[:7]} (Python {golden['python']}, sympy {golden['sympy']})")


if __name__ == "__main__":
    main()
