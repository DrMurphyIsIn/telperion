"""A test's child process builds its environment from the parent's (Round One C-5b; bb R-85 (b)).

PYTHONPATH is src/ FIRST, then the inherited value, never replaced, so whatever the parent's environment carries on
it reaches the child too; empty parts are dropped (an empty entry would be the child's current directory). The rule is
held by tests/test_r1c_o9b_child_env.py, which also names the children that may not inherit (isolated, or built from
nothing) with their reasons."""
from __future__ import annotations

import os
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "src"


def child_pythonpath() -> str:
    """src/ first, then each non-empty part of the inherited PYTHONPATH, in order."""
    inherited = os.environ.get("PYTHONPATH", "").split(os.pathsep)
    return os.pathsep.join(p for p in (str(SRC), *inherited) if p)


def child_env(**extra: str) -> dict:
    """The parent's environment with PYTHONPATH from child_pythonpath(), and `extra` on top."""
    return {**os.environ, "PYTHONPATH": child_pythonpath(), **extra}
