"""Two test files that must pass when run ALONE, each in its own process (backlog rows 81 and 82; the nits train,
NITS_TRAIN_NOTE v0.3; bb R-508, R-511).

A test file can pass in the full suite and fail alone: an earlier file in the same process imports a module, or
spends a once-per-process notice, and the file relied on that without saying so. Each file below did, and each is
listed with its backlog row:
- tests/test_k3_cli_vacuity.py (row 81): a test patched prove.prove_goal while telperion.tactic was first imported,
  so tactic bound the patched function;
- tests/test_k2_cli.py (row 82): the once-per-process "no Lean lock wrapper" line came before the INFRA line.
This row runs each file in a child pytest and requires exit 0. Exit 5 (nothing collected) is a failure too.

The child is held by the no-lake guard twice (note v0.3, f-1):
- it inherits this process's guarded environment (child_env);
- its own tests/conftest.py builds its own guard, since no --lean-block is passed.
Before the child starts, this row checks that the environment it passes holds no PATH entry with a Lean tool, except
the guard's own shim folder. It reads that by conftest's own predicate. After the child ends, it checks that the child
left no nolake_blocked_calls log. Under --lean-block there is no guard in this process, so the row SKIPS rather than
start a child with the real tools on PATH.

Its limits: it holds only the files it lists (two of the suite's test files). A file-alone fault elsewhere is not
seen; running every file alone is a matrix of its own.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

import conftest
from child_env import child_env

ROOT = Path(__file__).resolve().parents[1]
#: Each file, by its backlog row.
FILE_ALONE = {"tests/test_k3_cli_vacuity.py": "row 81", "tests/test_k2_cli.py": "row 82"}


def _blocked_logs() -> set:
    return {p.name for p in ROOT.glob("nolake_blocked_calls_*.log")}


@pytest.mark.parametrize("path", list(FILE_ALONE), ids=[Path(p).stem for p in FILE_ALONE])
def test_file_runs_alone(path):
    if not conftest.GUARD_ACTIVE:
        pytest.skip("the file-alone row runs only under the no-lake guard")
    env = child_env(PYTHONDONTWRITEBYTECODE="1")
    # The guard's own shim folder, as conftest builds it (_sandbox / home / .elan / bin), read from conftest itself.
    shim = str(conftest._sandbox / "home" / ".elan" / "bin")
    # conftest._clean_path is the guard's own predicate (an entry is dropped iff it holds one of conftest.TOOLS),
    # read through its private name so that this row cannot drift from the guard (bb R-511 Q-5).
    tools = [d for d in env["PATH"].split(os.pathsep) if d and conftest._clean_path(d) == "" and d != shim]
    assert tools == [], "the child's PATH holds a Lean tool outside the guard's shim folder"
    before = _blocked_logs()
    r = subprocess.run([sys.executable, "-m", "pytest", "-q", "-rf", "-p", "no:cacheprovider", path],
                       cwd=ROOT, env=env, capture_output=True, text=True)
    new = sorted(_blocked_logs() - before)
    assert new == [], f"the child left a no-lake log: {new}"
    failed = re.findall(r"^(?:FAILED|ERROR) (\S+)", r.stdout, re.M)
    assert r.returncode == 0, f"{path} alone: exit {r.returncode}; failed: {failed}"
