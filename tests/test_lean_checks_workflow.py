"""CI lean-checks fix sheet v0.2 F-3: the shape of .github/workflows/lean-checks.yml, checked without Lean.

F-3: five jobs (a matrix), one per test file group, each with `timeout-minutes: 60` and its own env built by the same
pinned steps. The probe file alone took 77 minutes in run 46967517648, so it is split across two jobs by a pytest -k
partition; a test here asserts that the two halves cover every probe test exactly once. Every job keeps the "any skip
counts as failure" rule, and tests the partition leaves to the other half are DESELECTED, not skipped (bb t-1).
"""
import os
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "lean-checks.yml"
PROBE = "tests/test_negation_probe.py"
SHARDS = [
    ("probe-1", [PROBE]),
    ("probe-2", [PROBE]),
    ("fingerprint", ["tests/test_fingerprint.py"]),
    ("replay", ["tests/test_lean_replay.py", "tests/test_closure_audit_replay.py"]),
    # test_missions_checks.py was in the path filter but never run by this workflow: a failure there is NEW
    # information for bb, never fixed unread (sheet F-3)
    ("tie", ["tests/test_statement_tie_lean.py", "tests/test_missions_checks.py"]),
]
ENV_STEPS = [
    "Check free disk space (at least 10 GB)",
    "Place the probe env and its trusted manifest outside the checkout",
    "Write the probe env (the same lakefile as ~/telperion-tools/lean-env)",
    "Cache elan toolchain",
    "Install elan",
    "Fetch Mathlib olean cache",
    "Check the env is the pinned one, and built",
    "Build the trusted manifest (and check that it verifies and is not overwritten without --force)",
]


def _workflow() -> dict:
    return yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))


def _job() -> dict:
    jobs = _workflow()["jobs"]
    assert list(jobs) == ["lean-checks"]
    return jobs["lean-checks"]


def _matrix() -> list[dict]:
    return _job()["strategy"]["matrix"]["include"]


def _test_step() -> dict:
    steps = [s for s in _job()["steps"] if "-m pytest" in s.get("run", "")]
    assert len(steps) == 1
    return steps[0]


def _collect(files: list[str], k: str | None) -> list[str]:
    """The test ids pytest selects from `files` with `-k k` (collection only: nothing runs)."""
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
    p = subprocess.run([sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider", *files,
                        *(["-k", k] if k else [])], cwd=ROOT, env=env, capture_output=True, text=True, timeout=300)
    assert p.returncode == 0, p.stdout[-3000:] + p.stderr[-3000:]
    return [ln for ln in p.stdout.splitlines() if "::" in ln]


def test_f3_five_shards_of_sixty_minutes():
    job = _job()
    assert job["timeout-minutes"] == 60 and job["runs-on"] == "ubuntu-latest"
    assert job["strategy"]["fail-fast"] is False           # one red shard must not cancel the others
    assert [(e["shard"], e["files"].split()) for e in _matrix()] == SHARDS
    # each shard builds its own env with the same pinned steps, then runs ONE test step
    names = [s.get("name") for s in job["steps"]]
    assert [n for n in names if n in ENV_STEPS] == ENV_STEPS
    assert names.index(ENV_STEPS[-1]) < names.index(_test_step()["name"])
    assert {k: job["env"][k] for k in ("LEAN_TOOLCHAIN", "MATHLIB_TAG", "MATHLIB_REV")} == {
        "LEAN_TOOLCHAIN": "leanprover/lean4:v4.35.0", "MATHLIB_TAG": "v4.35.0",
        "MATHLIB_REV": "56a005855ea17e0b0958f73ec801ae140b0a1679"}


def test_f3_probe_halves_cover_every_probe_test_exactly_once():
    halves = [e.get("k", "") for e in _matrix() if e["files"].split() == [PROBE]]
    assert len(halves) == 2 and all(halves)
    every = _collect([PROBE], None)
    a, b = (_collect([PROBE], k) for k in halves)
    assert every and len(every) == len(set(every))
    assert a and b and not set(a) & set(b)
    assert sorted(a + b) == sorted(every)
    assert any("::test_lean_" in t for t in a) and any("::test_lean_" in t for t in b)
    # only the probe file is split
    assert all(not e.get("k") for e in _matrix() if e["files"].split() != [PROBE])


def test_f3_any_skip_fails_a_shard_but_deselected_tests_are_not_skips():
    run = _test_step()["run"]
    assert "--lean-block" in run and "-rs" in run and '"$SHARD_FILES"' not in run   # the files are word-split
    pat = re.findall(r"grep -Eq '([^']+)'", run)
    assert pat == ["[0-9]+ skipped"]
    skipped = re.compile(pat[0])
    for summary in ("1 failed, 40 passed, 2 skipped, 46 deselected in 9.10s", "3 skipped in 1.00s",
                    "44 passed, 1 skipped in 2.00s"):
        assert skipped.search(summary), summary
    for summary in ("45 passed, 46 deselected in 3000.12s", "91 passed in 4630.39s", "1 failed, 124 passed in 1.0s"):
        assert not skipped.search(summary), summary
