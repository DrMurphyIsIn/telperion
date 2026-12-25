"""The shape of .github/workflows/emitter-kernel-2.yml and of its Lean file, checked without Lean (EK2 item; bb's FIT of
the EK2 note, riders e-1 to e-4, and of its RED expectation, h-1).

The second Lean job runs the rows that do not fit in emitter-kernel's 87 minutes (bb's ledger ruling, k-3 and k-4). Its
recipe is ONE recipe with the other two Lean workflows: the runner, the pins, the checkout and Python steps, the install
line, the eight env steps and the digest step equal lean-checks.yml's and emitter-kernel.yml's line for line (X1, X1c,
X6, X10). Its own path filter, weekly cron and dispatch (X5, X5b); one test step running its Lean file with
--lean-block and the skip check, its outputs under EK2_OUT (X12); the upload whatever the outcome (X11); its Lean file
marked and counted (X2); no test file run by both Lean jobs (X13, read from the two test steps' run lines only, e-1);
and its name (X14), which the L3 sentence's test reads with the "telperion-" prefix removed (e-2).
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

import yaml

from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)
from test_c7_emitter_kernel_workflow import _env_steps, _job, _on

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "emitter-kernel-2.yml"
EK1 = ROOT / ".github" / "workflows" / "emitter-kernel.yml"
LEAN_CHECKS = ROOT / ".github" / "workflows" / "lean-checks.yml"
NAME = "telperion-emitter-kernel-2"
EK2_TEST = "tests/test_ek2_rows_lean.py"
EK2_PATHS = sorted([
    ".github/workflows/emitter-kernel-2.yml",
    "src/telperion/**",
    "tests/c7_census.py",
    "tests/c7_env_digest.py",
    "tests/conftest.py",
    "tests/ek2_helpers.py",
    "tests/lean_env.py",
    EK2_TEST,
])
#: X2: the Lean file's collected tests, every and lean-marked (each later item's RED names the new counts, R-681).
X2_EVERY, X2_LEAN = 33, 10
_TEST_PATH = re.compile(r"tests/[\w/.-]*?test_\w+\.py")        # tests/test_r1c_o9_lean_gate.py's form


def _load(p: Path) -> dict:
    return yaml.safe_load(p.read_text(encoding="utf-8"))


def _wf() -> dict:
    return _load(WORKFLOW)


def _test_step(job: dict) -> dict:
    steps = [st for st in job["steps"] if "-m pytest" in st.get("run", "") and "--collect-only" not in st["run"]]
    assert len(steps) == 1, [st.get("name") for st in steps]
    return steps[0]


def test_X0_the_workflow_file_exists():
    assert WORKFLOW.is_file()


def test_X1_the_recipe_equals_lean_checks_line_for_line():
    ours, theirs = _job(_wf()), _job(_load(LEAN_CHECKS))
    assert ours["runs-on"] == theirs["runs-on"]
    assert {k: v for k, v in ours["env"].items() if k not in ("ENV_DIGEST", "LEAN_COMMIT")} == theirs["env"]
    assert ours["steps"][:2] == theirs["steps"][:2]
    a, b = _env_steps(ours), _env_steps(theirs)
    assert len(a) == len(b) == 8
    for x, y in zip(a, b):
        assert x == y, x.get("name")


def test_X1b_contents_read_and_a_job_timeout():
    wf = _wf()
    assert wf["permissions"] == {"contents": "read"}
    t = _job(wf)["timeout-minutes"]
    assert isinstance(t, int) and 0 < t <= 120, t


def test_X1c_the_recipe_equals_emitter_kernels_too():
    ours, theirs = _job(_wf()), _job(_load(EK1))
    assert ours["runs-on"] == theirs["runs-on"] and ours["env"] == theirs["env"]
    assert ours["steps"][:3] == theirs["steps"][:3]                     # checkout, Python, the install line
    a, b = _env_steps(ours), _env_steps(theirs)
    assert len(a) == len(b) == 8
    for x, y in zip(a, b):
        assert x == y, x.get("name")


def test_X2_the_lean_file_is_marked_and_collects_without_lean():
    def collect(m=None):
        p = subprocess.run([sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider",
                            EK2_TEST, *(["-m", m] if m else [])], cwd=ROOT, capture_output=True, text=True,
                           timeout=300, env=child_env())
        assert p.returncode == 0, p.stdout[-3000:] + p.stderr[-3000:]
        return [ln for ln in p.stdout.splitlines() if "::" in ln]
    every, lean = collect(), collect("lean")
    assert (len(every), len(lean)) == (X2_EVERY, X2_LEAN), (len(every), len(lean))
    assert all(x.split("::")[1].startswith("test_N") for x in set(every) - set(lean))


def test_X5_the_path_filter_the_cron_and_dispatch():
    on = _on(_wf())
    assert sorted(on["push"]["paths"]) == sorted(on["pull_request"]["paths"]) == EK2_PATHS
    assert len(on["push"]["paths"]) == len(set(on["push"]["paths"]))
    assert "workflow_dispatch" in on
    assert [c["cron"] for c in on["schedule"]] == ["41 8 * * 1"]


def test_X5b_every_named_path_exists():
    tracked = subprocess.run(["git", "-C", str(ROOT), "ls-files"], capture_output=True, text=True,
                             check=True).stdout.split()
    missing = []
    for p in EK2_PATHS:
        if "*" in p:
            rx = re.compile(re.escape(p).replace(r"\*\*", ".*").replace(r"\*", "[^/]*"))
            if not any(rx.fullmatch(t) for t in tracked):
                missing.append(p)
        elif not (ROOT / p).is_file():
            missing.append(p)
    assert missing == []


def test_X6_the_install_line():
    runs = [s["run"] for s in _job(_wf())["steps"] if "pip install" in s.get("run", "")]
    assert len(runs) == 1, runs
    assert '-e ".[sdp]"' in runs[0] and '"scs<3.3"' in runs[0] and "pytest" in runs[0], runs[0]


def test_X10_the_env_digest_is_printed_and_must_equal_the_pin():
    job = _job(_wf())
    names = [st.get("name", "") for st in job["steps"]]
    i = next(k for k, st in enumerate(job["steps"]) if "tests/c7_env_digest.py" in st.get("run", ""))
    assert job["steps"][i]["run"].strip() == \
        'python tests/c7_env_digest.py "$TELPERION_LEAN_ENV" "$PROBE_MANIFEST" "$ENV_DIGEST" "$LEAN_COMMIT"'
    from telperion.trust import coverage
    assert (job["env"]["ENV_DIGEST"], job["env"]["LEAN_COMMIT"]) == (coverage.PINNED_ENV_DIGEST,
                                                                     coverage.PINNED_LEAN_COMMIT)
    assert names.index(next(n for n in names if n.startswith("Build the trusted manifest"))) < i
    assert i < job["steps"].index(_test_step(job))


def test_X11_the_artifact_is_uploaded_whatever_the_outcome():
    job = _job(_wf())
    ups = [st for st in job["steps"] if str(st.get("uses", "")).startswith("actions/upload-artifact@")]
    assert len(ups) == 1, ups
    up = ups[0]
    assert up.get("if") == "always()" and up["with"]["path"] == "${{ runner.temp }}/ek2-out", up
    assert up["with"]["name"] == "ek2-${{ github.run_id }}", up
    assert job["steps"].index(up) > job["steps"].index(_test_step(job))


def test_X12_the_test_step_runs_the_lean_file_with_the_skip_check():
    st = _test_step(_job(_wf()))
    r = st["run"]
    assert EK2_TEST in r and "--lean-block" in r, r
    assert "if grep -Eq '[0-9]+ skipped' \"$out\"; then" in r, r
    assert st.get("env", {}).get("EK2_OUT") == "${{ runner.temp }}/ek2-out", st.get("env")


def test_X13_no_test_file_is_run_by_both_lean_jobs():
    """e-1: the test files on the two test steps' run lines only (a paths: list naming another job's file is fine)."""
    ours = set(_TEST_PATH.findall(_test_step(_job(_wf()))["run"]))
    theirs = set(_TEST_PATH.findall(_test_step(_job(_load(EK1)))["run"]))
    assert ours and theirs and ours & theirs == set(), (ours, theirs)


def test_X14_the_workflow_name():
    assert _wf()["name"] == NAME
