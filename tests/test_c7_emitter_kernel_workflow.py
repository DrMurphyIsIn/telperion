"""Round One C-7: the shape of .github/workflows/emitter-kernel.yml and of its Lean test file, checked without Lean.

bb's review of the C-7 note: a SEPARATE workflow with its own path filter and weekly cron (Q-1), whose env steps equal
lean-checks.yml's line for line so the two recipes cannot drift; `permissions: contents: read`; a job timeout; the
sdp extra and `scs<3.3` in its install line (Q-4); a path filter that covers the judge as well as the emitters
(c7-1); the 17 corpus goals with the expected route per goal (Q-2); the README's words entering through the docs-claim
allowlists (c7-3); and the route table read from routing.ROUTES (c7-4: C-2 landed first; W-3 and W-4 now read it).

C-7 v3 (amendment A-2; bb R-301, R-307): the job's first CI run stands for its local block, so the job also:
- prints the pinned env's path-free content digest and fails unless it equals the local pinned env's (c-1, k-1:
  tests/c7_env_digest.py, W-10);
- builds the census's 58 true and forged twins and the 11 frozen example files, each text's md5 beside its outcome
  (c-2: tests/test_c7_census_twins_lean.py, run in the same step, W-12);
- uploads the TSV and every raw Lean output as an artifact, whatever the outcome (c-3, W-11).
The path filter becomes src/telperion/** with the tests and examples the job reads (W-5). W1's one named exception
went: the public-text train gave lean-checks.yml's step the same name (meeting (b)).
"""
from __future__ import annotations

import difflib
import re
import subprocess
import sys
from pathlib import Path

import yaml

from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "emitter-kernel.yml"
LEAN_CHECKS = ROOT / ".github" / "workflows" / "lean-checks.yml"
LEAN_TEST = "tests/test_c7_emitter_kernel_lean.py"
CENSUS_TEST = "tests/test_c7_census_twins_lean.py"
C10_TEST = "tests/test_r1c_c10_verify_lean.py"
CORPUS = "tests/fixtures/k0b_c9_ma_corpus.json"
#: k-1: the local pinned env's content digest by tests/c7_env_digest.py's rule
#: (arch/r2/r1c/c7v3/C7_ENV_DIGEST_local.txt)
ENV_DIGEST = "8da859f4c664e45eccf5b386e375a315"
#: R-312 (2): the local toolchain's commit, read from its files without running Lean
#: (arch/r2/r1c/c7v3/C7V3_LOCAL_LEAN_COMMIT_v2.txt)
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"

#: c7-1 (W-5), widened by C-7 v3: the census reaches every emitter module, so the filter is the whole package, the
#: frozen example files, the C-7 test files and helpers, their corpus, the Lean env helper, the suite's conftest and
#: the workflow file.
PATHS = sorted([
    ".github/workflows/emitter-kernel.yml",
    "examples/*/frozen/**",
    "src/telperion/**",
    "tests/c7_census.py",
    "tests/c7_env_digest.py",
    "tests/conftest.py",
    CORPUS,
    "tests/lean_env.py",
    CENSUS_TEST,
    LEAN_TEST,
    C10_TEST,
])

#: c7-3: the README's paragraph (section 6 of the note, with the Mathlib revision). Its one claim line enters through
#: both allowlists (test_k0a_honesty.ALLOWED and test_r1c_o11_trust_doc.ALLOWED_DOCS).
README_LINES = [
    '### CI: the `emitter-kernel` workflow',
    '',
    'The `emitter-kernel` workflow checks, on every change to the files it depends on and once a week, that the',
    'three routes of `telperion prove --kernel` (DirectPolya, SOS, rational SOS) produce certificates that the',
    'Lean kernel accepts and ties to the asked statement. It runs 17 fixed goals',
    '(`tests/fixtures/k0b_c9_ma_corpus.json`), and one constant goal, `0 ≤ 1/2`, for which it also asserts the',
    'route (the first, DirectPolya): that is said of that goal only, and of no other output of the route. It runs',
    'them in one pinned environment: Lean v4.35.0 and Mathlib v4.35.0 at',
    'revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Each run also plants two wrong certificates and expects',
    'both refused: a wrong numerator does not build, and a weakened certificate builds and is refused as not',
    'tied.',
    '',
    'In the same environment the job also builds, as single texts, the true and the forged twin of each of the 58',
    "negative-control adapters, and the 11 committed frozen example files (not the examples' own projects, which",
    "pin Lean v4.32.0). It records each text's md5 beside its outcome. In its first run (51483672985, at commit",
    '5d9c9767): 57 true twins built and one did not (census row 02); all 58 forged twins failed to build, 56 of',
    'them at their own claim and 2 elsewhere (rows 01 and 02), which are not counted as controls; all 11 frozen',
    'files built. One of the 56 (row 17) first stops on a tactic left with no goal; its second error, in the same',
    'theorem, refuses the forged bound. These builds tie no text to a statement: a forged twin that fails shows',
    'that the build refused it, nothing more. A goal outside the 17 and the constant goal is checked only when you',
    'run `telperion prove --kernel` on it.',
    "For the true twins of 11 of those adapters it also records check-built's vacuity reading in a separate table",
    '(`l2_readings.tsv`); it records only, and no rung reads it yet.',
    ('A green run means these 17 goals and the constant goal `0 ≤ 1/2` were kernel-checked at that commit in that '
     'environment and tied to their asked statements, and that the constant goal took the first route, '
     "DirectPolya: for that goal only, saying nothing of the route's other outputs; of the other texts it builds, it "
     'means only what the paragraph above says.'),
]
README_CLAIM = "A green run means these 17 goals and the constant goal `0 ≤ 1/2` were kernel-checked at that commit"


def _wf() -> dict:
    return yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))


def _on(wf: dict) -> dict:
    return wf.get("on", wf.get(True))                   # YAML 1.1 reads the key `on` as True


def _job(wf: dict) -> dict:
    jobs = wf["jobs"]
    assert len(jobs) == 1, list(jobs)
    return next(iter(jobs.values()))


def _env_steps(job: dict) -> list[dict]:
    """The env recipe: from the disk-space check through the trusted-manifest build, both ends included."""
    steps = job["steps"]
    names = [s.get("name", "") for s in steps]
    a = next(i for i, n in enumerate(names) if n.startswith("Check free disk space"))
    b = next(i for i, n in enumerate(names) if n.startswith("Build the trusted manifest"))
    return steps[a:b + 1]


def test_W0_the_workflow_file_exists():
    assert WORKFLOW.is_file()


def test_W1_the_env_steps_equal_lean_checks_line_for_line():
    """Q-1: the same recipe, so the two cannot drift: the runner, the pins (LEAN_TOOLCHAIN, MATHLIB_TAG, MATHLIB_REV),
    the checkout and Python steps, and every step from the disk check to the manifest build, byte for byte. No
    exception: p-1's one (the env step's name) went when lean-checks.yml's step got the same name (meeting (b))."""
    ours, theirs = _job(_wf()), _job(yaml.safe_load(LEAN_CHECKS.read_text(encoding="utf-8")))
    assert ours["runs-on"] == theirs["runs-on"]
    assert {k: v for k, v in ours["env"].items() if k not in ("ENV_DIGEST", "LEAN_COMMIT")} == theirs["env"]
    assert ours["steps"][:2] == theirs["steps"][:2]
    a, b = _env_steps(ours), _env_steps(theirs)
    assert len(a) == len(b) == 8
    for x, y in zip(a, b):
        assert x == y, x.get("name")


def test_W1b_contents_read_and_a_job_timeout():
    wf = _wf()
    assert wf["permissions"] == {"contents": "read"}
    t = _job(wf)["timeout-minutes"]
    assert isinstance(t, int) and 0 < t <= 120, t


def test_W5_the_path_filter_covers_the_judge_and_the_routes():
    """c7-1: push and pull_request carry the same list, equal to PATHS; and a weekly cron and workflow_dispatch."""
    on = _on(_wf())
    assert sorted(on["push"]["paths"]) == sorted(on["pull_request"]["paths"]) == PATHS
    assert len(on["push"]["paths"]) == len(set(on["push"]["paths"]))
    assert "workflow_dispatch" in on
    crons = [c["cron"] for c in on["schedule"]]
    assert len(crons) == 1 and crons[0].split()[4] != "*", crons


def test_W5b_every_named_path_exists():
    """Every PATHS entry that is a file exists; every pattern matches at least one tracked file."""
    tracked = subprocess.run(["git", "-C", str(ROOT), "ls-files"], capture_output=True, text=True,
                             check=True).stdout.split()
    missing = []
    for p in PATHS:
        if "*" in p:
            rx = re.compile(re.escape(p).replace(r"\*\*", ".*").replace(r"\*", "[^/]*"))
            if not any(rx.fullmatch(t) for t in tracked):
                missing.append(p)
        elif not (ROOT / p).is_file():
            missing.append(p)
    assert missing == []


def test_W6_the_install_line_has_the_sdp_extra_and_scs_below_3_3():
    """Q-4: the SOS and rational-SOS routes need cvxpy (sos_sdp); scs 3.3.0's Linux wheel aborts the interpreter."""
    runs = [s["run"] for s in _job(_wf())["steps"] if "pip install" in s.get("run", "")]
    assert len(runs) == 1, runs
    assert '-e ".[sdp]"' in runs[0] and '"scs<3.3"' in runs[0] and "pytest" in runs[0], runs[0]


def _test_step(job: dict) -> dict:
    steps = [st for st in job["steps"] if "-m pytest" in st.get("run", "") and "--collect-only" not in st["run"]]
    assert len(steps) == 1, [st.get("name") for st in steps]
    return steps[0]


def test_W12_the_test_step_runs_the_three_lean_files_last_c10_with_the_skip_check():
    """The three files run in ONE pytest with --lean-block, C-10's last (bb R-708 Q-A), their outputs under C7_OUT,
    and any skip fails the job (a skipped must-fail control did not run), as in lean-checks.yml."""
    st = _test_step(_job(_wf()))
    r = st["run"]
    assert LEAN_TEST in r and CENSUS_TEST in r and C10_TEST in r and "--lean-block" in r, r
    assert r.index(CENSUS_TEST) < r.index(C10_TEST) and r.index(LEAN_TEST) < r.index(C10_TEST), r
    assert "if grep -Eq '[0-9]+ skipped' \"$out\"; then" in r, r
    assert st.get("env", {}).get("C7_OUT") == "${{ runner.temp }}/c7-out", st.get("env")


def test_W10_the_env_digest_is_printed_and_must_equal_the_pin():
    """c-1, k-1: after the manifest is built and before any test, tests/c7_env_digest.py prints the toolchain, the
    Mathlib rev, the lake-manifest md5 and the content digest, and fails unless the digest is the pinned env's; R-312
    (2): it also prints the toolchain's own `lean --version` line and fails unless its commit is the local one's."""
    job = _job(_wf())
    names = [st.get("name", "") for st in job["steps"]]
    i = next(k for k, st in enumerate(job["steps"]) if "tests/c7_env_digest.py" in st.get("run", ""))
    assert job["steps"][i]["run"].strip() == \
        'python tests/c7_env_digest.py "$TELPERION_LEAN_ENV" "$PROBE_MANIFEST" "$ENV_DIGEST" "$LEAN_COMMIT"'
    assert job["env"]["ENV_DIGEST"] == ENV_DIGEST and job["env"]["LEAN_COMMIT"] == LEAN_COMMIT
    from telperion.trust import coverage                    # L1 (A-2 item 3): one pair of pins, in two places, equal
    assert (coverage.PINNED_ENV_DIGEST, coverage.PINNED_LEAN_COMMIT) == (ENV_DIGEST, LEAN_COMMIT)
    assert names.index(next(n for n in names if n.startswith("Build the trusted manifest"))) < i
    assert i < job["steps"].index(_test_step(job))


def test_W11_the_artifact_is_uploaded_whatever_the_outcome():
    """c-3: the TSV and every raw Lean output reach bb, also when a row failed."""
    job = _job(_wf())
    ups = [st for st in job["steps"] if str(st.get("uses", "")).startswith("actions/upload-artifact@")]
    assert len(ups) == 1, ups
    up = ups[0]
    assert up.get("if") == "always()" and up["with"]["path"] == "${{ runner.temp }}/c7-out", up
    assert job["steps"].index(up) > job["steps"].index(_test_step(job))


def test_W2_the_lean_files_are_marked_and_collect_without_lean():
    """On a machine without Lean the files collect, and every test in them carries the `lean` marker but the no-Lean
    rows: the 17-goal file 17 E-1 goals, E-2, E-3, E-4 (+1 corpus row); the census file 58 pairs and 11 frozen files
    (+7 N rows), and L2 staging 1's 12 lean L2 rows (test_L2_plant and 11 test_L2_reading) (+8 N rows, N8-N11;
    bb R-681); and C-10's file, V-1 to V-4 (+1 no-Lean control, V-0)."""
    def collect(f, m=None):
        p = subprocess.run([sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider",
                            f, *(["-m", m] if m else [])], cwd=ROOT, capture_output=True, text=True,
                           timeout=300, env=child_env())                    # C-5b: PYTHONPATH from child_pythonpath()
        assert p.returncode == 0, p.stdout[-3000:] + p.stderr[-3000:]
        return [ln for ln in p.stdout.splitlines() if "::" in ln]
    every, lean = collect(LEAN_TEST), collect(LEAN_TEST, "lean")
    assert len(every) == 21 and len(lean) == 20, (len(every), len(lean))
    assert sorted(set(every) - set(lean)) == [f"{LEAN_TEST}::test_the_corpus_fixture_is_the_k2_corpus"]
    every, lean = collect(CENSUS_TEST), collect(CENSUS_TEST, "lean")
    assert len(every) == 96 and len(lean) == 81, (len(every), len(lean))
    assert all(x.split("::")[1].startswith("test_N") for x in set(every) - set(lean))
    every, lean = collect(C10_TEST), collect(C10_TEST, "lean")
    assert len(every) == 5 and len(lean) == 4, (len(every), len(lean))
    assert sorted(set(every) - set(lean)) == [
        f"{C10_TEST}::test_V0_control_the_spy_and_the_walk_see_a_planted_root_file"]


def test_W3_every_route_has_a_sample_goal():
    """c7-4: every route of routing.ROUTES (by its emitter class) is the expected route of at least one sample goal,
    and no sample names any other emitter; every route has a tie tactic, and the keys with no route are exactly
    tie_tactics.TIE_PATH_ONLY: the EK2 L3 rows' classes, reached by no prove route (L3 batch 2, bb f-2)."""
    from telperion.kernel.tie_tactics import TIE_PATH_ONLY, TIE_TACTICS
    from telperion.routing import ROUTES
    from test_c7_emitter_kernel_lean import EXPECTED
    routes = [r.emitter_cls[1] for r in ROUTES]
    assert set(routes) == set(EXPECTED), (routes, sorted(set(EXPECTED)))
    assert set(routes) <= set(TIE_TACTICS), (routes, sorted(TIE_TACTICS))
    assert set(TIE_TACTICS) - set(routes) == set(TIE_PATH_ONLY), (sorted(TIE_TACTICS), routes, TIE_PATH_ONLY)


def test_W4_the_sample_is_the_corpus_proved_goals_with_their_routes():
    """Q-2: EXPECTED equals what the corpus's own refusals give, read in prove's rung order (the first rung that did
    not refuse wins); 17 goals: DirectPolya 12, SOS 4, rational SOS 1. The order is routing.ROUTES' (c7-4)."""
    from telperion.routing import ROUTES
    from test_c7_emitter_kernel_lean import EXPECTED, proved_rows
    order = [r.emitter_cls[1] for r in ROUTES]
    derived = tuple(next(e for e in order if e not in {x[0] for x in r["refusals"]}) for r in proved_rows())
    assert derived == EXPECTED
    assert [EXPECTED.count(e) for e in order] == [12, 4, 1]


def _first_direct_polya_text() -> str:
    from telperion.prove import kernel_rungs
    from test_c7_emitter_kernel_lean import first_direct_polya, goal
    expr, syms = goal(first_direct_polya())
    for e in kernel_rungs(expr, syms, name="Goal")(("TelperionK.Goal",)):
        if e.lean is not None:
            assert e.emitter == "DirectPolyaEmitter"
            return e.lean
    raise AssertionError("no rung emitted")


def _changed_lines(a: str, b: str) -> list[tuple[str, str]]:
    sm = difflib.SequenceMatcher(None, a.splitlines(), b.splitlines())
    out = []
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag != "equal":
            out.append(("\n".join(a.splitlines()[i1:i2]), "\n".join(b.splitlines()[j1:j2])))
    return out


def test_W7a_plant_a_changes_one_numerator_and_nothing_else():
    from test_c7_emitter_kernel_lean import plant_wrong_numerator
    text = _first_direct_polya_text()
    ch = _changed_lines(text, plant_wrong_numerator(text))
    assert len(ch) == 1, ch
    old, new = ch[0]
    na, nb = re.findall(r"\d+", old), re.findall(r"\d+", new)
    diffs = [(x, y) for x, y in zip(na, nb) if x != y]
    assert len(na) == len(nb) and len(diffs) == 1 and int(diffs[0][1]) == int(diffs[0][0]) + 1, ch
    assert re.sub(r"\d+", "N", old) == re.sub(r"\d+", "N", new)


def test_W7b_plant_b_adds_one_hypothesis_to_the_certificate_theorem():
    from test_c7_emitter_kernel_lean import plant_weakened
    text = _first_direct_polya_text()
    ch = _changed_lines(text, plant_weakened(text))
    assert len(ch) == 1, ch
    old, new = ch[0]
    want = re.sub(r"(\(h(\w+) : 0 ≤ \2\))", r"\1 (hextra : \2 ≤ 0)", old, count=1)
    assert old.startswith("theorem ") and new == want


def test_W8_lean_checks_not_in_ci_block_is_corrected():
    """Q-6: the NOT IN CI block no longer says K-2's lean-marked controls are not on main; it says where the K-2
    pipeline's real-Lean rows run now (emitter-kernel.yml)."""
    text = LEAN_CHECKS.read_text(encoding="utf-8")
    block = text[text.index("# NOT IN CI"):text.index("# END NOT IN CI")]
    assert "not on main yet (6d749d9)" not in block
    assert "emitter-kernel.yml" in block


def test_W9_the_readme_paragraph_enters_through_both_allowlists():
    """c7-3: README.md holds the paragraph, with the Mathlib revision; its one claim line is in test_k0a_honesty's
    ALLOWED and in test_r1c_o11_trust_doc's ALLOWED_DOCS, each entry with a reason."""
    lines = (ROOT / "README.md").read_text(encoding="utf-8").splitlines()
    i = lines.index(README_LINES[0])
    assert lines[i:i + len(README_LINES)] == README_LINES
    from test_k0a_honesty import ALLOWED, CLAIM
    from test_r1c_o11_trust_doc import ALLOWED_DOCS
    claims = [ln for ln in README_LINES if CLAIM.search(ln)]
    assert claims == [README_LINES[-1]] and README_CLAIM in claims[0]
    for table in (ALLOWED, ALLOWED_DOCS):
        assert [r for f, s, r in table if f == "README.md" and s == README_CLAIM and r], table
