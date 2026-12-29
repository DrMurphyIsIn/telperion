"""CI lean-checks fix sheet v0.2 F-3: the shape of .github/workflows/lean-checks.yml, checked without Lean.

F-3: five jobs (a matrix), one per test file group, each with its own job limit and its own env built by the same
pinned steps. The probe file alone took 77 minutes in run 46967517648, so it is split across two jobs by a pytest -k
partition; a test here asserts that the two halves cover every probe test exactly once. Every job keeps the "any skip
counts as failure" rule, and tests the partition leaves to the other half are DESELECTED, not skipped (bb t-1).

F-A (CI_FA_SHEET v0.2): tests/test_fingerprint.py did not fit its 60 minutes either (run 47243215210), so it is split
too, inside its closure group by explicit names, balanced by estimated time: six shards. The halves test runs on the
REAL collected ids of every split file (pytest's -k matches by substring, so a name list alone proves nothing), and
every shard prints its progress as it runs (the collection order first, then -v, -rs and --durations=0, unbuffered).

F-B (CI_FB_SHEET v0.1): hosted runners differ by about a factor of two (run 47263644279: the replay shard 2.07 times
slower than the run before), so every shard's limit is 120 minutes: one literal job-level value that every shard
inherits, with no per-shard override. The rebalance rule reads on the median of pytest time over several runs.

G7-path (b089bc49 R2; bb's answer to ASK T1-1, a message): four modules that shape what the Lean tests assert without
matching a pattern (kernel_vacuity, door_b_names, statement_authors, nonvacuity) and K-1's render pins join both path
lists, named by the coverage test; cli.py stays out, its reason said in the workflow; and tests/test_g7_inner_lean.py
runs whole in a seventh shard of its own, the tie shard back to its two files.

fp rebalance (FPREBAL_SHEET v0.1, 2026-12-29): fingerprint-1's median pytest time passed 45 minutes, and no move
between the two fingerprint shards fit, so tests/test_fingerprint.py has a third shard, fingerprint-3: eight shards.
The split test (test_fa) reads the three selections from the real collected ids, as before.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

import yaml
from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "lean-checks.yml"
PROBE = "tests/test_negation_probe.py"
FINGERPRINT = "tests/test_fingerprint.py"
SHARDS = [
    ("probe-1", [PROBE]),
    ("probe-2", [PROBE]),
    ("fingerprint-1", [FINGERPRINT]),
    ("fingerprint-2", [FINGERPRINT]),
    ("fingerprint-3", [FINGERPRINT]),
    ("replay", ["tests/test_lean_replay.py", "tests/test_closure_audit_replay.py"]),
    # test_missions_checks.py was in the path filter but never run by this workflow: a failure there is NEW
    # information for bb, never fixed unread (sheet F-3).
    ("tie", ["tests/test_statement_tie_lean.py", "tests/test_missions_checks.py"]),
    # G7-path (bb's answer to ASK T1-1): the INNER readings' test (G7-8h), in a shard of its own, the whole file
    ("inner", ["tests/test_g7_inner_lean.py"]),
]
ENV_STEPS = [
    "Check free disk space (at least 10 GB)",
    "Place the probe env and its trusted manifest outside the checkout",
    "Write the probe env (the same lakefile as the local pinned env)",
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


def _collect(files: list[str], k: str | None, m: str | None = None) -> list[str]:
    """The test ids pytest selects from `files` with `-k k` (and `-m m`) (collection only: nothing runs)."""
    env = child_env()
    p = subprocess.run([sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider", *files,
                        *(["-k", k] if k else []), *(["-m", m] if m else [])], cwd=ROOT, env=env, capture_output=True,
                       text=True, timeout=300)
    assert p.returncode == 0, p.stdout[-3000:] + p.stderr[-3000:]
    return [ln for ln in p.stdout.splitlines() if "::" in ln]


def test_f3_shards_and_their_limit():
    job = _job()
    # F-B: a literal int 120 at job level (not an expression), and no matrix entry with a timeout of its own
    assert type(job["timeout-minutes"]) is int and job["timeout-minutes"] == 120
    assert all(not any("timeout" in key for key in e) for e in _matrix())
    assert job["runs-on"] == "ubuntu-latest"
    assert job["strategy"]["fail-fast"] is False           # one red shard must not cancel the others
    assert [(e["shard"], e["files"].split()) for e in _matrix()] == SHARDS
    # each shard builds its own env with the same pinned steps, then runs ONE test step
    names = [s.get("name") for s in job["steps"]]
    assert [n for n in names if n in ENV_STEPS] == ENV_STEPS
    assert names.index(ENV_STEPS[-1]) < names.index(_test_step()["name"])
    assert {k: job["env"][k] for k in ("LEAN_TOOLCHAIN", "MATHLIB_TAG", "MATHLIB_REV")} == {
        "LEAN_TOOLCHAIN": "leanprover/lean4:v4.35.0", "MATHLIB_TAG": "v4.35.0",
        "MATHLIB_REV": "56a005855ea17e0b0958f73ec801ae140b0a1679"}


def test_fa_every_split_file_is_covered_exactly_once_by_its_shards():
    """For every file that more than one shard runs: the shards' -k selections, read from the REAL collected ids, cover
    every collected test of the file exactly once (a test in no shard, or in two, fails), and each selection is
    non-empty and holds Lean tests (the `lean` mark is a skipif, so `-m skipif` collects them)."""
    by_files: dict[tuple, list] = {}
    for e in _matrix():
        by_files.setdefault(tuple(e["files"].split()), []).append(e)
    split = {files for files, es in by_files.items() if len(es) > 1}
    assert split == {(PROBE,), (FINGERPRINT,)}
    for files, es in by_files.items():
        if files not in split:
            assert len(es) == 1 and not es[0].get("k"), files
            continue
        ks = [e.get("k", "") for e in es]
        assert all(ks), files
        every = _collect(list(files), None)
        assert every and len(every) == len(set(every))
        sel = [_collect(list(files), k) for k in ks]
        seen: dict[str, int] = {}
        for ids in sel:
            assert ids, (files, ks)
            for t in ids:
                seen[t] = seen.get(t, 0) + 1
        assert sorted(t for t in every if seen.get(t, 0) != 1) == [], files      # in no shard, or in two
        assert sorted(seen) == sorted(every)
        for k in ks:
            assert _collect(list(files), k, "skipif"), (files, k)             # each shard holds Lean tests


def test_fb_the_rebalance_rule_reads_the_median_of_pytest_time():
    # pins the comment's wording only (bb h-2); the limit itself is pinned in test_f3_shards_and_their_limit
    text = WORKFLOW.read_text(encoding="utf-8")
    block = text[text.index("  lean-checks:"):text.index("    strategy:")]
    said = " ".join(ln.strip().lstrip("#").strip() for ln in block.splitlines() if ln.strip().startswith("#"))
    assert "median" in said and "pytest time" in said and "1800 s" in said
    assert "a half above 45 minutes is rebalanced" not in said


def test_fa_every_shard_prints_its_progress():
    step = _test_step()
    assert step["env"].get("PYTHONUNBUFFERED") == "1"
    calls = [ln.strip() for ln in step["run"].splitlines() if "-m pytest" in ln]
    assert len(calls) == 2, calls
    listing, run = calls
    assert "--collect-only -q" in listing                         # the collection order, in the log, first
    for flag in (" -v ", " -rs ", " --durations=0 ", " --lean-block"):
        assert flag in f" {run} ", flag
    assert " -q " not in f" {run} " and "--collect-only" not in run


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
    # F-A: -v's per-test word and -rs's lines are capitals; the summary's count is still read
    for shown in ("tests/test_fingerprint.py::test_parse SKIPPED (TELPERION_LEAN_ENV not set) [ 50%]",
                  "SKIPPED [1] tests/test_fingerprint.py:130: TELPERION_LEAN_ENV not set",
                  "tests/test_fingerprint.py::test_parse PASSED                                     [  1%]"):
        assert not skipped.search(shown), shown
    assert skipped.search("1 passed, 2 skipped, 3 deselected in 4.00s")


# F-4: the triggers. Both path lists (push, pull_request) are the same list; cli.py is no longer in it (CLI edits are
# covered by the Python suite; this REDUCES coverage until the weekly run, said in the push question); and every
# module the sharded test files import from telperion.checks, kernel and trust (followed through the import graph,
# the arch's O10) is covered, as are the shard files themselves and their helpers.
HELPERS = ["tests/lean_env.py", "tests/fake_lean_cli.py", "scripts/guard_anchors.py",
           ".github/workflows/lean-checks.yml"]
PACKAGES = ("telperion.checks", "telperion.kernel", "telperion.trust")
# G7-path (b089bc49 R2): what shapes the Lean tests' assertions but no shard file reaches through checks, kernel or
# trust: named in BOTH lists by the coverage test
SHAPERS = ["src/telperion/kernel_vacuity.py", "src/telperion/door_b_names.py", "src/telperion/statement_authors.py",
           "src/telperion/nonvacuity.py", "tests/fixtures/k1_render/**"]


def _path_lists() -> tuple[list[str], list[str]]:
    wf = _workflow()
    on = wf.get("on", wf.get(True))                 # YAML 1.1 reads the key `on` as True
    return on["push"]["paths"], on["pull_request"]["paths"]


def _glob_re(pattern: str) -> re.Pattern:
    """A GitHub paths filter pattern as a regex: `**` any characters, `*` any but `/`."""
    out, i = "", 0
    while i < len(pattern):
        if pattern.startswith("**", i):
            out, i = out + ".*", i + 2
        elif pattern[i] == "*":
            out, i = out + "[^/]*", i + 1
        else:
            out, i = out + re.escape(pattern[i]), i + 1
    return re.compile(out)


def _covered(path: str, patterns: list[str]) -> bool:
    return any(_glob_re(p).fullmatch(path) for p in patterns)


def _module_file(mod: str) -> Path | None:
    base = ROOT / "src" / Path(*mod.split("."))
    for f in (base.with_suffix(".py"), base / "__init__.py"):
        if f.is_file():
            return f
    return None


def _imports(f: Path, mod: str | None) -> set[str]:
    """The telperion modules (and tests/ helper modules, as `tests:<name>`) that file `f` imports anywhere in it;
    `mod` is its module name (None for a test file)."""
    import ast
    out = set()
    pkg = (mod.split(".") if f.name == "__init__.py" else mod.split(".")[:-1]) if mod else []
    for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Import):
            names = [a.name for a in node.names]
        elif isinstance(node, ast.ImportFrom):
            base = node.module or ""
            if node.level:
                base = ".".join(pkg[:len(pkg) - node.level + 1] + ([base] if base else []))
            names = [base] + [f"{base}.{a.name}" for a in node.names]
        else:
            continue
        for n in names:
            if n.startswith("telperion") and _module_file(n):
                out.add(n)
            elif "." not in n and (ROOT / "tests" / f"{n}.py").is_file():
                out.add(f"tests:{n}")
    return out


def _import_closure(files: list[str]) -> set[str]:
    todo = [(ROOT / f, None) for f in files]
    seen: set[str] = set()
    while todo:
        f, mod = todo.pop()
        for m in _imports(f, mod):
            parts = m.split(".")
            for k in range(1, len(parts) + 1):                 # importing a.b.c runs a/__init__ and a/b/__init__
                sub = ".".join(parts[:k])
                if sub in seen or (k < len(parts) and not _module_file(sub)):
                    continue
                seen.add(sub)
                if sub.startswith("tests:"):
                    todo.append((ROOT / "tests" / f"{sub[6:]}.py", None))
                elif _module_file(sub):
                    todo.append((_module_file(sub), sub))
    return seen


def test_f4_the_two_path_lists_are_one_list():
    push, pr = _path_lists()
    assert push == pr and len(push) == len(set(push))


def test_f4_cli_out_kernel_trust_and_vacuity_in():
    push, _ = _path_lists()
    assert "src/telperion/cli.py" not in push
    # G7-path (b089bc49 R2): the reason it stays out is said in the comment of each list
    assert WORKFLOW.read_text(encoding="utf-8").count("it changes with almost every step") == 2
    for p in ("src/telperion/checks/**", "src/telperion/kernel/**", "src/telperion/trust/**",
              "src/telperion/vacuity_*.py", "src/telperion/missions/**"):
        assert p in push, p
    assert _covered("src/telperion/vacuity_probes.py", push) and _covered("src/telperion/vacuity_battery.py", push)
    assert not _covered("src/telperion/cli.py", push)


def test_f4_the_path_list_covers_the_shards_and_their_imports():
    push, pr = _path_lists()
    files = sorted({f for _, fs in SHARDS for f in fs})
    for f in files + HELPERS:
        assert _covered(f, push), f
    for p in SHAPERS:                                   # G7-path (b089bc49 R2): named, in both lists
        assert p in push and p in pr, p
    for f in [p for p in SHAPERS if "*" not in p] + ["tests/fixtures/k1_render/MANIFEST.json"]:
        assert (ROOT / f).is_file() and _covered(f, push) and _covered(f, pr), f
    closure = _import_closure(files)
    mods = sorted(m for m in closure if any(m == p or m.startswith(p + ".") for p in PACKAGES))
    # the graph reaches checks and trust (through the tests' imports of cli, the checks and lean_env) and, since K-2,
    # kernel: cli._cmd_prove_kernel imports kernel.pipeline and kernel.verdict, and prove.kernel_rungs imports
    # kernel.pipeline (both inside functions, which the helper counts); kernel/** is in the list (K2-11)
    assert {".".join(m.split(".")[:2]) for m in mods} == {"telperion.checks", "telperion.kernel", "telperion.trust"}
    assert "telperion.checks.negation_probe" in mods and "telperion.trust.policy" in mods
    missing = [m for m in mods if not _covered(_module_file(m).relative_to(ROOT).as_posix(), push)]
    assert missing == []


# G7-8h (G7_CLOSE_NOTE v0.1 section 2.9; bb 6b259c94 Q-1 and Q-4): a change to the INNER readings' test, to the two
# files that shape Lean results without matching a pattern of the list (H-2's F-3: door_b_vacuity, check-built's
# injected vacuity; islands), or to the rendered TELE text's byte pin triggers the job. G7-path (bb's answer to ASK
# T1-1): the test runs in a shard of its own.
G7_INNER = "tests/test_g7_inner_lean.py"
G7_INNER_PATHS = ["src/telperion/door_b_vacuity.py", "src/telperion/islands.py", "tests/fixtures/k3_render/**",
                  G7_INNER]


def test_g78h_the_inner_test_and_what_shapes_its_readings_are_in_both_path_lists():
    push, pr = _path_lists()
    for p in G7_INNER_PATHS:
        assert p in push and p in pr, p
    for f in ("src/telperion/door_b_vacuity.py", "src/telperion/islands.py",
              "tests/fixtures/k3_render/MANIFEST.json", "tests/fixtures/k3_render/tele_t_partial.lean", G7_INNER):
        assert _covered(f, push) and _covered(f, pr), f


def test_g7path_the_inner_test_runs_whole_in_a_shard_of_its_own():
    """bb's answer to ASK T1-1 (a message, no file): the INNER readings' test is the one file of one shard, with no
    -k, and in no other shard; the tie shard is back to its two files."""
    with_it = [e for e in _matrix() if G7_INNER in e["files"].split()]
    assert len(with_it) == 1 and with_it[0]["files"].split() == [G7_INNER] and not with_it[0].get("k"), with_it
    tie = [e for e in _matrix() if e["shard"] == "tie"]
    assert len(tie) == 1 and tie[0]["files"].split() == ["tests/test_statement_tie_lean.py",
                                                         "tests/test_missions_checks.py"], tie


def test_g78h_the_inner_test_is_collected_here_and_each_lean_test_is_marked():
    """On a machine without Lean: the file collects (a broken file fails here, before any Lean run), its 28 Lean tests
    carry the `lean` marker (the guard skips them without --lean-block), and its one other test is the texts' md5s."""
    every = _collect([G7_INNER], None)
    lean = _collect([G7_INNER], None, "lean")
    other = sorted(set(every) - set(lean))
    assert len(every) == 29 and len(lean) == 28, (len(every), len(lean))
    assert other == [f"{G7_INNER}::test_the_fixture_texts_are_the_g7_7_runs_byte_for_byte"], other


# F-5: the weekly controls. The Monday cron stays and runs every shard (the matrix has no event condition), and the
# K-1/K-2 lean-marked controls that cannot run in CI yet are listed in the workflow as "not in CI", with the reason.
def test_f5_the_weekly_run_runs_every_shard():
    wf = _workflow()
    on = wf.get("on", wf.get(True))
    assert on["schedule"] == [{"cron": "23 6 * * 1"}] and "workflow_dispatch" in on
    job = _job()
    assert "if" not in job and len(_matrix()) == len(SHARDS)
    assert all("github.event" not in str(s.get("if", "")) for s in job["steps"])


def test_f5_the_controls_not_in_ci_are_listed_with_the_reason():
    text = WORKFLOW.read_text(encoding="utf-8")
    block = text[text.index("# NOT IN CI"):]
    block = " ".join(ln.strip().lstrip("#").strip() for ln in block.splitlines()
                     if ln.strip().startswith("#")).split("END NOT IN CI")[0]
    for said in ("tests/test_vacuity_probes.py", "test_zoo_v2", "test_zoo_v2_t_def", "TELPERION_S3_ZOO_LIB",
                 "built in CI from the pinned env", "K-2", "tests/test_negation_probe_memory.py",
                 "exhaust a hosted runner"):
        assert said in block, said
    # and none of them is in a shard
    shard_files = {f for _, fs in SHARDS for f in fs}
    assert not shard_files & {"tests/test_vacuity_probes.py", "tests/test_negation_probe_memory.py"}
