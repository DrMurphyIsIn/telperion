"""Round One C-5 (O9): one Lean-test gating scheme, `@pytest.mark.lean` (C5_O9_NOTE v0.1 846d2d83; bb's FIT
REVIEW_R1C_C5_NOTE_v0.1_bb d5bb7330, c5-1 to c5-7). No Lean: every row reads source, or runs a pytester child with
the no-lake guard on and only fake tools.

- R-1 (static): every test the walk sees under a Lean gate carries `@pytest.mark.lean`. A Lean gate is
  `lean_env_ready(...)`, a skip on an environment variable whose name holds LEAN, ZOO or ELAN, or
  `shutil.which(<a Lean tool>)`, in the test, its decorators, its class's decorators, the module's `pytestmark`, a
  fixture it requests (one hop), or a module-level name it uses (resolved inside its own module). Those are the walk's
  limits (c5-3). R-1 does NOT show that every test that can reach Lean is marked; R-2 (the Lead's full default run
  under the guard: no shim line) and the recording mode (c5-4, measured in a Lean block) are the other two halves.
- c5-2: the guard clears every gate variable from ONE named tuple (conftest.GATE_VARS); ELAN_HOME is redirected, not
  cleared, and is named so (conftest.REDIRECTED). A static row holds the tuple against the walk; pytester rows show the
  variables cleared and test_rc2_compile's four `@rc2_env` tests skipped with TELPERION_LEAN_ENV_RC2 set (set inside
  the row's own process and child only, by monkeypatch).
- R-3: the marker is registered once, in pyproject.toml, with `--strict-markers`.
- R-4 and c5-7: each shim line names the test (`test=<node id>`) and the tool; leanchecker and lean4export get shims.
- R-5 (c5-5): every file with a Lean-gated test is in a lean-checks shard or in its NOT IN CI block with a reason.
- c5-4: a recording mode for `--lean-block` runs (`--lean-record FILE`): pass-through wrappers first on PATH append the
  test id and the tool to FILE, then run the real tool. Off unless the flag is given; tested here on fakes."""
from __future__ import annotations

import ast
import os
import re
import sys
import tomllib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"
sys.path.insert(0, str(TESTS))
import conftest  # noqa: E402
from child_env import child_pythonpath  # noqa: E402  (tests/child_env.py, Round One C-5b)

pytest_plugins = ["pytester"]

LEAN_TOOLS = ("lake", "lean", "elan", "leanchecker", "lean4export")
_ENVNAME = re.compile(r"(LEAN|ZOO|ELAN|^TELPERION_)")      # bb r-1: every TELPERION_ variable counts
#: TELPERION_ variables read in a gating place that are NOT Lean gates, each with its reason (bb r-1). Exact: each is
#: read by some test the walk reads.
NOT_GATE_VARS = {
    "TELPERION_ARB_SLOW": "opts in to the slow Arb (python-flint) certifications of test_fakes_library; no Lean",
    "TELPERION_REQUIRE_FLINT": "makes a missing python-flint a failure instead of a skip (CI sets it); no Lean",
    "TELPERION_HOME": "set to a temp dir in every test by conftest's autouse ledger guard (K-2 m-2); no Lean",
    # C-7 v3 (bb R-301 c-2, c-3): where test_c7_census_twins_lean writes its table and raw outputs, and the run that
    # labels them; none of them opens a Lean gate.
    "C7_OUT": "the folder test_c7_census_twins_lean writes its table and raw Lean outputs into (C-7 v3); no Lean",
    "GITHUB_SHA": "the commit test_c7_census_twins_lean writes into its table's first line (C-7 v3); no Lean",
    "GITHUB_RUN_ID": "the run test_c7_census_twins_lean writes into its table's first line (C-7 v3); no Lean",
}
SCHEMES = ("ENV", "ENVVAR", "WHICH")

#: Tests the walk sees under a Lean gate that must NOT be marked, each with its reason.
NOT_MARKED = {
    "tests/test_no_lake_guard.py::test_lean_env_ready_is_false_under_the_guard":
        "tests the guard itself: lean_env_ready must be False under it",
    "tests/test_no_lake_guard.py::test_home_and_elan_home_are_the_sandbox":
        "tests the guard itself: reads ELAN_HOME to check the redirection",
    # bb R-79: the walk flags, the before run decides; these three PASSED in the default run at e52632a5
    "tests/test_closure_audit_replay.py::test_run_replayed_splits_trusted_and_untrusted_imports":
        "runs on fake_trusted_env and a fake run; its local `manifest` shares the name of the module's LEAN_ENV "
        "fixture, which the walk (names by identifier, not scope) took for it",
    "tests/test_lean_replay.py::test_under_prefix_is_a_path_boundary_not_a_string_prefix":
        "pure (tmp_path only, under the file's heading \"Pure: the trusted/untrusted split.\"); its local `lib` shares "
        "the name of the module's LEAN_ENV fixture `lib`",
    "tests/test_lean_replay.py::test_under_prefix_resolves_symlinks_both_ways":
        "pure (tmp_path only); its local `lib` shares the name of the module's LEAN_ENV fixture `lib`",
}
#: bb R-79: the BEFORE outcome of every item of every flagged test, from the Lead's default runs at e52632a5:
#: C5_BEFORE_ids.tsv 587f22ba (tests/test_*.py) and C5_BEFORE_ids_evolve.tsv 3a1c8824 (tests/evolve), pinned by md5.
BEFORE_FIXTURE = TESTS / "fixtures" / "r1c_o9_before_flagged.tsv"
BEFORE_FIXTURE_MD5 = "d860837521109524b64baf60088ab7ff"


# ---------------------------------------------------------------- the walk (R-1)
def _env_names(node) -> set[str]:
    out = set()
    for x in ast.walk(node):
        if isinstance(x, ast.Call) and ast.unparse(x.func).endswith(("environ.get", "getenv")) and x.args \
                and isinstance(x.args[0], ast.Constant) and isinstance(x.args[0].value, str):
            out.add(x.args[0].value)
        if isinstance(x, ast.Subscript) and ast.unparse(x.value).endswith("environ") \
                and isinstance(x.slice, ast.Constant) and isinstance(x.slice.value, str):
            out.add(x.slice.value)
    return out


def _schemes_in(node) -> set[str]:
    out = set()
    for c in (x for x in ast.walk(node) if isinstance(x, ast.Call)):
        f = ast.unparse(c.func)
        if f.endswith("lean_env_ready"):
            out.add("ENV")
        if f.endswith("which") and c.args and isinstance(c.args[0], ast.Constant) and c.args[0].value in LEAN_TOOLS:
            out.add("WHICH")
    if any(_ENVNAME.search(n) and n not in NOT_GATE_VARS for n in _env_names(node)):
        out.add("ENVVAR")
    return out


def _is_lean_mark(node) -> bool:
    return bool(re.search(r"\bmark\.lean\b", ast.unparse(node)))


def walk(tests_dir: Path = TESTS) -> dict[str, dict]:
    """{node id (file::name): {"schemes": set, "marked": bool, "vars": set}} for every test function under a Lean gate
    or marked. `vars` is every environment variable name read in its gating places.

    It reads every test_*.py under tests/ at any depth (bb u-1: the universe CI collects; 397 tracked files at main
    e52632a5, plus this file).

    Its limits (bb c5-3): a fixture is followed one hop (not a fixture a fixture requests); a module-level name is
    resolved inside its own module only (not one imported from another test module), and by IDENTIFIER, not by
    scope, so a local variable that shares a module fixture's name is taken for that fixture (the three NOT_MARKED
    entries of R-79 are this); a gate built at run time (a computed variable name, a skip in a helper module outside
    tests/) is not seen."""
    root = tests_dir.parent
    conf = {}
    cf = tests_dir / "conftest.py"
    if cf.is_file():
        for n in ast.parse(cf.read_text(encoding="utf-8")).body:
            if isinstance(n, ast.FunctionDef) and any("fixture" in ast.unparse(d) for d in n.decorator_list):
                conf[n.name] = n
    out = {}
    for p in sorted(tests_dir.rglob("test_*.py")):
        t = ast.parse(p.read_text(encoding="utf-8"))
        rel = p.relative_to(root).as_posix()
        fixtures = dict(conf)
        for n in ast.walk(t):
            if isinstance(n, ast.FunctionDef) and any("fixture" in ast.unparse(d) for d in n.decorator_list):
                fixtures[n.name] = n
        pytestmark = [n.value for n in t.body if isinstance(n, ast.Assign)
                      and any(getattr(tg, "id", "") == "pytestmark" for tg in n.targets)]
        named: dict[str, tuple[set, bool, set]] = {}
        for _ in range(4):                                       # module-level names, to a fixed point
            for n in t.body:
                if isinstance(n, ast.Assign):
                    names, node = [tg.id for tg in n.targets if isinstance(tg, ast.Name)], n.value
                elif isinstance(n, ast.FunctionDef) and not n.name.startswith("test"):
                    names, node = [n.name], n
                else:
                    continue
                s, m, v = _schemes_in(node), _is_lean_mark(node), _env_names(node)
                for x in ast.walk(node):
                    if isinstance(x, ast.Name) and x.id in named and x.id not in names:
                        s, m, v = s | named[x.id][0], m or named[x.id][1], v | named[x.id][2]
                for k in names:
                    old = named.get(k, (set(), False, set()))
                    named[k] = (old[0] | s, old[1] or m, old[2] | v)
        defs = []
        for n in t.body:
            if isinstance(n, ast.FunctionDef) and n.name.startswith("test"):
                defs.append((n.name, n, []))
            elif isinstance(n, ast.ClassDef) and n.name.startswith("Test"):
                defs += [(f"{n.name}.{m.name}", m, n.decorator_list) for m in n.body
                         if isinstance(m, ast.FunctionDef) and m.name.startswith("test")]
        for name, fn, cls_decos in defs:
            parts = [*fn.decorator_list, *cls_decos, *pytestmark]
            gating = [*parts, *(fixtures[a.arg] for a in fn.args.args if a.arg in fixtures)]
            s, v = _schemes_in(fn), set()
            marked = any(_is_lean_mark(d) for d in parts)
            for g in gating:
                s |= _schemes_in(g)
                v |= _env_names(g)
            for part in [*gating, fn]:
                for x in ast.walk(part):
                    if isinstance(x, ast.Name) and x.id in named:
                        s |= named[x.id][0]
                        v |= named[x.id][2]
                        marked = marked or (named[x.id][1] and part is not fn)
            if s or marked:
                out[f"{rel}::{name}"] = {"schemes": s, "marked": marked, "vars": v}
    return out


def test_R1_every_test_under_a_lean_gate_is_marked():
    unmarked = sorted(k for k, r in walk().items() if r["schemes"] and not r["marked"] and k not in NOT_MARKED)
    assert unmarked == [], f"{len(unmarked)} Lean-gated test(s) without @pytest.mark.lean: {unmarked}"


def test_R1_the_not_marked_list_is_exact():
    w = walk()
    assert all(k in w and w[k]["schemes"] and not w[k]["marked"] for k in NOT_MARKED), NOT_MARKED


def _before() -> dict[str, set[str]]:
    import hashlib
    assert hashlib.md5(BEFORE_FIXTURE.read_bytes()).hexdigest() == BEFORE_FIXTURE_MD5
    out: dict[str, set[str]] = {}
    for line in BEFORE_FIXTURE.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            k, _cls, _name, outcome = line.split("\t")
            out.setdefault(k, set()).add(outcome)
    return out


def _before_run_problems(before: dict, w: dict) -> dict:
    """bb R-79 and s-1, over the tests IN the before record only: one there whose items were all skipped and that is
    still flagged is marked; one with an item that passed is in NOT_MARKED (and not marked); mixed outcomes fail. A
    marked test NOT in the record is new since e52632a5, and nothing is said of it (the guard's default run holds new
    tests)."""
    in_record = {k: r for k, r in w.items() if k in before}
    return dict(
        skipped_flagged_unmarked=sorted(k for k, r in in_record.items()
                                        if before[k] == {"skipped"} and r["schemes"] and not r["marked"]),
        passed_not_in_not_marked=sorted(k for k, r in in_record.items()
                                        if before[k] == {"passed"} and (r["marked"] or k not in NOT_MARKED)),
        not_marked_not_passed=sorted(k for k in NOT_MARKED if before.get(k) != {"passed"}),
        mixed=sorted(k for k, o in before.items() if len(o) > 1))


def test_R1_the_before_run_decides():
    """The record of C-5's migration at main e52632a5 (bb R-79, s-1): over the tests in the before record, a flagged
    test whose items were all skipped is marked, one that passed is in NOT_MARKED, and none is mixed. Tests added since
    e52632a5 are not in the record and are not this row's: the guard's default run holds them."""
    problems = _before_run_problems(_before(), walk())
    assert all(v == [] for v in problems.values()), problems


def test_R1_control_the_before_run_row_speaks_only_of_the_record():
    before = {"t::a": {"skipped"}, "t::b": {"passed"}, "t::c": {"skipped", "passed"}}
    w = {"t::a": {"schemes": {"ENV"}, "marked": True}, "t::b": {"schemes": {"ENV"}, "marked": False},
         "t::new": {"schemes": {"ENV"}, "marked": True}}
    p = _before_run_problems(before, w)
    assert p["skipped_flagged_unmarked"] == [] and p["mixed"] == ["t::c"]
    assert "t::new" not in str(p)                                  # a marked test not in the record: nothing said
    w["t::a"]["marked"] = False
    assert _before_run_problems(before, w)["skipped_flagged_unmarked"] == ["t::a"]


def test_R1_the_not_gate_variables_table_is_exact():
    """bb r-1: each NOT_GATE_VARS entry is read in the gating places or body of some test in tests/."""
    read = set()
    for p in TESTS.rglob("test_*.py"):
        read |= _env_names(ast.parse(p.read_text(encoding="utf-8")))
    assert set(NOT_GATE_VARS) - read == set(), sorted(set(NOT_GATE_VARS) - read)


def test_R1_the_walk_sees_every_file_a_text_search_names():
    """bb's note on the first pass (d-1): the second method stays as the control. Every test file whose text names
    lean_env_ready (as a word) holds a test the walk reports under the ENV scheme."""
    named = {p.relative_to(ROOT).as_posix() for p in TESTS.rglob("test_*.py")
             if p.name != Path(__file__).name                    # this file names it in its own rows' text
             and re.search(r"\blean_env_ready\b", p.read_text(encoding="utf-8"))}
    seen = {k.split("::")[0] for k, r in walk().items() if "ENV" in r["schemes"]}
    assert named - seen == set(), sorted(named - seen)


def test_R1_control_a_planted_unmarked_gate_is_reported(tmp_path):
    d = tmp_path / "tests"
    d.mkdir()
    (d / "test_planted.py").write_text(
        "import pytest\nfrom lean_env import lean_env_ready\n\n"
        "@pytest.mark.skipif(not lean_env_ready('E'), reason='no env')\ndef test_a():\n    pass\n\n\n"
        "@pytest.mark.lean\n@pytest.mark.skipif(not lean_env_ready('E'), reason='no env')\ndef test_b():\n    pass\n",
        encoding="utf-8")
    w = walk(d)
    assert w["tests/test_planted.py::test_a"] == {"schemes": {"ENV"}, "marked": False, "vars": set()}
    assert w["tests/test_planted.py::test_b"]["marked"] is True


# ---------------------------------------------------------------- c5-2: one tuple of gate variables
def test_C52_every_gate_variable_the_walk_finds_is_in_the_guards_tuple():
    found = set().union(*(r["vars"] for r in walk().values())) - set(NOT_GATE_VARS)
    gate = set(getattr(conftest, "GATE_VARS", ()))
    redirected = set(getattr(conftest, "REDIRECTED", ()))
    assert "ELAN_HOME" in redirected and "HOME" in redirected
    assert found - gate - redirected == set(), sorted(found - gate - redirected)
    assert all(v.startswith("TELPERION_") for v in gate), gate


#: C-7 v3 (bb R-312 (1)): the three NOT_GATE_VARS entries C-7 added, and the ONE place each may be read: the `built`
#: fixture of tests/test_c7_census_twins_lean.py, which writes the census table into C7_OUT and the commit and run
#: into its first line. None of them selects Lean, changes a built text, or names a path a build reads.
C7_ENTRIES = ("C7_OUT", "GITHUB_SHA", "GITHUB_RUN_ID")
C7_PLACE = ("tests/test_c7_census_twins_lean.py", "built")


def c7_entry_reads(tests_dir: Path = TESTS) -> list[tuple[str, str, str]]:
    """(file, top-level function or "<module>", name) of every read of a C7_ENTRIES name in a .py file under tests/."""
    out = []
    for p in sorted(tests_dir.rglob("*.py")):
        t = ast.parse(p.read_text(encoding="utf-8"))
        rel = p.relative_to(tests_dir.parent).as_posix()
        for top in t.body:
            where = top.name if isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) else "<module>"
            for n in sorted(_env_names(top) & set(C7_ENTRIES)):
                out.append((rel, where, n))
    return out


def test_C52_the_c7_entries_are_read_only_where_their_reasons_say():
    """bb R-312 (1): each C-7 NOT_GATE_VARS entry is read only in its one place (a read in a decorator, a pytestmark,
    a skip condition or any other function would let it gate Lean unseen); and each is in NOT_GATE_VARS with a
    reason."""
    reads = c7_entry_reads()
    assert {n for _f, _w, n in reads} == set(C7_ENTRIES), reads
    assert [r for r in reads if (r[0], r[1]) != C7_PLACE] == [], reads
    assert all(NOT_GATE_VARS.get(n) for n in C7_ENTRIES)


def _child_env(monkeypatch):
    monkeypatch.setenv("PYTHONPATH", child_pythonpath())
    monkeypatch.setenv("PYTHONDONTWRITEBYTECODE", "1")


def test_C52_the_guard_clears_every_gate_variable(pytester, monkeypatch):
    """Each gate variable the walk finds, set (to a path that does not exist) in this process and so in the child, is
    absent inside the child's test under the guard."""
    found = sorted(v for r in walk().values() for v in r["vars"]
                   if v.startswith("TELPERION_") and v not in NOT_GATE_VARS)
    assert found
    for v in found:
        monkeypatch.setenv(v, str(pytester.path / "no_such_env"))
    _child_env(monkeypatch)
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_seen=f"import os\n\ndef test_none_set():\n    assert [v for v in {sorted(set(found))!r} "
                                  f"if v in os.environ] == []\n")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider")
    assert res.ret == pytest.ExitCode.OK, res.stdout.str()[-2000:]


def test_C52_the_rc2_env_tests_skip_with_their_variable_set(pytester, monkeypatch):
    """test_rc2_compile's four `@rc2_env` tests (seven items: one is parametrized four ways), with
    TELPERION_LEAN_ENV_RC2 set to a path that does not exist, in a default run under the guard: every item is skipped,
    none runs."""
    monkeypatch.setenv("TELPERION_LEAN_ENV_RC2", str(pytester.path / "no_such_rc2_env"))
    _child_env(monkeypatch)
    res = pytester.runpytest_subprocess(str(TESTS / "test_rc2_compile.py"), "-k", "rc2_env", "-p", "no:cacheprovider",
                                        "--rootdir", str(ROOT), "-rs")
    out = res.parseoutcomes()
    assert out.get("skipped") == 7 and not out.get("passed") and not out.get("failed") and not out.get("errors"), \
        res.stdout.str()[-3000:]


# ---------------------------------------------------------------- R-3: one registration, strict markers
def _ini() -> dict:
    return tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["pytest"]["ini_options"]


def test_R3_the_lean_marker_is_registered_once_in_pyproject_with_strict_markers():
    ini = _ini()
    assert any(m.split(":", 1)[0].strip() == "lean" for m in ini.get("markers", [])), ini
    assert "--strict-markers" in str(ini.get("addopts", "")), ini
    assert "addinivalue_line" not in Path(conftest.__file__).read_text(encoding="utf-8")


def test_R3_control_a_misspelt_marker_is_an_error(pytester, monkeypatch):
    _child_env(monkeypatch)
    ini = _ini()
    lines = ["[tool.pytest.ini_options]"] + [f"{k} = {v!r}".replace("'", '"') for k, v in ini.items()
                                             if k in ("markers", "addopts")]
    pytester.makepyprojecttoml("\n".join(lines) + "\n")
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_typo="import pytest\n\n@pytest.mark.Lean\ndef test_x():\n    pass\n")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider")
    assert res.ret in (pytest.ExitCode.INTERRUPTED, pytest.ExitCode.USAGE_ERROR), res.stdout.str()[-2000:]
    assert "'Lean' not found in `markers`" in res.stdout.str() + res.stderr.str()


# ---------------------------------------------------------------- R-4 and c5-7: shims for five tools, naming the test
@pytest.mark.parametrize("tool", LEAN_TOOLS)
def test_R4_a_shim_line_names_the_test_and_the_tool(pytester, monkeypatch, tool):
    _child_env(monkeypatch)
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_stray=f"import subprocess\n\ndef test_calls():\n"
                                   f"    p = subprocess.run([{tool!r}, '--version'], capture_output=True)\n"
                                   f"    assert p.returncode == 97\n")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider")
    assert res.ret == pytest.ExitCode.TESTS_FAILED, res.stdout.str()[-2000:]
    kept = list(pytester.path.glob("nolake_blocked_calls_*.log"))
    assert len(kept) == 1, res.stdout.str()[-2000:]
    text = kept[0].read_text()
    assert f"argv={tool} --version" in text and "test=test_stray.py::test_calls" in text, text


def test_R4_the_shims_cover_every_tool_the_path_drops():
    assert set(conftest.SHIMS) == set(conftest.TOOLS) == set(LEAN_TOOLS)


# ---------------------------------------------------------------- R-5 (c5-5): every Lean-gated file has a CI place
_REASON = "local blocks only; last run on real Lean:"
#: The two NOT IN CI entries that predate C-5, pinned by file name (bb r-3).
EXISTING_NOT_IN_CI = ("tests/test_vacuity_probes.py", "tests/test_negation_probe_memory.py")


_TEST_PATH = re.compile(r"tests/[\w/.-]*?test_\w+\.py")


def ci_run_files(workflows: Path = ROOT / ".github" / "workflows") -> set[str]:
    """bb s-2: a test file is run in CI if it is in a lean-checks shard's `files:` list, or if its path stands on a
    NON-comment line of any workflow under .github/workflows that passes --lean-block on a non-comment line."""
    out = set()
    for wf in sorted(workflows.glob("*.y*ml")):
        lines = [ln for ln in wf.read_text(encoding="utf-8").splitlines() if not ln.lstrip().startswith("#")]
        for ln in lines:
            m = re.match(r"^\s+files:\s*(.+)$", ln)
            if wf.name == "lean-checks.yml" and m:
                out |= set(m.group(1).split())
        if any("--lean-block" in ln for ln in lines):
            out |= {p for ln in lines for p in _TEST_PATH.findall(ln)}
    return out


def _workflow():
    text = (ROOT / ".github" / "workflows" / "lean-checks.yml").read_text(encoding="utf-8")
    block = text[text.index("# NOT IN CI"):text.index("# END NOT IN CI")]
    return ci_run_files(), block


def test_R5_every_file_with_a_lean_gated_test_is_in_a_shard_or_named_with_a_reason():
    """A file with a Lean-gated or lean-marked test (NOT_MARKED's guard tests left out) is run in CI (ci_run_files: a
    lean-checks shard, or a non-comment line of any workflow that passes --lean-block), or has an entry in
    lean-checks' NOT IN CI block: one of the two entries there before C-5, or one with c5-5's plain reason
    ("local blocks only; last run on real Lean: <record> or not found")."""
    files = sorted({k.split("::")[0] for k, r in walk().items()
                    if (r["marked"] or r["schemes"]) and k not in NOT_MARKED})
    shard, block = _workflow()
    entries = block.split("\n# - ")
    missing = [f for f in files if f not in shard and not any(
        f in e and (_REASON in e or f in EXISTING_NOT_IN_CI) for e in entries)]
    assert missing == [], f"{len(missing)} file(s) with Lean-gated tests in no shard and not named: {missing}"


# ---------------------------------------------------------------- c5-4: the recording mode, on fakes
def test_R5_control_a_workflow_counts_a_file_only_on_a_non_comment_line(tmp_path):
    (tmp_path / "a.yml").write_text("jobs:\n  j:\n    steps:\n      - run: pytest tests/test_x.py --lean-block\n")
    (tmp_path / "b.yml").write_text("jobs:\n  j:\n    steps:\n      # tests/test_y.py\n"
                                    "      - run: pytest tests/test_z.py --lean-block\n")
    (tmp_path / "c.yml").write_text("jobs:\n  j:\n    steps:\n      - run: pytest tests/test_w.py\n")
    assert ci_run_files(tmp_path) == {"tests/test_x.py", "tests/test_z.py"}


def _fake_tools(d: Path) -> Path:
    d.mkdir()
    for t in ("lake", "lean", "elan"):
        f = d / t
        f.write_text(f'#!/bin/sh\necho "FAKE {t} $*"\nexit 3\n')
        f.chmod(0o755)
    return d


#: No lake, lean or elan lives in either (test_C54_the_system_dirs_hold_no_lean_tool).
SYSTEM_DIRS = ("/usr/bin", "/bin")


def _guard_off_child(monkeypatch, pytester) -> Path:
    """bb r-2: a child that runs with --lean-block (the guard OFF) gets a PATH built explicitly (the fakes directory and
    the system directories, never the parent's PATH) and temporary HOME and ELAN_HOME."""
    _child_env(monkeypatch)
    fakes = _fake_tools(pytester.path / "fakes")
    monkeypatch.setenv("PATH", os.pathsep.join([str(fakes), *SYSTEM_DIRS]))
    monkeypatch.setenv("HOME", str(pytester.path / "home"))
    monkeypatch.setenv("ELAN_HOME", str(pytester.path / "home" / ".elan"))
    return fakes


def test_C54_the_system_dirs_hold_no_lean_tool():
    assert [f"{d}/{t}" for d in SYSTEM_DIRS for t in LEAN_TOOLS if os.path.exists(f"{d}/{t}")] == []


_CHILD_CALLS = ("runpytest", "runpytest_subprocess", "runpytest_inprocess", "inline_run", "run", "Popen",
                "check_output")


def test_C54_every_child_run_with_lean_block_builds_its_path_home_and_elan_home():
    """bb r-2: a static row. Every test function in tests/ that passes --lean-block to a child run (a runpytest call or
    a subprocess call with that argument) calls _guard_off_child, or sets PATH, HOME and ELAN_HOME by monkeypatch
    with a PATH that does not read the parent's."""
    bad = []
    for p in sorted(TESTS.rglob("test_*.py")):
        for fn in (n for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))) if isinstance(n, ast.FunctionDef)):
            child = [c for c in ast.walk(fn) if isinstance(c, ast.Call)
                     and ast.unparse(c.func).split(".")[-1] in _CHILD_CALLS
                     and any(isinstance(a, ast.Constant) and a.value == "--lean-block" for a in ast.walk(c))]
            if not child:
                continue
            src = ast.unparse(fn)
            sets = {v for v in ("PATH", "HOME", "ELAN_HOME") if re.search(rf"setenv\(['\"]{v}['\"]", src)}
            if "_guard_off_child(" not in src and (sets != {"PATH", "HOME", "ELAN_HOME"} or "environ['PATH']" in src
                                                    or 'environ["PATH"]' in src or "environ.get('PATH'" in src):
                bad.append(f"{p.relative_to(ROOT).as_posix()}::{fn.name}")
    assert bad == [], bad


def test_C54_recording_mode_records_the_test_and_the_tool_then_runs_the_tool(pytester, monkeypatch):
    _guard_off_child(monkeypatch, pytester)
    rec = pytester.path / "record.txt"
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_rec="import subprocess\n\ndef test_calls():\n"
                                 "    p = subprocess.run(['lake', 'build', 'X'], capture_output=True, text=True)\n"
                                 "    assert p.returncode == 3 and p.stdout.strip() == 'FAKE lake build X'\n")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider", "--lean-block", "--lean-record", str(rec))
    assert res.ret == pytest.ExitCode.OK, res.stdout.str()[-2000:] + res.stderr.str()[-1000:]
    assert rec.is_file() and "test=test_rec.py::test_calls" in rec.read_text() and "tool=lake" in rec.read_text()


def test_C54_without_its_flag_nothing_is_recorded(pytester, monkeypatch):
    fakes = _guard_off_child(monkeypatch, pytester)
    pytester.makeconftest(Path(conftest.__file__).read_text())
    pytester.makepyfile(test_norec="import shutil, subprocess\n\ndef test_calls():\n"
                                   f"    assert shutil.which('lake') == {str(fakes / 'lake')!r}\n"
                                   "    assert subprocess.run(['lake'], capture_output=True).returncode == 3\n")
    res = pytester.runpytest_subprocess("-p", "no:cacheprovider", "--lean-block")
    assert res.ret == pytest.ExitCode.OK, res.stdout.str()[-2000:]
    assert not list(pytester.path.glob("*record*"))
