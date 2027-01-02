"""Track B, B-2b (B2B_SHEET v0.4; RED expectation v0.3): the missions route foreign input through the door.

- The door gains a named output: `run_confined(..., stdout_to=<name>)` (form 1, the child's stdout is a file in the
  scratch), and a path named in the argv (form 2, lean's `-o`). Both are read back by `confine.read_output`, which
  walks the relative path one component at a time with no-follow, checks a regular file and its size by fstat on the
  descriptor it opened, and returns that descriptor; otherwise F-OUTPUT with a fixed why.
- P7 verify_campaign, P9 run_direct and P10 compose take a required `input_kind`. FOREIGN builds module by module with
  the pinned lean into a build dir of the caller's own (no lake, no lakefile read), exports through form 1, and runs
  nanoda in a second confined run. OWN keeps today's path, with measured timeouts.

Every row here runs on fakes and starts nothing (a spawn seam fails the test). The real reach of each group is named
in its heading. The Linux rows of B-2b are in tests/test_tb3_controls.py (H-3, H-4).
"""
from __future__ import annotations

import ast
import errno
import hashlib
import json
import os
import subprocess
import sys
import types
from pathlib import Path

import pytest

from telperion import confine as C

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
PINNED = "leanprover/lean4:v4.35.0"
FIX = ROOT / "tests" / "fixtures" / "tb2b_campaign"
K = C.InputKind


class SpawnReached(BaseException):
    """BaseException, so no `except Exception` in src can swallow it."""


def _boom(*a, **k):
    raise SpawnReached(f"a spawn seam was reached: {a[:1]!r}")


@pytest.fixture
def no_spawn(monkeypatch):
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    monkeypatch.setattr(C, "run_confined", _boom)


class FakeBackend:
    """Records each Plan; `on_run(plan)` may write the run's outputs into its scratch."""

    def __init__(self, on_run=None, stdout=""):
        self.plans = []
        self.on_run = on_run
        self.stdout = stdout
        self.no_survivor = lambda plan: True          # bb f-2: a row may say a plan's run left a survivor

    def self_check(self, *, toolchain, elaborate_mb):
        return []

    def run(self, plan):
        self.plans.append(plan)
        if self.on_run is not None:
            self.on_run(plan)
        return C.ConfinedResult(exit=0, stdout=self.stdout, stderr="", ended_by=None,
                                no_survivor=self.no_survivor(plan))


@pytest.fixture
def linux_fake(monkeypatch):
    fake = FakeBackend()
    monkeypatch.setattr(C.platform, "system", lambda: "Linux")
    monkeypatch.setattr(C, "_backend_for", lambda system: fake)
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    return fake


def _tc_dir(elan: Path) -> Path:
    return elan / "toolchains" / PINNED.replace("/", "--").replace(":", "---")


def pin_env(lean_dir: Path, tmp: Path, monkeypatch) -> Path:
    """Make `lean_dir` a pinned env: its lean-toolchain, a manifest of ours with no package, and a tmp elan holding
    the toolchain (bin/lean executable, lib/lean)."""
    (lean_dir / "lean-toolchain").write_text(PINNED + "\n", encoding="utf-8")
    (lean_dir / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
                                                             "packages": []}), encoding="utf-8")
    tc = _tc_dir(tmp / "elan")
    (tc / "bin").mkdir(parents=True, exist_ok=True)
    (tc / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    lean = tc / "bin" / "lean"
    lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    lean.chmod(0o755)
    monkeypatch.setenv("ELAN_HOME", str(tmp / "elan"))
    monkeypatch.delenv("TELPERION_LEAN_ENV", raising=False)
    return lean_dir


def _write_outputs(plan):
    """A fake confined lean: write each `-o`/`-i` path it was given, inside the scratch."""
    argv = list(plan.argv)
    for flag in ("-o", "-i"):
        if flag in argv:
            p = Path(argv[argv.index(flag) + 1])
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(b"OLEAN" if flag == "-o" else b"ILEAN")
    if plan.stdout_to is not None:
        Path(plan.stdout_to).write_bytes(b"EXPORT-BYTES\n")


# ------------------------------------------------------------------------------ A. the door's output capability
def test_A1_stdout_to_gives_the_plan_a_path_inside_the_scratch(tmp_path, monkeypatch, linux_fake):
    (tmp_path / "env").mkdir()
    env = pin_env(tmp_path / "env", tmp_path, monkeypatch)
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    tc = _tc_dir(tmp_path / "elan")
    roots = C.Roots(toolchain=C.Root("toolchain", tc, tc.parent), env=C.Root("env", env, env),
                    project=C.Root("project", env, env), system=())
    C.run_confined([str(tc / "bin" / "lean"), "--version"], roots=roots, scratch=scratch, env_allow={},
                   timeout=10.0, limits=C.Limits(16384, 64, 64, 256), input_kind=K.FOREIGN, stdout_to="export.txt")
    (plan,) = linux_fake.plans
    assert Path(plan.stdout_to) == scratch.resolve() / "export.txt"


def test_A2_read_output_returns_the_bytes_within_the_limit(tmp_path):
    (tmp_path / "out.txt").write_bytes(b"hello")
    with C.read_output(tmp_path, "out.txt", 10) as f:
        assert f.read() == b"hello"


def test_A2b_read_output_walks_two_components_and_returns_the_fstated_descriptor(tmp_path):
    (tmp_path / "A").mkdir()
    (tmp_path / "A" / "B.olean").write_bytes(b"OLEAN")
    own = os.open(tmp_path / "A" / "B.olean", os.O_RDONLY | os.O_NOFOLLOW)
    try:
        with C.read_output(tmp_path, "A/B.olean", 100) as f:
            assert os.fstat(f.fileno()).st_ino == os.fstat(own).st_ino
            assert f.read() == b"OLEAN"
    finally:
        os.close(own)


def _refused_why(fn):
    with pytest.raises(C.ConfineRefused) as e:
        fn()
    assert e.value.code == "F-OUTPUT"
    return e.value.reason.rsplit(": ", 1)[1]


@pytest.mark.parametrize("case", ["relpath", "missing", "directory", "file_symlink", "mid_dir_symlink", "oversize",
                                  "fifo"])
def test_A3_read_output_refuses_with_its_fixed_why(case, tmp_path):
    s = tmp_path / "scratch"
    s.mkdir()
    name, why, limit = "x", None, 100
    if case == "relpath":
        for bad in ("/etc/passwd", "A/../x", "A//x", ""):
            assert _refused_why(lambda: C.read_output(s, bad, limit)) == "not a relative path", bad
        return
    if case == "missing":
        why = "missing"
    elif case == "directory":
        (s / "x").mkdir()
        why = "not a regular file"
    elif case == "file_symlink":
        (s / "real").write_bytes(b"1")
        (s / "x").symlink_to(s / "real")
        why = "a symbolic link"
    elif case == "mid_dir_symlink":
        (s / "realdir").mkdir()
        (s / "realdir" / "B.olean").write_bytes(b"1")
        (s / "A").symlink_to(s / "realdir", target_is_directory=True)
        name, why = "A/B.olean", "a symbolic link"
    elif case == "oversize":
        (s / "x").write_bytes(b"0123456789AB")
        limit, why = 10, "over its size limit"               # the row lowers the limit: no test writes a GiB
    elif case == "fifo":
        os.mkfifo(s / "x")
        why = "not a regular file"
    assert _refused_why(lambda: C.read_output(s, name, limit)) == why


def test_A4_a_form2_output_swapped_for_a_symlink_is_refused(tmp_path):
    s = tmp_path / "scratch"
    (s / "A").mkdir(parents=True)
    (tmp_path / "elsewhere.olean").write_bytes(b"X")
    (s / "A" / "B.olean").symlink_to(tmp_path / "elsewhere.olean")        # what a hostile child could leave
    assert _refused_why(lambda: C.read_output(s, "A/B.olean", 100)) == "a symbolic link"


def test_A5_spawn_opens_stdout_to_exclusively_with_no_follow(tmp_path, monkeypatch):
    import telperion.confine_bwrap as B
    seen = {}

    class P:
        pid = 4242
        returncode = 0

        def __init__(self, argv, **kw):
            seen["stdout"] = kw.get("stdout")

        def communicate(self, timeout=None):
            return ("", "")

        def wait(self, timeout=None):
            return 0

        def poll(self):
            return 0
    monkeypatch.setattr(B.subprocess, "Popen", P)
    target = tmp_path / "export.txt"
    try:
        B.BwrapBackend()._spawn(["/bin/true"], tmp_path, 5.0, C.Limits(16384, 64, 64, 256), stdout_to=target)
    except Exception:
        pass                                        # the fake child does not satisfy the survivor read; not this row
    f = seen.get("stdout")
    assert f is not None and Path(f.name) == target
    flags = B._STDOUT_TO_FLAGS
    assert flags & os.O_EXCL and flags & os.O_NOFOLLOW and flags & os.O_CREAT
    (tmp_path / "exists.txt").write_text("already")
    with pytest.raises(C.ConfineRefused):
        B.BwrapBackend()._spawn(["/bin/true"], tmp_path, 5.0, C.Limits(16384, 64, 64, 256),
                                stdout_to=tmp_path / "exists.txt")


def test_A6_f_output_is_fixed_and_its_whys_a_fixed_set():
    assert C.REFUSAL["F-OUTPUT"] == "output {name} refused: {why}"
    assert C.OUTPUT_WHY == frozenset({"not a relative path", "missing", "not a regular file", "a symbolic link",
                                      "over its size limit", "unreadable"})


@pytest.mark.parametrize("err,why", [(errno.ENOENT, "missing"), (errno.ELOOP, "a symbolic link"),
                                     (errno.ENOTDIR, "not a regular file"), (errno.EACCES, "unreadable")])
def test_A7_every_oserror_of_the_walk_maps_to_a_fixed_why(err, why, tmp_path, monkeypatch):
    (tmp_path / "x").write_bytes(b"1")

    def openat(*a, **k):
        raise OSError(err, os.strerror(err))
    from telperion import confine_front
    monkeypatch.setattr(confine_front, "_openat", openat)             # bb's ruling (2): the walk lives there
    assert _refused_why(lambda: C.read_output(tmp_path, "x", 10)) == why


# ---------------------------------------------------------------------------------------------- B. the limits
def test_B1_each_kind_of_run_has_its_measured_limits():
    from telperion import verify as V
    assert V.EXPORT_LIMITS == C.Limits(memory_mb=16384, processes=64, file_mb=1024, scratch_mb=1536)
    assert V.BUILD_LIMITS == C.Limits(memory_mb=16384, processes=64, file_mb=256, scratch_mb=512)
    assert V.NANODA_LIMITS == C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256)
    assert V.INSPECT_LIMITS == C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256)
    assert (V.EXPORT_TIMEOUT, V.BUILD_TIMEOUT, V.NANODA_TIMEOUT, V.INSPECT_TIMEOUT) == (1800, 600, 1800, 1800)
    assert (V.OWN_LAKE_BUILD_TIMEOUT, V.OWN_EXPORT_TIMEOUT, V.OWN_INSPECT_TIMEOUT, V.OWN_RUN_DIRECT_TIMEOUT) == \
        (3600, 1800, 1800, 1800)


# ------------------------------------------------------------------------------------------- C. P7 (deep verify)
def _campaign(tmp_path: Path, monkeypatch) -> Path:
    """A campaign of ours with a dotted module: lean/Statements.lean imports Tb.A.B, which imports Tb.C."""
    import shutil
    root = tmp_path / "camp"
    shutil.copytree(FIX, root)
    pin_env(root / "lean", tmp_path, monkeypatch)
    return root


DEMO = ROOT / "tests" / "fixtures" / "missions" / "demo_root" / "missions" / "demo_proved"


def _demo_campaign(tmp_path: Path, monkeypatch) -> Path:
    """The demo campaign (whose statements import Mathlib), with a fake built Mathlib package in its manifest, so the
    FOREIGN parser resolves `Mathlib` as external and the path reaches the door."""
    import shutil
    root = tmp_path / "missions" / "demo_proved"
    shutil.copytree(DEMO, root)
    lean = root / "lean"
    pin_env(lean, tmp_path, monkeypatch)
    pkg = lean / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    pkg.mkdir(parents=True)
    (pkg / "Mathlib.olean").write_bytes(b"MATHLIB")
    (lean / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
        "packages": [{"type": "git", "name": "mathlib", "url": "https://example.invalid/m", "rev": "0" * 40}]}),
        encoding="utf-8")
    return root


def _fb():
    from telperion.missions import foreign_build
    return foreign_build


def test_C1_deep_verify_needs_a_kind_and_refuses_a_str(tmp_path, monkeypatch, no_spawn):
    from telperion.missions.verify import verify_campaign
    root = _campaign(tmp_path, monkeypatch)
    with pytest.raises(TypeError, match="input_kind"):
        verify_campaign(root, deep_lean=True)
    with pytest.raises(TypeError, match="InputKind"):
        verify_campaign(root, deep_lean=True, input_kind="foreign")


def test_C2_a_runner_with_foreign_is_a_type_error(tmp_path, monkeypatch, no_spawn):
    from telperion.missions.verify import verify_campaign
    root = _campaign(tmp_path, monkeypatch)
    with pytest.raises(TypeError, match="runner"):
        verify_campaign(root, deep_lean=True, runner=lambda *a, **k: None, input_kind=K.FOREIGN)


def test_C3_foreign_builds_module_by_module_into_a_build_dir_of_its_own(tmp_path, monkeypatch, linux_fake):
    linux_fake.on_run = _write_outputs
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    build = tmp_path / "build"
    built = fb.build_foreign(root / "lean", "Statements", env_dir=root / "lean", build_dir=build)
    assert built == ["Tb.C", "Tb.A.B", "Statements"]                        # import order, a dotted module among them
    assert len(linux_fake.plans) == 3
    for i, plan in enumerate(linux_fake.plans):
        argv = list(plan.argv)
        assert not any(Path(a).name == "lake" for a in argv)
        o = Path(argv[argv.index("-o") + 1])
        assert o.resolve().is_relative_to(Path(plan.scratch).resolve())
        from telperion import verify as V
        assert plan.limits == V.BUILD_LIMITS and plan.timeout == V.BUILD_TIMEOUT
        if i:
            assert any(Path(r.path).resolve() == build.resolve() for r in plan.roots.system), plan.roots
            assert str(build.resolve()) in plan.env.get("LEAN_PATH", "")
        assert not Path(plan.scratch).resolve().is_relative_to(build.resolve())
    assert not build.resolve().is_relative_to(root.resolve())
    assert (build / "Tb" / "A" / "B.olean").read_bytes() == b"OLEAN"


@pytest.mark.parametrize("case", ["file_size", "module_count", "dotdot", "symlink_out", "not_regular", "cycle",
                                  "unknown_import"])
def test_C4_the_import_parser_is_bounded_and_refuses(case, tmp_path, monkeypatch, no_spawn):
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    lean = root / "lean"
    if case == "file_size":
        monkeypatch.setattr(fb, "MODULE_FILE_MAX_BYTES", 8)
    elif case == "module_count":
        monkeypatch.setattr(fb, "MODULE_COUNT_MAX", 2)
    elif case == "dotdot":
        (lean / "Statements.lean").write_text("import Tb.A.B\nimport ..Evil\n", encoding="utf-8")
    elif case == "symlink_out":
        (tmp_path / "outside.lean").write_text("theorem x : True := trivial\n", encoding="utf-8")
        (lean / "Tb" / "C.lean").unlink()
        (lean / "Tb" / "C.lean").symlink_to(tmp_path / "outside.lean")
    elif case == "not_regular":
        (lean / "Tb" / "C.lean").unlink()
        (lean / "Tb" / "C.lean").mkdir()
    elif case == "cycle":
        (lean / "Tb" / "C.lean").write_text("import Tb.A.B\n", encoding="utf-8")
    elif case == "unknown_import":
        (lean / "Statements.lean").write_text("import Tb.A.B\nimport Nowhere.Module\n", encoding="utf-8")
    with pytest.raises(fb.ForeignBuildRefused) as e:
        fb.module_order(lean, "Statements", env_dir=lean)
    want = {"file_size": "a module file is over its size limit",
            "module_count": "more modules than the count limit",
            "dotdot": "not a plain module name",
            "symlink_out": "a symbolic link",
            "not_regular": "not a regular file",
            "cycle": "an import cycle",
            "unknown_import": "an unknown import"}[case]
    assert e.value.why == want, e.value.why       # bb d-1: the exact why, so a second guard cannot stand in


def test_C5_no_lakefile_is_ever_opened(tmp_path, monkeypatch, linux_fake):
    linux_fake.on_run = _write_outputs
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    real_open, real_read = open, Path.read_text

    def guard(p, *a, **k):
        if Path(str(p)).name.startswith("lakefile"):
            raise SpawnReached(f"a lakefile was read: {p}")
        return real_open(p, *a, **k)

    def guard_read(self, *a, **k):
        if self.name.startswith("lakefile"):
            raise SpawnReached(f"a lakefile was read: {self}")
        return real_read(self, *a, **k)
    monkeypatch.setattr("builtins.open", guard)
    monkeypatch.setattr(Path, "read_text", guard_read)
    fb.build_foreign(root / "lean", "Statements", env_dir=root / "lean", build_dir=tmp_path / "build")


def test_C6_the_built_set_is_verifys_own_import_closure_on_an_own_fixture(tmp_path, monkeypatch, no_spawn):
    from telperion.missions import judge
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    lean = root / "lean"
    closure = judge.import_closure(lean, "Statements")
    local = {m for m in closure if (lean / (m.replace(".", "/") + ".lean")).is_file()}
    assert set(fb.module_order(lean, "Statements", env_dir=lean)) == local


def test_C7_foreign_never_reaches_run_lean(tmp_path, monkeypatch, linux_fake):
    from telperion.checks import lean_run
    linux_fake.on_run = _write_outputs
    monkeypatch.setattr(lean_run, "run_lean", _boom)
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    fb.build_foreign(root / "lean", "Statements", env_dir=root / "lean", build_dir=tmp_path / "build")


def test_C8_own_deep_verify_runs_todays_lake_build_with_its_timeout(tmp_path, monkeypatch):
    from telperion.missions.verify import verify_campaign
    root = _demo_campaign(tmp_path, monkeypatch)         # a campaign with its mission.toml (green run 0: the tb2b
    #                                                      fixture has none, so verify returned before step 7)
    seen = []

    def runner(argv, **kw):
        seen.append((list(argv), kw))
        return subprocess.CompletedProcess(argv, 0, "", "")
    verify_campaign(root, deep_lean=True, runner=runner, input_kind=K.OWN)
    (argv, kw), = seen
    assert argv == ["lake", "build"] and kw["cwd"] == str(root / "lean") and kw["timeout"] == 3600


def test_C9_foreign_deep_verify_on_macos_is_an_error_not_a_traceback(tmp_path, monkeypatch):
    from telperion.missions.verify import verify_campaign
    root = _demo_campaign(tmp_path, monkeypatch)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    report = verify_campaign(root, deep_lean=True, input_kind=K.FOREIGN)
    assert any("F-MAC" in e for e in report.errors), report.errors


def test_C10_the_own_fixtures_largest_olean_is_under_the_build_limit(tmp_path, monkeypatch, linux_fake):
    """A measurement row: with the fake lean the oleans are tiny; the real size is read in H-4 on Linux."""
    linux_fake.on_run = _write_outputs
    from telperion import verify as V
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    build = tmp_path / "build"
    fb.build_foreign(root / "lean", "Statements", env_dir=root / "lean", build_dir=build)
    sizes = [p.stat().st_size for p in build.rglob("*.olean")]
    print("C-10 largest olean bytes:", max(sizes))
    assert max(sizes) <= V.BUILD_LIMITS.file_mb * 1024 * 1024


def test_C11_the_cli_door_passes_foreign_and_refuses_on_macos(tmp_path, monkeypatch, capsys):
    """The door is `mission verify --deep-lean`. It reports a refusal as one ERROR line holding F-MAC and returns 1
    (its own failure code), not the module doors' rc 2 (named at the RED run)."""
    calls = [n for n in ast.walk(ast.parse((SRC / "cli.py").read_text(encoding="utf-8")))
             if isinstance(n, ast.Call) and getattr(n.func, "id", getattr(n.func, "attr", "")) == "verify_campaign"]
    assert calls and all(any(k.arg == "input_kind" and ast.unparse(k.value) == "InputKind.FOREIGN"
                             for k in c.keywords) for c in calls)
    from telperion.cli import main
    root = _demo_campaign(tmp_path, monkeypatch)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    rc = main(["mission", "--missions-root", str(root.parent), "verify", root.name, "--deep-lean"])
    out = capsys.readouterr().out
    assert rc == 1 and sum(1 for ln in out.splitlines() if ln.startswith("ERROR") and "F-MAC" in ln) == 1, out


# -------------------------------------------------------------------------------------------- D. P9 (run_direct)
def _direct(tmp_path, monkeypatch):
    sys.path.insert(0, str(ROOT / "tests"))
    import test_nanoda_direct as T
    from telperion.missions.nanoda_direct import Tools
    tel, camp, node = T._tmp_island_node(tmp_path)
    lean = tel / "examples" / "isl" / "lean"
    pin_env(lean, tmp_path, monkeypatch)
    nano = tmp_path / "nanoda_dir"
    nano.mkdir()
    (nano / "nanoda_bin").write_text("#!/bin/sh\nexit 0\n")
    (nano / "nanoda_bin").chmod(0o755)
    tools = Tools(telperion_root=tel, lean4export=tmp_path / "l4e" / "lean4export", nanoda=nano / "nanoda_bin",
                  nanoda_rev="f" * 40, out_dir=tmp_path / "rj")
    (tmp_path / "l4e").mkdir()
    (tmp_path / "l4e" / "lean4export").write_text("#!/bin/sh\nexit 0\n")
    return camp, node, tools


def test_D1_run_direct_needs_a_kind_refuses_a_str_and_a_run_with_foreign(tmp_path, monkeypatch, no_spawn):
    from telperion.missions.nanoda_direct import run_direct
    camp, node, tools = _direct(tmp_path, monkeypatch)
    with pytest.raises(TypeError, match="input_kind"):
        run_direct(camp, node, tools=tools)
    with pytest.raises(TypeError, match="InputKind"):
        run_direct(camp, node, tools=tools, input_kind="foreign")
    with pytest.raises(TypeError, match="run"):
        run_direct(camp, node, tools=tools, run=lambda *a, **k: (0, "", ""), input_kind=K.FOREIGN)


def _binary(plan) -> str:
    """Which binary a plan runs, by its file name (a path test can hold "nanoda" in a tmp dir's name)."""
    return {"nanoda_bin": "nanoda", "lean4export": "export", "lean": "build"}.get(Path(plan.argv[0]).name, "?")


def _direct_foreign(tmp_path, monkeypatch, linux_fake):
    from telperion.missions import nanoda_direct, provenance
    order = []
    real_sha, real_cd = provenance.sha256_file, provenance.closure_digest
    monkeypatch.setattr(provenance, "sha256_file", lambda p: (order.append("sha256_file"), real_sha(p))[1])
    monkeypatch.setattr(provenance, "closure_digest", lambda *a: (order.append("closure_digest"), real_cd(*a))[1])
    fb = _fb()
    real_build = fb.build_foreign
    monkeypatch.setattr(fb, "build_foreign", lambda *a, **k: (order.append("build"), real_build(*a, **k))[1])

    real_read = C.read_output
    monkeypatch.setattr(C, "read_output", lambda s, rel, mx: (order.append(f"read_output:{rel}"),
                                                              real_read(s, rel, mx))[1])

    def on_run(plan):
        order.append(_binary(plan))
        _write_outputs(plan)
    linux_fake.on_run = on_run
    linux_fake.stdout = "Checked 3 declarations with no errors\n"
    camp, node, tools = _direct(tmp_path, monkeypatch)
    log = nanoda_direct.run_direct(camp, node, tools=tools, input_kind=K.FOREIGN)
    return order, log


def test_D2_foreign_hashes_before_its_build_then_exports_then_checks(tmp_path, monkeypatch, linux_fake):
    order, _log = _direct_foreign(tmp_path, monkeypatch, linux_fake)
    first_build = order.index("build")
    assert "closure_digest" in order[:first_build] and "sha256_file" in order[:first_build], order
    rest = [o for o in order if o in ("export", "nanoda")]
    assert rest[-2:] == ["export", "nanoda"], order


def test_D3_the_export_is_form1_with_export_limits_and_no_lake(tmp_path, monkeypatch, linux_fake):
    from telperion import verify as V
    _direct_foreign(tmp_path, monkeypatch, linux_fake)
    export = [p for p in linux_fake.plans if p.stdout_to is not None and _binary(p) == "export"]
    assert len(export) == 1
    (p,) = export
    assert p.limits == V.EXPORT_LIMITS and p.timeout == V.EXPORT_TIMEOUT
    assert not any(a == "lake" for a in p.argv)
    # bb's nanoda-root ruling (a): the toolchain root is the pinned lean's; lean4export's dir is a root of its own
    assert Path(p.roots.toolchain.path).resolve() == _tc_dir(tmp_path / "elan").resolve()
    l4e = (tmp_path / "l4e").resolve()
    assert any(Path(r.path).resolve() == l4e for r in p.roots.system)
    assert Path(p.argv[0]).resolve().is_relative_to(l4e)


def test_D4_nanoda_runs_confined_with_its_own_roots_and_no_lean_path(tmp_path, monkeypatch, linux_fake):
    from telperion import verify as V
    order, _log = _direct_foreign(tmp_path, monkeypatch, linux_fake)
    (e,) = [p for p in linux_fake.plans if _binary(p) == "export"]
    (p,) = [p for p in linux_fake.plans if _binary(p) == "nanoda"]
    # bb's nanoda-root ruling (a): the toolchain root stays the pinned lean's (the self-check runs that lean);
    # nanoda's dir is a root of its own, and nanoda runs from inside it
    assert Path(p.roots.toolchain.path).resolve() == _tc_dir(tmp_path / "elan").resolve()
    nano = (tmp_path / "nanoda_dir").resolve()
    assert any(Path(r.path).resolve() == nano for r in p.roots.system)
    assert Path(p.argv[0]).resolve().is_relative_to(nano)
    assert "LEAN_PATH" not in p.env
    assert p.limits == V.NANODA_LIMITS and p.timeout == V.NANODA_TIMEOUT
    # n-1: the export passes read_output before nanoda runs; nanoda's read-only root is the export run's own scratch,
    # with the same relpath, and that dir is never a scratch again
    assert order.index("read_output:export.txt") < order.index("nanoda"), order
    assert any(Path(r.path).resolve() == Path(e.scratch).resolve() for r in p.roots.all())
    assert Path(e.stdout_to).resolve() == Path(e.scratch).resolve() / "export.txt"
    assert all(Path(q.scratch).resolve() != Path(e.scratch).resolve() for q in linux_fake.plans if q is not e)


def test_D5_the_log_is_written_as_today_from_the_read_back_bytes(tmp_path, monkeypatch, linux_fake):
    _order, log = _direct_foreign(tmp_path, monkeypatch, linux_fake)
    text = Path(log).read_text()
    assert "REJUDGE-HEADER" in text and "EXPORT-BYTES" in text


def test_D6_own_keeps_todays_run_with_its_timeout(tmp_path, monkeypatch):
    from telperion.missions.nanoda_direct import run_direct
    camp, node, tools = _direct(tmp_path, monkeypatch)
    seen = []

    def run(cmd, *, cwd, timeout=None):
        seen.append((list(cmd), timeout))
        return (0, "<export>\n", "") if cmd[0] == "lake" else (0, "Checked 3 declarations with no errors\n", "")
    run_direct(camp, node, tools=tools, run=run, input_kind=K.OWN)
    assert [s[0][0] for s in seen] == ["lake", str(tools.nanoda)]
    assert all(t == 1800 for _c, t in seen)


# ------------------------------------------------------------------------------------------------ E. P10 (compose)
def _bundle(tmp_path, monkeypatch):
    b = tmp_path / "bundle"
    b.mkdir()
    return pin_env(b, tmp_path, monkeypatch)


def test_E1_export_sha256_foreign_hashes_the_read_back_file(tmp_path, monkeypatch, linux_fake):
    from telperion import verify as V
    from telperion.missions import compose
    linux_fake.on_run = _write_outputs
    b = _bundle(tmp_path, monkeypatch)
    got = compose.export_sha256(b, "M", "c", str(tmp_path / "lean4export"), input_kind=K.FOREIGN)
    assert got == hashlib.sha256(b"EXPORT-BYTES\n").hexdigest()
    (p,) = linux_fake.plans
    assert p.stdout_to is not None and p.limits == V.EXPORT_LIMITS and p.timeout == V.EXPORT_TIMEOUT


def test_E2_export_sha256_own_runs_todays_argv_with_its_timeout(tmp_path, monkeypatch):
    from telperion.missions import compose
    seen = {}

    class P:
        def __init__(self, argv, **kw):
            seen["argv"], seen["kw"] = list(argv), kw
            self.stdout = __import__("io").BytesIO(b"bytes")
            self.returncode = 0

        def wait(self, timeout=None):
            seen["timeout"] = timeout
            return 0
    monkeypatch.setattr(subprocess, "Popen", P)
    compose.export_sha256(tmp_path, "M", "c", "l4e", input_kind=K.OWN)
    assert seen["argv"] == ["lake", "env", "l4e", "M", "--", "c"] and seen["timeout"] == 1800


def test_E3_inspect_foreign_is_confined_with_the_script_as_its_own_root(tmp_path, monkeypatch, linux_fake):
    from telperion import verify as V
    from telperion.missions import compose
    linux_fake.stdout = '{"ok": true}\n'
    b = _bundle(tmp_path, monkeypatch)
    compose.inspect(b, "M", "t", input_kind=K.FOREIGN)
    (p,) = linux_fake.plans
    assert "--run" in p.argv and not any(a == "lake" for a in p.argv)
    script = Path(p.argv[p.argv.index("--run") + 1])
    assert any(script.resolve().is_relative_to(Path(r.path).resolve()) and
               Path(r.path).resolve() == compose.INSPECT_SCRIPT.parent.resolve() for r in p.roots.system)
    assert p.limits == V.INSPECT_LIMITS and p.timeout == V.INSPECT_TIMEOUT


def test_E3b_inspect_own_runs_todays_argv_with_its_timeout(tmp_path, monkeypatch):
    from telperion.missions import compose
    seen = {}

    def run(argv, **kw):
        seen["argv"], seen["kw"] = list(argv), kw
        return subprocess.CompletedProcess(argv, 0, '{"ok": true}\n', "")
    monkeypatch.setattr(subprocess, "run", run)
    compose.inspect(tmp_path, "M", "t", input_kind=K.OWN)
    assert seen["argv"][:4] == ["lake", "env", "lean", "--run"] and seen["kw"]["timeout"] == 1800


@pytest.mark.parametrize("arg,ok", [("own", True), ("foreign", True), ("both", False), (None, False)])
def test_E4_compose_main_reads_its_kind_by_a_closed_table(arg, ok, capsys):
    from telperion.missions import compose
    if arg is not None and ok:
        assert compose.KIND_TABLE[arg] is (K.OWN if arg == "own" else K.FOREIGN)
        return
    argv = ["island-check", "--campaign", "c", "--node", "n", "--island", "i", "--parts", "p", "--run-id", "r"]
    if arg is not None:
        argv += ["--input-kind", arg]
    with pytest.raises(SystemExit) as e:
        compose.main(argv)
    err = capsys.readouterr().err
    assert e.value.code == 2
    # argparse's own words for THIS refusal (RED run 1: a bare exit 2 is also today's "unrecognized arguments")
    want = "argument --input-kind: invalid choice" if arg is not None else "required: --input-kind"
    assert want in " ".join(err.split()), err


def test_E5_compose_foreign_on_macos_prints_one_refused_line(tmp_path, monkeypatch, capsys):
    from telperion.missions import compose
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    monkeypatch.setattr(compose, "inspect", lambda *a, **k: (_ for _ in ()).throw(C.ConfineRefused("F-MAC")))
    monkeypatch.setattr(compose, "export_sha256", lambda *a, **k: (_ for _ in ()).throw(C.ConfineRefused("F-MAC")))
    b = tmp_path / "b"
    b.mkdir()
    rc = compose.main(["part", "--bundle", str(b), "--node", "n", "--part", "compose", "--slug", "s",
                       "--exports", "c", "--run-id", "r", "--kernel", "k", "--lean4export", "l",
                       "--out", str(tmp_path / "o.json"), "--input-kind", "foreign"])
    out = capsys.readouterr().out
    assert rc == 2 and sum(1 for ln in out.splitlines() if ln.startswith("compose: refused:")) == 1, out


# --------------------------------------------------------------------------------------------- F. who passes which
_NAMES = {"verify_campaign", "run_direct", "export_sha256", "inspect"}


def _calls():
    out = []
    for p in sorted(SRC.rglob("*.py")):
        rel = p.relative_to(SRC).as_posix()
        for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
            if isinstance(n, ast.Call):
                f = n.func
                name = f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else "")
                if name in _NAMES:
                    kw = next((ast.unparse(k.value) for k in n.keywords if k.arg == "input_kind"), None)
                    out.append((rel, n.lineno, name, kw))
    return out


def test_F1_the_cli_door_passes_foreign():
    got = [c for c in _calls() if c[0] == "cli.py" and c[2] == "verify_campaign"]
    assert got and all(c[3] == "InputKind.FOREIGN" for c in got), got


def test_F2_every_other_call_passes_the_callers_kind():
    bad = [c for c in _calls() if not (c[0] == "cli.py" and c[2] == "verify_campaign") and c[3] != "input_kind"]
    assert bad == [], bad


def test_F3_each_route_helper_reaches_the_door_itself():
    """The inventory's G-1 admits a ROUTED scope that calls a ROUTE_HELPERS member; each member's own body must then
    reach run_confined."""
    sys.path.insert(0, str(ROOT / "tests"))
    import test_tb1_spawn_inventory as T
    assert T.ROUTE_HELPERS == frozenset({("missions/foreign_build.py", "build_foreign"),        # bb: an exact set,
                                         ("missions/nanoda_direct.py", "_foreign_direct")})   # keyed by file
    for file, name in sorted(T.ROUTE_HELPERS):
        tree = ast.parse((SRC / file).read_text(encoding="utf-8"))
        fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)
        assert any(isinstance(n, ast.Attribute) and n.attr == "run_confined" or
                   isinstance(n, ast.Name) and n.id == "run_confined" for n in ast.walk(fn)), (file, name)


# ------------------------------------------ bb's src review (REVIEW_B2B_GREEN_AND_SRC_bb.md 6fe81c81), f-1 to f-3
def test_C12_each_module_is_read_once_and_built_from_the_bytes_parsed(tmp_path, monkeypatch, linux_fake):
    """f-1: module_order reads each module once; the build writes those same bytes into its scratch and never
    re-reads them."""
    fb = _fb()
    root = _campaign(tmp_path, monkeypatch)
    reads, real = [], fb._read_module
    monkeypatch.setattr(fb, "_read_module", lambda d, m: (reads.append(m), real(d, m))[1])
    built_src = {}

    def on_run(plan):
        src = Path(plan.argv[-1])
        built_src[src.relative_to(Path(plan.scratch) / "src").as_posix()] = src.read_bytes()
        _write_outputs(plan)
    linux_fake.on_run = on_run
    fb.build_foreign(root / "lean", "Statements", env_dir=root / "lean", build_dir=tmp_path / "build")
    assert sorted(reads) == sorted(set(reads)) == ["Statements", "Tb.A.B", "Tb.C"], reads
    for rel, data in built_src.items():
        assert data == (FIX / "lean" / rel).read_bytes(), rel


def test_C13_a_build_run_that_left_a_survivor_fails(tmp_path, monkeypatch, linux_fake):
    """f-2: an output is read back only from a run with no survivor."""
    fb = _fb()
    linux_fake.on_run = _write_outputs
    linux_fake.no_survivor = lambda plan: False
    root = _campaign(tmp_path, monkeypatch)
    with pytest.raises(fb.ForeignBuildFailed, match="a process survived"):
        fb.build_foreign(root / "lean", "Statements", env_dir=root / "lean", build_dir=tmp_path / "build")


def test_D7_an_export_run_that_left_a_survivor_fails(tmp_path, monkeypatch, linux_fake):
    """f-2: run_direct's export is read back only from a run with no survivor (the build's runs had none)."""
    from telperion.missions import nanoda_direct
    linux_fake.on_run = _write_outputs
    linux_fake.no_survivor = lambda plan: _binary(plan) != "export"
    camp, node, tools = _direct(tmp_path, monkeypatch)
    with pytest.raises(RuntimeError, match="a process survived"):
        nanoda_direct.run_direct(camp, node, tools=tools, input_kind=K.FOREIGN)
    assert not [p for p in linux_fake.plans if _binary(p) == "nanoda"]


def test_E6_export_sha256_foreign_fails_on_a_survivor(tmp_path, monkeypatch, linux_fake):
    """f-2: export_sha256 hashes the export only from a run with no survivor."""
    from telperion.missions import compose
    linux_fake.on_run = _write_outputs
    linux_fake.no_survivor = lambda plan: False
    b = _bundle(tmp_path, monkeypatch)
    with pytest.raises(RuntimeError, match="a process survived"):
        compose.export_sha256(b, "M", "c", str(tmp_path / "lean4export"), input_kind=K.FOREIGN)


def test_E7_export_sha256_own_has_a_deadline_over_the_whole_run(tmp_path, monkeypatch):
    """f-3: a child whose stdout never ends is killed at the deadline, and the call raises."""
    import threading
    from telperion import verify as V
    from telperion.missions import compose
    killed = threading.Event()

    class Out:
        def read(self, n):
            killed.wait(10)                            # blocks until the deadline's kill closes the stream
            return b""

    class P:
        pid = 987654321
        returncode = None

        def __init__(self, argv, **kw):
            self.stdout = Out()

        def wait(self, timeout=None):
            self.returncode = -9
            return -9
    monkeypatch.setattr(subprocess, "Popen", P)
    monkeypatch.setattr(compose, "_kill_group", lambda proc: killed.set())
    monkeypatch.setattr(V, "OWN_EXPORT_TIMEOUT", 0.2)
    with pytest.raises(RuntimeError, match="deadline"):
        compose.export_sha256(tmp_path, "M", "c", "l4e", input_kind=K.OWN)
    assert killed.is_set()
