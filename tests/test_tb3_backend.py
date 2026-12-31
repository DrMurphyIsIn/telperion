"""Track B, B-3 (B3_SHEET v0.4 with addenda 1 and 2; RED v0.3): the bubblewrap backend's logic, on this machine.

Nothing here runs bwrap, Lean or a plant. The argv builder is read as text; the landrun front's mapping, the
self-check gate, the survivor scan, the start-time-matched kill, the process headroom, the scratch watch and the
twins' environment run on fakes. The live rows are in test_tb3_controls, which runs only in the sandbox-controls job.
"""
from __future__ import annotations

import ast
import io
import json
import os
from pathlib import Path

import pytest

import telperion.confine_bwrap as B                      # the module B-3 adds
import telperion.confine_front as F
from telperion import confine as C

ROOT = Path(__file__).resolve().parents[1]
CONTROLS = ROOT / "tests" / "test_tb3_controls.py"


def _plan(tmp_path, argv=("lean", "x.lean"), env_extra=None):
    base = tmp_path / "roots"
    for d in ("toolchain", "env", "project", "sys1"):
        (base / d).mkdir(parents=True, exist_ok=True)
    scratch = tmp_path / "scratch"
    scratch.mkdir(exist_ok=True)
    roots = C.Roots(toolchain=C.Root("toolchain", base / "toolchain", base), env=C.Root("env", base / "env", base),
                    project=C.Root("project", base / "project", base), system=(C.Root("sys1", base / "sys1", base),))
    env = {"PATH": "/t/bin:/usr/bin:/bin", "HOME": str(scratch), "LANG": "C.UTF-8", "TZ": "UTC", **(env_extra or {})}
    return C.Plan(argv=tuple(argv), roots=roots, scratch=scratch, env=env, timeout=10.0,
                  limits=C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))


# ---------------------------------------------------------------- the argv builder (y-3), as text
def test_argv_fixed_order(tmp_path):
    a = B.build_argv(_plan(tmp_path))
    head = ["--die-with-parent", "--new-session", "--unshare-net", "--unshare-pid", "--unshare-ipc", "--unshare-uts",
            "--unshare-cgroup-try", "--cap-drop", "ALL", "--clearenv"]
    assert a[0] == str(C.BWRAP) and a[1:1 + len(head)] == head, a


def test_argv_unshares_five_and_never_share_net(tmp_path):
    a = B.build_argv(_plan(tmp_path))
    for f in ("--unshare-net", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--unshare-cgroup-try"):
        assert a.count(f) == 1, f
    assert "--share-net" not in a and "--unshare-all" not in a


def test_argv_cap_drop_all(tmp_path):
    a = B.build_argv(_plan(tmp_path))
    i = a.index("--cap-drop")
    assert a[i + 1] == "ALL" and a.count("--cap-drop") == 1


def test_argv_clearenv_then_sorted_setenv(tmp_path):
    a = B.build_argv(_plan(tmp_path, env_extra={"LEAN_PATH": "/x"}))
    i = a.index("--clearenv")
    sets = []
    j = i + 1
    while a[j] == "--setenv":
        sets.append(a[j + 1])
        j += 3
    assert sets == sorted(["HOME", "LANG", "LEAN_PATH", "PATH", "TZ"]), sets


def test_argv_ro_bind_each_root_sorted_and_scratch_bind(tmp_path):
    p = _plan(tmp_path)
    a = B.build_argv(p)
    ro = [a[k + 1] for k, x in enumerate(a) if x == "--ro-bind"]
    assert ro == [str(r.path.resolve()) for r in sorted(p.roots.all(), key=lambda r: r.name)], ro
    binds = [a[k + 1] for k, x in enumerate(a) if x == "--bind"]
    assert binds == [str(p.scratch.resolve())], binds
    assert "--size" not in a                                            # addendum 1: the watch branch


def test_argv_double_dash_then_argv_unchanged(tmp_path):
    a = B.build_argv(_plan(tmp_path, argv=("lake", "--", "-x", "--weird")))
    k = a.index("--chdir")
    assert a[k + 2] == "--" and a[k + 3:] == ["lake", "--", "-x", "--weird"], a


# ---------------------------------------------------------------- the landrun-compatible front
@pytest.mark.parametrize("flag,key", [("--ro", "ro"), ("--rox", "ro"), ("--rw", "rw"), ("--rwx", "rw"),
                                      ("--env", "env")], ids=["--ro", "--rox", "--rw", "--rwx", "--env"])
def test_front_maps_flag(flag, key):
    val = "LEAN_PATH=/a" if flag == "--env" else "/some/dir"
    got = F.landrun_to_door([flag, val, "--", "lake", "build"])
    want = {"LEAN_PATH": "/a"} if key == "env" else [val]
    assert got[key] == want, got


def test_front_preserves_double_dash():
    got = F.landrun_to_door(["--ro", "/a", "--", "lean", "--", "--x"])
    assert got["argv"] == ["lean", "--", "--x"], got


# ---------------------------------------------------------------- v-6, v-5, y-1: the control file's own order
class _FailingFake:
    def __init__(self):
        self.ran = 0

    def self_check(self):
        return ["2 lean start"]

    def run(self, plan):
        self.ran += 1


def test_v6_failed_self_check_stops_before_any_plant():
    from test_tb3_controls import gated_plants
    calls = []
    with pytest.raises(C.ConfineRefused) as e:
        gated_plants(_FailingFake(), lambda entry: calls.append(entry))
    assert e.value.code == "F-SELFCHECK" and calls == []


def _functions_reading(src: str, name: str) -> list[str]:
    tree = ast.parse(src)
    out = []
    for fn in ast.walk(tree):
        if isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if any(isinstance(n, ast.Constant) and n.value == name for n in ast.walk(fn)):
                out.append(fn.name)
    return out


def test_v5_required_setting_is_read_once_and_only_selects_or_fails():
    """a-1 / v-5: TB3_CONTROLS_REQUIRED is read in one helper, whose only outcomes are skip, fail or go on."""
    src = CONTROLS.read_text(encoding="utf-8")
    assert _functions_reading(src, "TB3_CONTROLS_REQUIRED") == ["_require"]
    fn = next(f for f in ast.walk(ast.parse(src)) if isinstance(f, ast.FunctionDef) and f.name == "_require")
    calls = {ast.unparse(n.func) for n in ast.walk(fn) if isinstance(n, ast.Call)}
    assert calls <= {"pytest.skip", "pytest.fail", "os.environ.get", "platform.system", "C.BWRAP.exists"}, calls
    for p in (ROOT / "src").rglob("*.py"):
        assert "TB3_CONTROLS_REQUIRED" not in p.read_text(encoding="utf-8"), p


def test_y1_twin_runner_has_one_caller():
    src = CONTROLS.read_text(encoding="utf-8")
    tree = ast.parse(src)
    callers = sorted({fn.name for fn in ast.walk(tree) if isinstance(fn, ast.FunctionDef)
                      for n in ast.walk(fn)
                      if isinstance(n, ast.Call) and getattr(n.func, "id", None) == "_twin_run"})
    assert callers == ["test_twin"], callers


# ---------------------------------------------------------------- y-3, y-2, z-1, y-5, y-4, Q-4, a-2
def test_y3_nproc_headroom():
    assert B.nproc_limit(uid_count=37, processes=64) == 101
    assert B.nproc_limit(uid_count=0, processes=64) == 64


def test_y2_pidns_scan_on_a_fake_proc(tmp_path):
    proc = tmp_path / "proc"
    for pid in ("10", "11", "12"):
        (proc / pid / "ns").mkdir(parents=True)
    (proc / "10" / "ns" / "pid").write_text("")
    os.link(proc / "10" / "ns" / "pid", proc / "11" / "ns" / "pid")       # 11 shares 10's namespace inode
    (proc / "12" / "ns" / "pid").write_text("")
    ino = (proc / "10" / "ns" / "pid").stat().st_ino
    assert B.pidns_holders(ino, proc) == [10, 11]
    assert B.pidns_holders((proc / "12" / "ns" / "pid").stat().st_ino, proc) == [12]


def test_z1_kill_only_after_start_time_matches(tmp_path):
    proc = tmp_path / "proc"
    (proc / "7").mkdir(parents=True)
    fields = ["S"] + ["0"] * 18 + ["4242"]                                # field 3 onward; field 22 is the start time
    (proc / "7" / "stat").write_text("7 (lean worker) " + " ".join(fields) + "\n")
    killed = []
    assert B.start_time(7, proc) == 4242
    assert B.kill_if_same(7, 4243, proc, kill=lambda pid, sig: killed.append(pid)) is False and killed == []
    assert B.kill_if_same(7, 4242, proc, kill=lambda pid, sig: killed.append(pid)) is True and killed == [7]


def test_y5_watch_ends_past_scratch_and_bounds_overshoot():
    mib = 1024 * 1024
    assert B.watch_should_end(256 * mib, scratch_mb=256) is False
    assert B.watch_should_end(256 * mib + 1, scratch_mb=256) is True
    assert B.overshoot_bound_mb(scratch_mb=256, file_mb=64) == 256 + 64 + 64
    assert B.WATCH_INTERVAL_S == 0.25


def test_y4_what_set_is_fixed_and_pathless():
    assert C.WHAT_SET == frozenset({"the bubblewrap package is not installed", "none for this platform"})
    assert not any("/" in w or "{" in w for w in C.WHAT_SET)


def test_q4_backend_for_linux_is_none_with_absent_bwrap(monkeypatch, tmp_path):
    monkeypatch.setattr(C, "BWRAP", tmp_path / "absent-bwrap")
    assert C._backend_for("Linux") is None
    assert C._backend_for("FreeBSD") is None


def test_c1_placeholders_resolve_inside_the_control_folder(tmp_path):
    """c-1: @SENTINEL@ and @ROOT_FILE@ resolve only to fresh paths in the control's own temp folder."""
    from test_tb3_controls import _stage

    class _L:
        port = 1
    base = tmp_path / "control"
    work = base / "scratch"
    work.mkdir(parents=True)
    entry = {"files": {"a.txt": "@SENTINEL@\n@ROOT_FILE@\n"}}
    _stage(entry, work, _L(), base / "outside" / "planted.txt")
    got = [Path(x) for x in (work / "a.txt").read_text().split()]
    assert len(got) == 2 and all(p.resolve().is_relative_to(base.resolve()) for p in got), got
    assert not any(p.exists() for p in got)                       # fresh: the control makes them


def test_twin_env_is_built_from_nothing(monkeypatch):
    """a-2: a twin's environment is the Plan's names plus the act's planted variable, never the job's."""
    monkeypatch.setenv("GITHUB_TOKEN", "not-a-real-token")
    monkeypatch.setenv("ACTIONS_RUNTIME_TOKEN", "not-a-real-token")
    names = {"HOME": "/t/h", "LANG": "C.UTF-8", "PATH": "/t/bin:/usr/bin:/bin", "TZ": "UTC"}
    env = B.clean_env(names, {"TB3_PLANTED": "marker-value"})
    assert env == {**names, "TB3_PLANTED": "marker-value"}
    assert not any("TOKEN" in k.upper() or "SECRET" in k.upper() for k in env)


# ---------------------------------------------------------------- addendum 3 (i), m-1: symlink roots
def _link_plan(tmp_path, target):
    real = tmp_path / "usr"
    (real / "bin").mkdir(parents=True)
    link = tmp_path / "bin"
    link.symlink_to(target)
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    roots = C.Roots(toolchain=C.Root("toolchain", real, tmp_path), env=C.Root("env", real, tmp_path),
                    project=C.Root("project", real, tmp_path), system=(C.Root("bin", link, tmp_path),))
    plan = C.Plan(argv=("lean",), roots=roots, scratch=scratch, env={"PATH": "/usr/bin"}, timeout=10.0,
                  limits=C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))
    return plan, link


def test_m1_symlink_root_becomes_the_same_symlink_inside(tmp_path):
    plan, link = _link_plan(tmp_path, "usr/bin")
    a = B.build_argv(plan)
    k = a.index("--symlink")
    assert a.count("--symlink") == 1 and a[k + 1:k + 3] == ["usr/bin", str(link)], a
    last_ro = max(i for i, x in enumerate(a) if x == "--ro-bind")
    assert last_ro < k < a.index("--bind"), a


def test_m1_symlink_root_outside_every_bound_root_is_refused(tmp_path):
    (tmp_path / "elsewhere").mkdir()
    plan, _ = _link_plan(tmp_path, str(tmp_path / "elsewhere"))
    with pytest.raises(C.ConfineRefused) as e:
        B.build_argv(plan)
    assert e.value.code == "F-ROOT" and "symlink to outside every bound root" in str(e.value)


# ---------------------------------------------------------------- addendum 4 (iv) and (vi)
def test_a4_tmpfs_comes_before_every_bind(tmp_path):
    """(iv): bwrap mounts in command-line order, so a later tmpfs on /tmp would hide a bind under /tmp."""
    a = B.build_argv(_plan(tmp_path))
    t = a.index("--tmpfs")
    assert a.count("--tmpfs") == 1 and a[t + 1] == "/tmp", a
    binds = [i for i, x in enumerate(a) if x in ("--ro-bind", "--bind", "--symlink")]
    assert binds and t < min(binds), a


def test_a4_nproc_counts_tasks_not_processes(tmp_path):
    """(vi): RLIMIT_NPROC counts every task of the uid, so the count read before the spawn sums each process's
    threads. A fake /proc: uid 1000 holds 2 processes with 3 and 5 tasks; uid 0 holds one with 7."""
    for pid, uid, tasks in ((10, 1000, 3), (11, 1000, 5), (12, 0, 7)):
        d = tmp_path / str(pid)
        (d / "task").mkdir(parents=True)
        for k in range(tasks):
            (d / "task" / str(pid * 100 + k)).mkdir()
        (d / "status").write_text(f"Name:\tx\nUid:\t{uid}\t{uid}\t{uid}\t{uid}\n")
    assert B._uid_task_count(1000, tmp_path) == 8
    assert B._uid_task_count(0, tmp_path) == 7


# ---------------------------------------------------------------- addendum 5, e-3
def test_e3_build_argv_refuses_a_root_and_the_scratch_that_overlap(tmp_path):
    """e-3: the backend's own rule, whoever builds the Plan: no root inside the scratch, no scratch inside a root."""
    p = _plan(tmp_path)
    inner = p.scratch / "inner"
    inner.mkdir()
    sys_inner = (C.Root("sys1", inner, tmp_path),)
    with pytest.raises(C.ConfineRefused) as e:
        B.build_argv(C.Plan(argv=p.argv, roots=C.Roots(p.roots.toolchain, p.roots.env, p.roots.project, sys_inner),
                            scratch=p.scratch, env=p.env, timeout=p.timeout, limits=p.limits))
    assert e.value.code == "F-ROOT" and "lies inside the scratch" in str(e.value)
    under = p.roots.env.path / "scratch"
    under.mkdir()
    with pytest.raises(C.ConfineRefused) as e:
        B.build_argv(C.Plan(argv=p.argv, roots=p.roots, scratch=under, env=p.env, timeout=p.timeout, limits=p.limits))
    assert e.value.code == "F-ROOT" and "lies inside the read-only root env" in str(e.value)


# ---------------------------------------------------------------- addendum 6, o-2
def test_o2_the_two_probe_texts_go_only_to_python3(tmp_path, monkeypatch):
    """o-2 (bb 270d6649): self-check rows 4 and 7 hand their Python text to `/usr/bin/python3 -I -c` and to nothing
    else: no Lean, lake or elan command is given it. On a fake _probe: nothing is started."""
    seen = []

    def fake(self, argv, *a, **k):
        seen.append(list(argv))
        return C.ConfinedResult(exit=1, stdout="", stderr="", ended_by=None, no_survivor=True)
    monkeypatch.setattr(B.BwrapBackend, "_probe", fake)
    b = B.BwrapBackend()
    for row, name in ((b._row_net, "4"), (b._row_credentials, "7")):
        (tmp_path / name).mkdir()
        assert row(tmp_path / name) is False                     # the fake ran nothing, so no ran-marker
    assert len(seen) == 2, seen
    for argv in seen:
        assert argv[:3] == ["/usr/bin/python3", "-I", "-c"] and len(argv) == 4, argv[:3]
        assert not any(Path(x).name in ("lean", "lake", "elan") for x in argv[:3])


# ---------------------------------------------------------------- addendum 7 (bb 026eacc4, S-5b)
def test_s5b_spawn_reports_a_survivor_that_holds_the_namespace(tmp_path, monkeypatch):
    """S-5b: _spawn's own result logic, on a fake process and a fake /proc. At the spawn the child (4242) is read for
    its pid-namespace inode; after the run the child is gone (f-1) and one other process (4243) still holds that
    inode, so the scan gives [4243] and the result must read no_survivor False. Nothing is started, and nothing is
    removed: the after-run /proc is a second fake folder without 4242."""
    proc, after = tmp_path / "proc", tmp_path / "proc_after"
    (proc / "4242" / "ns").mkdir(parents=True)
    (proc / "4242" / "ns" / "pid").write_text("")
    (after / "4243" / "ns").mkdir(parents=True)
    os.link(proc / "4242" / "ns" / "pid", after / "4243" / "ns" / "pid")    # 4243 holds 4242's namespace inode
    real_stat, real_holders, scans = os.stat, B.pidns_holders, []

    class _Proc:                                                           # a fake bwrap: writes its info, ends 0
        def __init__(self, argv, **kw):
            os.write(kw["pass_fds"][0], json.dumps({"child-pid": 4242}).encode())
            self.pid, self.stdout, self.stderr = 4242, io.BytesIO(b""), io.BytesIO(b"")

        def poll(self):
            return 0

        def wait(self):
            return 0

    def fake_stat(path, *a, **k):                                          # /proc/<pid>/... read from the fake
        s = str(path)
        return real_stat(str(proc) + s[len("/proc"):] if s.startswith("/proc/") else path, *a, **k)

    monkeypatch.setattr(B.subprocess, "Popen", _Proc)
    monkeypatch.setattr(B.os, "stat", fake_stat)
    monkeypatch.setattr(B, "pidns_holders", lambda inode, proc_root=None: scans.append(real_holders(inode, after))
                        or scans[-1])
    r = B.BwrapBackend()._spawn(["bwrap", "--chdir", str(tmp_path), "--", "true"], tmp_path, 5.0,
                                C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))
    assert scans == [[4243]], scans                                       # f-1: the survivor only, not the child
    assert r.exit == 0 and r.no_survivor is False, r


# ---------------------------------------------------------------- addendum 8 (q-2, d-1, d-2, q-3), on fakes
def _fake_probe(results):
    """A fake BwrapBackend._probe: picks a result by the argv's program and, for lean, by memory_mb."""
    def probe(self, argv, scratch, *a, **kw):
        prog = Path(argv[0]).name
        key = f"{prog}@{kw.get('memory_mb', 16384)}" if prog == "lean" else prog
        exit_, out, err = results[key](scratch) if callable(results[key]) else results[key]
        return C.ConfinedResult(exit=exit_, stdout=out, stderr=err, ended_by=None, no_survivor=True)
    return probe


def test_a8_q2_every_row_prints_rc_and_bounded_masked_stderr(tmp_path, monkeypatch, capsys):
    """q-2: rows 1 to 6 print the probe's rc and its stderr, masked ([selfcheck] for the self-check's own folder)
    and cut to EVIDENCE_MAX; row 7 prints its rc and counts only, no stream. On fakes: nothing is started."""
    (tmp_path / "bwrap").write_text("")
    monkeypatch.setattr(C, "BWRAP", tmp_path / "bwrap")
    monkeypatch.setattr(B.BwrapBackend, "_spawn", lambda self, argv, scratch, *a, **k: C.ConfinedResult(
        exit=0, stdout="bubblewrap 0.9.0\n", stderr=f"note in {scratch}/x", ended_by=None, no_survivor=True))
    long_err = lambda s: (1, "", f"refused at {s}/y " + "z" * 1000)
    monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({
        "lean@4096": long_err, "lean@16384": (0, "Lean (version 4.35.0)\n", ""),
        "sh": (2, "", "sh: cannot create"), "python3": (1, "0 0 0 0\n", "Traceback"),
        "env": (0, "PATH=/a\nHOME=/h\nLANG=C.UTF-8\nTZ=UTC\n", "")}))
    failed = B.BwrapBackend().self_check()
    out = capsys.readouterr().out
    lines = {ln.split(" evidence", 1)[0]: ln for ln in out.splitlines() if " evidence" in ln}
    assert sorted(lines) == ["row 1", "row 2", "row 3", "row 4", "row 5", "row 6", "row 7"], sorted(lines)
    for n in ("row 1", "row 2", "row 3", "row 4", "row 5", "row 6"):
        assert "rc=" in lines[n] and "stderr=" in lines[n], lines[n]
    assert "stderr=" not in lines["row 7"] and "counts=['0', '0', '0', '0']" in lines["row 7"], lines["row 7"]
    assert str(tmp_path) not in out and "[selfcheck]" in lines["row 1"] and "[selfcheck]" in lines["row 2"]
    assert "z" * (B.EVIDENCE_MAX + 1) not in out                     # bounded
    assert "2 lean start" in failed and "6 environment" not in failed, failed


def test_a8_d1_row2_diagnostic_is_printed_and_never_decides(tmp_path, monkeypatch, capsys):
    """d-1: row 2 is decided by its memory_mb 4096 run alone; the 16384 run is printed beside it, either way."""
    tok = "Lean (version 4.35.0)\n"
    for gate, diag, want in (((1, "", "e"), (0, tok, ""), False), ((0, tok, ""), (1, "", "e"), True)):
        monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({"lean@4096": gate, "lean@16384": diag}))
        assert B.BwrapBackend()._row_lean(tmp_path) is want
        out = capsys.readouterr().out
        assert f"row 2 evidence (memory_mb 4096, the gate): rc={gate[0]}" in out, out
        assert f"row 2 diagnostic (memory_mb 16384, printed only): rc={diag[0]}" in out, out


def test_a8_d2_row6_prints_sorted_names_never_values(tmp_path, monkeypatch, capsys):
    """d-2: row 6 prints the sorted NAMES inside and never a value; its rule (exactly the Plan's names) is unchanged,
    so a fifth name fails it."""
    monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe(
        {"env": (0, "TZ=UTC\nPWD=/s/valueA\nPATH=/valueB\nHOME=/h\nLANG=C.UTF-8\n", "")}))
    assert B.BwrapBackend()._row_env(tmp_path) is False
    out = capsys.readouterr().out
    assert "names=['HOME', 'LANG', 'PATH', 'PWD', 'TZ']" in out, out
    assert "valueA" not in out and "valueB" not in out, out


def test_a8_q3_cleanup_ends_a_later_grandchild_on_a_fake_proc(tmp_path):
    """q-3: end_marker_holders ends every holder, start-time matched, rescanning to none: the shell (100) is ended,
    and its grandchild (101), which appears only after the first scan, is found by the rescan and ended too. A holder
    that does not end is left after the bound, so after_kill would read it."""
    from test_tb3_controls import end_marker_holders                    # n-1: it sits beside the twin runner
    proc = tmp_path / "proc"

    def mk(pid, start):
        d = proc / str(pid)
        d.mkdir(parents=True, exist_ok=True)
        (d / "environ").write_bytes(b"TB3_RAN=1\0")
        (d / "stat").write_text(f"{pid} (sh) " + " ".join(["S"] + ["0"] * 18 + [str(start)]) + "\n")
    killed = []

    def kill(pid, sig):
        killed.append(pid)
        (proc / str(pid) / "environ").write_bytes(b"")                 # ended: it no longer holds the marker
        if pid == 100:
            mk(101, 700)                                               # its grandchild, started after the scan
    mk(100, 500)
    assert end_marker_holders("TB3_RAN", proc, kill=kill, rounds=5, pause=0) == []
    assert killed == [100, 101], killed
    mk(200, 900)
    left = end_marker_holders("TB3_RAN", proc, kill=lambda pid, sig: None, rounds=3, pause=0)
    assert left == [(200, 900)], left
