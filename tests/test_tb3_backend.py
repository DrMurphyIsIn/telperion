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
import select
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

    def self_check(self, toolchain=None, elaborate_mb=None):          # addendum 10 (k-1), 12 (2)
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
    monkeypatch.setattr(B, "RESCAN_T", 0.0)                                # addendum 9 (p-2): no wait on the fake
    monkeypatch.setattr(B, "pidns_holders", lambda inode, proc_root=None: scans.append(real_holders(inode, after))
                        or scans[-1])
    r = B.BwrapBackend()._spawn(["bwrap", "--chdir", str(tmp_path), "--", "true"], tmp_path, 5.0,
                                C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))
    assert scans == [[4243]] * B.RESCAN_N, scans          # f-1: the survivor only; addendum 9: each bounded re-scan
    assert r.exit == 0 and r.no_survivor is False, r


# ---------------------------------------------------------------- addendum 8 (q-2, d-1, d-2, q-3), on fakes
def _fake_probe(results):
    """A fake BwrapBackend._probe: picks a result by the argv's program and, for lean, by memory_mb; row 6's python3
    probe (addendum 9, r-3) is told from rows 4 and 7 by its PWD line."""
    def probe(self, argv, scratch, *a, **kw):
        prog = Path(argv[0]).name
        key = f"{prog}@{kw.get('memory_mb', 16384)}" if prog == "lean" else prog
        key = "python3:env" if prog == "python3" and "'PWD=" in argv[-1] else key
        exit_, out, err = results[key](scratch) if callable(results[key]) else results[key]
        return C.ConfinedResult(exit=exit_, stdout=out, stderr=err, ended_by=None, no_survivor=True)
    return probe


def test_a8_q2_every_row_prints_rc_and_bounded_masked_stderr(tmp_path, monkeypatch, capsys):
    """q-2: rows 1 to 6 print the probe's rc and its stderr, masked ([selfcheck] for the self-check's own folder)
    and cut to EVIDENCE_MAX; row 7 prints its rc and counts only, no stream. On fakes: nothing is started."""
    monkeypatch.setattr(B.Path, "home", classmethod(lambda cls: tmp_path / "home"))   # note v: no host ~/.elan
    (tmp_path / "bwrap").write_text("")
    monkeypatch.setattr(C, "BWRAP", tmp_path / "bwrap")
    monkeypatch.setattr(B.BwrapBackend, "_spawn", lambda self, argv, scratch, *a, **k: C.ConfinedResult(
        exit=0, stdout="bubblewrap 0.9.0\n", stderr=f"note in {scratch}/x", ended_by=None, no_survivor=True))
    long_err = lambda s: (1, "", f"refused at {s}/y " + "z" * 1000)
    monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({
        "lean@4096": long_err, "lean@16384": (0, "Lean (version 4.35.0)\n", ""),
        "sh": (2, "", "sh: cannot create"), "python3": (1, "0 0 0 0\n", "Traceback"),
        "python3:env": (0, "N:HOME\nN:LANG\nN:PATH\nN:TZ\nPWD=absent\n", "")}))      # addendum 9 (r-3)
    failed = B.BwrapBackend().self_check(toolchain=tmp_path / "tc")   # addendum 10 (k-1)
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
    """d-1: row 2's gate is its memory_mb 4096 run; the 16384 run is printed beside it, either way. Addendum 12:
    the row also needs its elaboration at the given limit, here faked to pass."""
    monkeypatch.setattr(B.Path, "home", classmethod(lambda cls: tmp_path / "home"))   # note v: no host ~/.elan
    tok = "Lean (version 4.35.0)\n"
    for gate, diag, want in (((1, "", "e"), (0, tok, ""), False), ((0, tok, ""), (1, "", "e"), True)):
        elab = lambda s: ((s.resolve() / "elab_ran").write_text("r"), (0, "", ""))[1]   # addendum 12 (2)
        monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({"lean@4096": gate, "lean@16384": diag,
                                                                   "lean@12288": elab}))
        assert B.BwrapBackend()._row_lean(tmp_path, tmp_path / "tc", 12288) is want   # addendum 10 (k-1), 12
        out = capsys.readouterr().out
        assert f"row 2 evidence (memory_mb 4096, the gate): rc={gate[0]}" in out, out
        assert f"row 2 diagnostic (memory_mb 16384, printed only): rc={diag[0]}" in out, out


def test_a8_d2_row6_prints_sorted_names_never_values(tmp_path, monkeypatch, capsys):
    """d-2: row 6 prints the sorted NAMES inside and never a value. Addendum 9 (r-3): PWD passes only when the probe
    inside reads it equal to the scratch, so a PWD read as other fails the row."""
    monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe(
        {"python3:env": (0, "N:HOME\nN:LANG\nN:PATH\nN:PWD\nN:TZ\nPWD=other\n", "")}))
    assert B.BwrapBackend()._row_env(tmp_path) is False
    out = capsys.readouterr().out
    assert "names=['HOME', 'LANG', 'PATH', 'PWD', 'TZ']" in out and "pwd=PWD=other" in out, out
    assert str(tmp_path) not in out, out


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


# ---------------------------------------------------------------- addendum 9 (r-1, r-2, r-3), on fakes
def _elf(interp: bytes | None) -> bytes:
    """A minimal 64-bit little-endian ELF image: one PT_INTERP program header naming `interp`, or none."""
    head = bytearray(64)
    head[0:4], head[4], head[5], head[6] = b"\x7fELF", 2, 1, 1
    head[0x20:0x28] = (64).to_bytes(8, "little")                          # e_phoff
    head[0x36:0x38] = (56).to_bytes(2, "little")                          # e_phentsize
    head[0x38:0x3A] = (1 if interp else 0).to_bytes(2, "little")          # e_phnum
    if not interp:
        return bytes(head)
    ph = bytearray(56)
    ph[0:4] = (3).to_bytes(4, "little")                                   # PT_INTERP
    ph[8:16] = (120).to_bytes(8, "little")                                # p_offset
    ph[32:40] = (len(interp) + 1).to_bytes(8, "little")                   # p_filesz
    return bytes(head) + bytes(ph) + interp + b"\0"


def test_a9_r1_elf_interpreter_is_read_from_the_header(tmp_path):
    """r-1: the interpreter comes from the header bytes; a non-ELF file and an ELF with no PT_INTERP give None."""
    for name, data, want in (("a", _elf(b"/lib64/ld-linux-x86-64.so.2"), "/lib64/ld-linux-x86-64.so.2"),
                             ("b", _elf(None), None), ("c", b"#!/bin/sh\necho x\n", None)):
        (tmp_path / name).write_bytes(data)
        assert B.elf_interpreter(tmp_path / name) == want, name


def test_a9_r1_row2_execs_the_resolved_path_and_prints_its_facts(tmp_path, monkeypatch, capsys):
    """r-1: with a link on the toolchain's path (here the home's .elan), row 2 execs the RESOLVED bin/lean, the path
    build_argv binds, and prints tc_resolved_equal, lean_is_link, the interpreter and interp_bound."""
    home, real = tmp_path / "home", tmp_path / "real_elan"
    name = B.policy.PINNED_TOOLCHAIN.replace("/", "--").replace(":", "---")
    (real / "toolchains" / name / "bin").mkdir(parents=True)
    (real / "toolchains" / name / "bin" / "lean").write_bytes(_elf(b"/lib64/ld-linux-x86-64.so.2"))
    home.mkdir()
    (home / ".elan").symlink_to(real)
    monkeypatch.setattr(B.Path, "home", classmethod(lambda cls: home))
    seen = []

    def probe(self, argv, scratch, *a, **kw):
        seen.append((list(argv), kw.get("ro")))
        return C.ConfinedResult(exit=1, stdout="", stderr="e", ended_by=None, no_survivor=True)
    monkeypatch.setattr(B.BwrapBackend, "_probe", probe)
    (tmp_path / "s").mkdir()
    assert B.BwrapBackend()._row_lean(tmp_path / "s", home / ".elan" / "toolchains" / name) is False   # a-10 k-1
    want = str((real / "toolchains" / name / "bin" / "lean").resolve())
    assert [a[0][0] for a in seen] == [want, want], seen                  # the gate and the diagnostic
    assert all(a[1] == ((real / "toolchains" / name).resolve(),) for a in seen), seen
    out = capsys.readouterr().out
    assert "tc_resolved_equal=False" in out and "lean_is_link=False" in out, out
    assert "interp='/lib64/ld-linux-x86-64.so.2'" in out, out
    assert "interp_bound=True" in out or "interp_bound=False" in out, out


class _InfoProc:
    """A fake bwrap Popen for addendum 9: writes `info` to the --info-fd (or nothing), keeps its own reader of the
    --block-fd, and ends 0 at once."""
    def __init__(self, argv, **kw):
        self.argv, self.pid = list(argv), 4242
        self.block = os.dup(int(argv[argv.index("--block-fd") + 1])) if "--block-fd" in argv else None
        if type(self).info is not None:
            os.write(kw["pass_fds"][0], json.dumps(type(self).info).encode())
        self.stdout, self.stderr = io.BytesIO(b""), io.BytesIO(b"")
        type(self).made.append(self)

    def poll(self):
        return 0

    def wait(self):
        return 0


def _fake_ns(tmp_path, monkeypatch):
    proc = tmp_path / "proc"
    (proc / "4242" / "ns").mkdir(parents=True)
    (proc / "4242" / "ns" / "pid").write_text("")
    real_stat = os.stat

    def fake_stat(path, *a, **k):
        s = str(path)
        return real_stat(str(proc) + s[len("/proc"):] if s.startswith("/proc/") else path, *a, **k)
    monkeypatch.setattr(B.os, "stat", fake_stat)
    return proc


def test_a9_r2_block_fd_holds_the_command_until_the_inode_is_read(tmp_path, monkeypatch):
    """r-2: _spawn passes --info-fd then --block-fd before --chdir, and lets the command go (one byte on the block
    pipe) only after it has read the namespace inode: the pipe is still empty when the inode is read."""
    _fake_ns(tmp_path, monkeypatch)
    proc_cls = type("P", (_InfoProc,), {"info": {"child-pid": 4242}, "made": []})
    held = []
    real_stat = B.os.stat

    def stat_then_look(path, *a, **k):
        if str(path).startswith("/proc/") and proc_cls.made:
            held.append(not select.select([proc_cls.made[0].block], [], [], 0)[0])
        return real_stat(path, *a, **k)
    monkeypatch.setattr(B.subprocess, "Popen", proc_cls)
    monkeypatch.setattr(B.os, "stat", stat_then_look)
    monkeypatch.setattr(B, "pidns_holders", lambda inode, proc_root=None: [])
    b = B.BwrapBackend()
    r = b._spawn(["bwrap", "--chdir", str(tmp_path), "--", "true"], tmp_path, 5.0,
                 C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))
    argv = proc_cls.made[0].argv
    assert argv.index("--info-fd") < argv.index("--block-fd") < argv.index("--chdir"), argv
    assert held == [True], held                                           # nothing written before the inode read
    assert os.read(proc_cls.made[0].block, 1) == b"g"                     # and the command let go after it
    assert b.last_inode_read is True and r.no_survivor is True, r


def test_a9_r2_rescan_is_bounded_on_a_fake_proc(tmp_path, monkeypatch):
    """p-2: the after-run scan repeats, up to RESCAN_N times: a holder that leaves within the bound reads
    no_survivor True; one still there after the last scan reads False."""
    _fake_ns(tmp_path, monkeypatch)
    with_h, without = tmp_path / "with", tmp_path / "without"
    (with_h / "4243" / "ns").mkdir(parents=True)
    os.link(tmp_path / "proc" / "4242" / "ns" / "pid", with_h / "4243" / "ns" / "pid")
    without.mkdir()
    real_holders = B.pidns_holders
    monkeypatch.setattr(B, "RESCAN_T", 0.0)
    for roots, want in (([with_h, with_h, without], True), ([with_h] * B.RESCAN_N, False)):
        calls = []
        monkeypatch.setattr(B, "pidns_holders", lambda inode, proc_root=None, rs=roots, c=calls: c.append(1) or
                            real_holders(inode, rs[min(len(c), len(rs)) - 1]))
        fake = type("P", (_InfoProc,), {"info": {"child-pid": 4242}, "made": []})
        monkeypatch.setattr(B.subprocess, "Popen", fake)
        r = B.BwrapBackend()._spawn(["bwrap", "--chdir", str(tmp_path), "--", "true"], tmp_path, 5.0,
                                    C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))
        assert r.no_survivor is want and len(calls) == len(roots), (want, len(calls))


def test_a9_r2_an_unread_inode_stays_a_survivor_and_row5_prints_it(tmp_path, monkeypatch, capsys):
    """r-2: with no --info-fd answer, the inode is unread, so _spawn reads no_survivor False and inode_read False
    (fail-safe); and row 5 prints inode_read=False. On fakes only: _spawn with a fixed argv, then _row_survivor with
    a fake _probe (bb 3ce584d4)."""
    monkeypatch.setattr(B.subprocess, "Popen", type("P", (_InfoProc,), {"info": None, "made": []}))
    b = B.BwrapBackend()
    r = b._spawn(["bwrap", "--chdir", str(tmp_path), "--", "true"], tmp_path, 5.0,
                 C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256))
    assert r.no_survivor is False and b.last_inode_read is False, r

    def probe(self, argv, scratch, *a, **kw):
        self.last_inode_read = False
        (scratch.resolve() / "ran").write_text("r")
        return C.ConfinedResult(exit=0, stdout="", stderr="", ended_by=None, no_survivor=False)
    monkeypatch.setattr(B.BwrapBackend, "_probe", probe)
    (tmp_path / "5").mkdir()
    assert B.BwrapBackend()._row_survivor(tmp_path / "5") is False
    out = capsys.readouterr().out
    assert "no_survivor=False" in out and "inode_read=False" in out, out


def test_a9_r3_row6_admits_pwd_only_when_it_is_the_scratch(tmp_path, monkeypatch, capsys):
    """r-3 (bb's p-3): the Plan's four names pass; with PWD a fifth, only when the probe inside reads it equal to the
    scratch; PWD read as other, or any other fifth name, fails. The scratch path is in the probe's text and never in
    the printed line."""
    four = "N:HOME\nN:LANG\nN:PATH\nN:TZ\n"
    seen = []
    w1_err = f'Traceback (most recent call last):\n  File "<string>", line 1\nOSError: {tmp_path.resolve()}/x\n'
    for exit_, out_text, err, want in ((0, four + "PWD=absent\n", "", True),
                                       (0, four + "N:PWD\nPWD=scratch\n", "", True),
                                       (0, four + "N:PWD\nPWD=other\n", "", False),
                                       (0, four + "N:FOO\nPWD=absent\n", "", False),
                                       (1, four + "PWD=absent\n", w1_err, False)):    # w-1: a failing probe
        def probe(self, argv, scratch, *a, _o=out_text, _e=err, _x=exit_, **kw):
            seen.append(argv[-1])
            return C.ConfinedResult(exit=_x, stdout=_o, stderr=_e, ended_by=None, no_survivor=True)
        monkeypatch.setattr(B.BwrapBackend, "_probe", probe)
        assert B.BwrapBackend()._row_env(tmp_path) is want, out_text
    out = capsys.readouterr().out
    assert str(tmp_path) not in out, out
    assert "[selfcheck]" in out, out                                      # w-1: its stderr printed masked
    assert all(repr(str(tmp_path.resolve())) in code for code in seen)    # compared inside, by the probe


# ---------------------------------------------------------------- addendum 10 (k-1, k-2, k-3, (3)), on fakes
def test_a10_k1_row2_with_no_toolchain_fails_with_its_reason(tmp_path, monkeypatch, capsys):
    """k-1: row 2 is given its toolchain and never guesses one from the home; given none, it fails, says why, and
    probes nothing."""
    calls = []
    monkeypatch.setattr(B.BwrapBackend, "_probe", lambda self, *a, **k: calls.append(a))
    assert B.BwrapBackend()._row_lean(tmp_path, None) is False
    assert "row 2 evidence: no toolchain was given to the self-check" in capsys.readouterr().out
    assert calls == []


def test_a10_k1_self_check_gives_row2_its_toolchain(tmp_path, monkeypatch):
    """k-1: self_check(toolchain=...) runs that toolchain's bin/lean (resolved), and no other."""
    for row in ("_row_bwrap", "_row_ro", "_row_net", "_row_survivor", "_row_env", "_row_credentials"):
        monkeypatch.setattr(B.BwrapBackend, row, lambda self, scratch: True)
    seen = []

    def probe(self, argv, scratch, *a, **kw):
        seen.append((argv[0], kw.get("ro")))
        if argv[-1].endswith("Elab.lean"):                           # addendum 12 (2): the elaboration's marker
            (Path(argv[-1]).parent / "elab_ran").write_text("r")
        return C.ConfinedResult(exit=0, stdout="Lean (version 4.35.0)\n", stderr="", ended_by=None, no_survivor=True)
    monkeypatch.setattr(B.BwrapBackend, "_probe", probe)
    tc = tmp_path / "tc"
    assert B.BwrapBackend().self_check(toolchain=tc, elaborate_mb=12288) == []
    assert seen and all(a == str(tc.resolve() / "bin" / "lean") and r == (tc.resolve(),) for a, r in seen), seen


def test_a10_k2_probe_names_skipped_dirs_and_refuses_a_missing_asked_root(tmp_path, monkeypatch, capsys):
    """k-2: an absent system folder is skipped and NAMED; a root the caller asks for that does not exist is refused
    (F-ROOT, the door's own sentence), never dropped; and a row that raises is failed and named by self_check."""
    absent = tmp_path / "nosuch"
    monkeypatch.setattr(B, "_SYSTEM_DIRS", ("/usr", str(absent)))
    plans = []
    monkeypatch.setattr(B, "build_argv", lambda plan: plans.append(plan) or ["bwrap"])
    monkeypatch.setattr(B.BwrapBackend, "_spawn", lambda self, *a, **k: C.ConfinedResult(
        exit=0, stdout="", stderr="", ended_by=None, no_survivor=True))
    (tmp_path / "s").mkdir()
    B.BwrapBackend()._probe(["/bin/true"], tmp_path / "s")
    assert f"probe evidence: absent system dirs skipped: [{str(absent)!r}]" in capsys.readouterr().out
    assert [r.path for r in plans[0].roots.system] == [Path("/usr")], plans[0].roots.system
    with pytest.raises(C.ConfineRefused) as e:
        B.BwrapBackend()._probe(["/bin/true"], tmp_path / "s", ro=(tmp_path / "missing",))
    assert e.value.code == "F-ROOT" and e.value.reason == "root ro0 refused: it does not exist", e.value.reason
    for row in ("_row_bwrap", "_row_ro", "_row_net", "_row_survivor", "_row_env", "_row_credentials"):
        monkeypatch.setattr(B.BwrapBackend, row, lambda self, scratch: True)
    assert B.BwrapBackend().self_check(toolchain=tmp_path / "absent_tc") == ["2 lean start"]
    assert "row 2 raised: ConfineRefused: 'F-ROOT: root ro0 refused: it does not exist'" in capsys.readouterr().out


def test_a10_k3_row6_prints_a_one_letter_pwd_code(tmp_path, monkeypatch, capsys):
    """k-3: row 6 also prints pwd_code, S (scratch), O (other) or A (absent), so a log that masks pwd= still reads."""
    four = "N:HOME\nN:LANG\nN:PATH\nN:TZ\n"
    for text, code in ((four + "N:PWD\nPWD=scratch\n", "S"), (four + "N:PWD\nPWD=other\n", "O"),
                       (four + "PWD=absent\n", "A")):
        monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({"python3:env": (0, text, "")}))
        B.BwrapBackend()._row_env(tmp_path)
        assert f"pwd_code={code} " in capsys.readouterr().out, code


def test_a10_3_row2_tells_an_unreadable_lean_from_one_that_names_no_interpreter(tmp_path, monkeypatch, capsys):
    """(3): row 2 prints interp as 'unreadable (<error class>)' when lean cannot be read, and 'none named' when it
    is read and names no PT_INTERP, so the two are never one empty reading."""
    monkeypatch.setattr(B.BwrapBackend, "_probe",
                        _fake_probe({"lean@4096": (1, "", "e"), "lean@16384": (1, "", "e")}))
    gone, plain = tmp_path / "gone", tmp_path / "plain"
    (plain / "bin").mkdir(parents=True)
    (plain / "bin" / "lean").write_bytes(b"#!/bin/sh\n")
    (tmp_path / "s").mkdir()
    B.BwrapBackend()._row_lean(tmp_path / "s", gone)
    assert "interp='unreadable (FileNotFoundError)'" in capsys.readouterr().out
    B.BwrapBackend()._row_lean(tmp_path / "s", plain)
    assert "interp='none named'" in capsys.readouterr().out


# ---------------------------------------------------------------- addendum 11 (e-1, e-2), on fakes
def test_a11_e2_the_ladder_module_is_harmless_by_s4():
    """e-2: the ladder's empty module is held to the plants' s-4 checker: it writes only its marker, reserves
    nothing, and its stored file is its checked body."""
    from test_tb1_plant_rule import plant_text_problems
    from test_tb3_controls import LADDER
    assert plant_text_problems(LADDER) == []
    assert LADDER["files"]["Ladder.lean"] == LADDER["body"]


def test_a11_e1_a_controls_evidence_line_is_bounded_and_masked(tmp_path):
    """e-1: a control's or twin's confined run prints rc, ended_by, no_survivor and its stderr, masked and cut."""
    from test_tb3_controls import _evidence_line
    r = C.ConfinedResult(exit=3, stdout="", stderr=f"at {tmp_path}/scratch/x " + "z" * 1000, ended_by="memory",
                         no_survivor=True)
    line = _evidence_line("control elaboration-exhaust", r, tmp_path / "scratch")
    want = "control elaboration-exhaust evidence: rc=3 ended_by=memory no_survivor=True stderr="
    assert line.startswith(want), line
    assert str(tmp_path) not in line and "[selfcheck]" in line and "z" * (B.EVIDENCE_MAX + 1) not in line


def test_a11_e2_the_ladder_prints_five_readings_and_never_decides(tmp_path, monkeypatch, capsys):
    """e-2: the ladder runs LADDER_MB in order, prints one line per limit (a run that raises is printed too), and
    returns nothing: it decides no row. On a fake _confined: nothing is started."""
    import test_tb3_controls as T
    seen = []

    def fake_confined(entry, base, listener, limits=None):
        seen.append(limits.memory_mb)
        if limits.memory_mb == 6144:
            raise RuntimeError("boom")
        marker = base / "scratch" / "marker"
        marker.mkdir(parents=True, exist_ok=True)
        if limits.memory_mb >= 8192:
            (marker / "ran").write_text("r")
        r = C.ConfinedResult(exit=0 if limits.memory_mb >= 8192 else 1, stdout="", stderr="",
                             ended_by=None if limits.memory_mb >= 8192 else "memory", no_survivor=True)
        return r, {"ran": marker / "ran"}, None, None
    monkeypatch.setattr(T, "_confined", fake_confined)
    assert T._memory_ladder(tmp_path, None) is None
    out = capsys.readouterr().out.splitlines()
    assert seen == list(T.LADDER_MB), seen
    assert [ln.split(":")[0] for ln in out] == [f"memory ladder {m}" for m in T.LADDER_MB], out
    assert "marker=False" in out[0] and "raised RuntimeError" in out[1] and "marker=True" in out[2], out


# ---------------------------------------------------------------- addendum 12 (1), (2), on fakes
def test_a12_2_row2_needs_its_elaboration_marker_at_the_given_limit(tmp_path, monkeypatch, capsys):
    """(2): with its gate passing, row 2 passes only if a module it confines at the given memory_mb writes its marker;
    a run with no marker fails it, and with no limit given it fails and says why. The module is a #eval that writes
    only that marker, run by the toolchain's own lean at exactly the given limit."""
    tok = (0, "Lean (version 4.35.0)\n", "")
    seen = []

    def elab(write):
        def run(s):
            if write:
                (s.resolve() / "elab_ran").write_text("r")
            return (0, "", "")
        return run
    (tmp_path / "s").mkdir()
    for write, want in ((True, True), (False, False)):
        monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({"lean@4096": tok, "lean@16384": tok,
                                                                   "lean@12288": elab(write)}))
        s = tmp_path / "s" / str(write)
        s.mkdir()
        assert B.BwrapBackend()._row_lean(s, tmp_path / "tc", 12288) is want
        out = capsys.readouterr().out
        assert f"row 2 elaboration (memory_mb 12288): rc=0 marker={write}" in out, out
        module = (s / "Elab.lean").read_text()
        assert module.startswith("#eval ") and str(s.resolve() / "elab_ran") in module, module
        seen.append(module)
    monkeypatch.setattr(B.BwrapBackend, "_probe", _fake_probe({"lean@4096": tok, "lean@16384": tok}))
    assert B.BwrapBackend()._row_lean(tmp_path / "s", tmp_path / "tc") is False
    assert "row 2 elaboration: no memory limit was given to the self-check" in capsys.readouterr().out


def test_a12_1_the_memory_control_runs_at_the_floor_plus_its_bound():
    """(1), h-1: the memory control's limit is the measured floor (8192, from the ladder of run 53084122363) plus its
    plant's bound (4096): 12288, with its twin at 4 x; the plant's bound is unchanged; every other control is at
    LIMITS."""
    from test_tb3_controls import LIMITS, MEMORY_FLOOR_MB, _entry, _limits_for, _memory_control_mb
    e = _entry("elaboration", "exhaust")
    assert MEMORY_FLOOR_MB == 8192 and e["bound"] == {"kind": "memory", "limit": 4096, "factor": 2}
    assert _limits_for(e).memory_mb == 12288 == _memory_control_mb()
    assert _limits_for(_entry("lakefile", "exhaust")) == LIMITS and _limits_for(_entry("import", "write")) == LIMITS
