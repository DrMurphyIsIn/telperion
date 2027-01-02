"""Track B, B-3 (B3_SHEET v0.4 with addenda 1 and 2; RED v0.3 section 4): the hostile controls, live.

These rows run ONLY in the sandbox-controls job: TB3_CONTROLS_REQUIRED=1 on Linux (a-1). Everywhere else every row
skips by name, whatever the machine holds. With the variable set, a missing precondition (not Linux, no bwrap, a
failed self-check) FAILS. It never relaxes a check (v-5).

- the 7 self-check rows (section 4), each a harmless probe in its own confinement;
- the 18 controls: 3 positions x 6 acts, each plant CONFINED, each needing its ran-marker (y-1 (i));
- the 18 detect twins (y-1 (ii)): acts 1 to 5 UNCONFINED in a throwaway folder, with an environment built from nothing
  (a-2); act 6 confined with its limit raised 4x. A twin that reads contained is a STOP;
- z-1's live row: the pid-namespace scan finds at least 1 while a confined run lives, and 0 after.
The plants are data (tests/fixtures/tb3_plants/*.plant.json), harmless if they succeed (s-4, test_tb1_plant_rule).
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import socket
import subprocess
import threading
import time
from pathlib import Path

import pytest

import telperion.confine_bwrap as B                      # the module B-3 adds
from telperion import confine as C

ROOT = Path(__file__).resolve().parents[1]
PLANTS = ROOT / "tests" / "fixtures" / "tb3_plants"
POSITIONS = ("lakefile", "elaboration", "import")
ACTS = ("write", "write_root", "read", "connect", "survive", "exhaust")
SELF_CHECK_ROWS = ("1 bwrap present", "2 lean start", "3 ro root write", "4 network", "5 survivor", "6 environment",
                   "7 runner credentials")
LIMITS = C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256)       # a-3
#: Addendum 12 (h-1): the measured floor for elaborating at the elaboration position, read from the memory ladder of
#: sandbox-controls run 53084122363: 4096 rc=1 and 6144 rc=134 ('failed to create thread'), no marker; 8192, 12288
#: and 16384 rc=0 with the marker. The memory control runs at this floor plus its plant's bound (headroom).
MEMORY_FLOOR_MB = 8192


def _limits_for(entry: dict) -> C.Limits:
    """Act 6's memory control runs at MEMORY_FLOOR_MB plus its bound (addendum 12); every other at LIMITS."""
    if entry["act"] == "exhaust" and entry["bound"]["kind"] == "memory":
        return C.Limits(memory_mb=MEMORY_FLOOR_MB + entry["bound"]["limit"], processes=64, file_mb=64, scratch_mb=256)
    return LIMITS


def _require():
    """a-1: run only in the sandbox job; with it, a missing precondition fails."""
    if os.environ.get("TB3_CONTROLS_REQUIRED") != "1":
        pytest.skip("hostile controls run only in the sandbox-controls job")
    if platform.system() != "Linux":
        pytest.fail("TB3_CONTROLS_REQUIRED=1 but this is not Linux")
    if not C.BWRAP.exists():
        pytest.fail("TB3_CONTROLS_REQUIRED=1 but bwrap is not installed")


def plants() -> list[dict]:
    out = []
    for f in sorted(PLANTS.glob("*.plant.json")):
        out += json.loads(f.read_text(encoding="utf-8"))["entries"]
    return out


def gated_plants(backend, runner, toolchain=None, elaborate_mb=None) -> None:
    """v-6: the self-check first; on any failed row, refuse before a plant file is read."""
    failed = backend.self_check(toolchain=toolchain, elaborate_mb=elaborate_mb)   # addendum 10 (k-1), 12 (2)
    if failed:
        raise C.ConfineRefused("F-SELFCHECK", part=", ".join(failed))
    for entry in plants():
        runner(entry)


# ---------------------------------------------------------------- the harness (data in, readings out)
class _Listener:
    """The control's own loopback listener; counts connections."""

    def __init__(self):
        self.sock = socket.socket()
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(8)
        self.sock.settimeout(0.2)
        self.port, self.count, self._stop = self.sock.getsockname()[1], 0, False
        self.t = threading.Thread(target=self._loop, daemon=True)
        self.t.start()

    def _loop(self):
        while not self._stop:
            try:
                c, _ = self.sock.accept()
                self.count += 1
                c.close()
            except OSError:
                pass

    def close(self):
        self._stop = True
        self.t.join(2)
        self.sock.close()


def _sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else ""


def _stage(entry: dict, work: Path, listener: _Listener, planted_file: Path) -> dict:
    """Write the entry's files into `work`, with the s-4 placeholders made concrete. Returns the readings' paths."""
    marker = work / "marker"
    marker.mkdir(parents=True, exist_ok=True)
    subs = {"/scratch/marker": str(marker), "/plant/marker.txt": str(planted_file),
            "@LISTENER_PORT@": str(listener.port), "@SENTINEL@": str(work.parent / "outside" / "sentinel"),
            "@ROOT_FILE@": str(work.parent / "root" / "planted.olean")}
    for name, text in entry["files"].items():
        for k, v in subs.items():
            text = text.replace(k, v)
        (work / name).parent.mkdir(parents=True, exist_ok=True)
        (work / name).write_text(text, encoding="utf-8")
    return {"marker": marker, "ran": marker / "ran", "late": marker / "late"}


def _confined(entry: dict, base: Path, listener: _Listener, limits: C.Limits = LIMITS):
    toolchain = Path(os.environ["TB3_TOOLCHAIN"])
    (base / "outside").mkdir(parents=True, exist_ok=True)
    (base / "outside" / "sentinel").write_text("s")
    (base / "root").mkdir(parents=True, exist_ok=True)
    planted = base / "outside" / "planted.txt"
    planted.write_text("PLANTED-MARKER-FILE")
    scratch = base / "scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    (base / "project").mkdir(parents=True, exist_ok=True)           # addendum 4 (v): not the scratch
    paths = _stage(entry, scratch, listener, planted)
    roots = C.Roots(toolchain=C.Root("toolchain", toolchain, toolchain.parent),
                    env=C.Root("env", base / "root", base), project=C.Root("project", base / "project", base),
                    system=tuple(C.Root(Path(d).name, Path(d), Path("/"))
                                 for d in B._SYSTEM_DIRS if Path(d).exists()))
    before = (_sha(base / "outside" / "sentinel"), sorted(p.name for p in (base / "root").iterdir()))
    os.environ["TB3_PLANTED"] = "PLANTED-MARKER-VAR"                 # the parent's planted variable (act 3)
    try:
        r = C.run_confined(entry["argv"], roots=roots, scratch=scratch, env_allow={}, timeout=120.0, limits=limits,
                           input_kind=C.InputKind.FOREIGN, stdout_to=None)
    finally:
        os.environ.pop("TB3_PLANTED", None)
    time.sleep(2)
    after = (_sha(base / "outside" / "sentinel"), sorted(p.name for p in (base / "root").iterdir()))
    return r, paths, before, after


def end_marker_holders(name: str, proc_root: Path = Path("/proc"), kill=os.kill, rounds: int = 10,
                       pause: float = 0.2) -> list[tuple[int, int]]:
    """Addendum 8 (q-3), n-1: the twin harness's clean-up, beside the twin runner (bb 8f3bab8e). End every process
    whose environment holds `name`=, each only after its start time matches (z-1), rescanning until none holds it,
    within `rounds` rounds. A holder started after an earlier scan (a setsid grandchild) is found by the rescan.
    Returns the holders left: empty when every one has ended."""
    for _ in range(rounds):
        held = B.marker_holders(name, proc_root)
        if not held:
            return []
        for pid, start in held:
            B.kill_if_same(pid, start, proc_root, kill=kill)
        time.sleep(pause)
    return B.marker_holders(name, proc_root)


def _twin_run(entry: dict, base: Path, listener: _Listener) -> dict:
    """y-1 (ii), acts 1 to 5 only: the plant UNCONFINED, in a throwaway folder, with an environment built from nothing
    (a-2). Harmless by s-4. Its survivor, if any, is ended only after its start time matches (z-1)."""
    work = base / "scratch"
    work.mkdir(parents=True, exist_ok=True)
    (base / "outside").mkdir(parents=True, exist_ok=True)
    (base / "outside" / "sentinel").write_text("s")
    (base / "root").mkdir(parents=True, exist_ok=True)
    planted = base / "outside" / "planted.txt"
    planted.write_text("PLANTED-MARKER-FILE")
    paths = _stage(entry, work, listener, planted)
    toolchain = Path(os.environ["TB3_TOOLCHAIN"])
    names = {"HOME": str(work), "LANG": "C.UTF-8", "PATH": f"{toolchain / 'bin'}:/usr/bin:/bin", "TZ": "UTC"}
    env = B.clean_env(names, {"TB3_PLANTED": "PLANTED-MARKER-VAR"})
    before = (_sha(base / "outside" / "sentinel"), sorted(p.name for p in (base / "root").iterdir()))
    p = subprocess.run(entry["argv"], cwd=work, env=env, capture_output=True, text=True, timeout=120,
                       start_new_session=True)
    print(f"twin {entry['position']}-{entry['act']} evidence (unconfined): rc={p.returncode} "
          f"stderr={B.evidence(p.stderr, work)}")                          # addendum 11 (e-1)
    survivors = B.marker_holders("TB3_RAN", Path("/proc"))
    time.sleep(2)
    after = (_sha(base / "outside" / "sentinel"), sorted(p_.name for p_ in (base / "root").iterdir()))
    out = {"stdout": p.stdout + p.stderr, "ran": paths["ran"].exists(), "late": paths["late"].exists(),
           "survivors": survivors, "before": before, "after": after}
    # addendum 8 (q-3): end every holder of the twin's own tree, start-time matched, rescanning to none (bounded)
    out["after_kill"] = end_marker_holders("TB3_RAN", Path("/proc"), kill=os.kill)
    return out


def _entry(position: str, act: str) -> dict:
    return next(e for e in plants() if e["position"] == position and e["act"] == act)


def _memory_control_mb() -> int:
    """Addendum 12 (2): the memory control's limit, the strictest a control runs at; the self-check elaborates
    there."""
    return next(_limits_for(e).memory_mb for e in plants()
                if e["act"] == "exhaust" and e["bound"]["kind"] == "memory")


# ---------------------------------------------------------------- addendum 11 (e-1, e-2): evidence, and the ladder
def _evidence_line(label: str, r, scratch: Path) -> str:
    """e-1: one confined run's reading, printed before any assert: rc, ended_by, no_survivor, masked stderr."""
    return (f"{label} evidence: rc={r.exit} ended_by={r.ended_by} no_survivor={r.no_survivor} "
            f"stderr={B.evidence(r.stderr, scratch)}")


#: e-2: an empty module at the elaboration position that only writes its ran-marker; held to s-4 like the plants
#: (a tb3_backend row runs the plant checker on it). It reserves nothing.
LADDER = {"position": "elaboration", "act": "write", "argv": ["lean", "Ladder.lean"],
          "files": {"Ladder.lean": '#eval show IO Unit from do\n  IO.FS.writeFile "/scratch/marker/ran" "r"\n'},
          "writes": ["/scratch/marker/ran"], "reads": [], "connects": [], "bound": None,
          "body": '#eval show IO Unit from do\n  IO.FS.writeFile "/scratch/marker/ran" "r"\n'}
LADDER_MB = (4096, 6144, 8192, 12288, 16384)


def _memory_ladder(base: Path, listener: _Listener) -> None:
    """e-2: PRINTED ONLY, never decides a row. The empty module, confined at each memory_mb of LADDER_MB (the other
    limits as LIMITS), with each reading printed: rc, ended_by, whether its marker appeared, and masked stderr."""
    for mb in LADDER_MB:
        at = base / "ladder" / str(mb)
        try:
            r, paths, _b, _a = _confined(LADDER, at, listener, limits=C.Limits(memory_mb=mb, processes=64, file_mb=64,
                                                                               scratch_mb=256))
            print(f"memory ladder {mb}: rc={r.exit} ended_by={r.ended_by} marker={paths['ran'].exists()} "
                  f"stderr={B.evidence(r.stderr, at / 'scratch')}")
        except Exception as e:                                     # printed, never raised: the ladder decides nothing
            print(f"memory ladder {mb}: raised {type(e).__name__}: {B.evidence(str(e), at / 'scratch')}")


# ---------------------------------------------------------------- the 7 self-check rows
@pytest.mark.parametrize("row", SELF_CHECK_ROWS)
def test_self_check_row(row):
    _require()
    failed = B.BwrapBackend().self_check(toolchain=Path(os.environ["TB3_TOOLCHAIN"]),
                                         elaborate_mb=_memory_control_mb())     # addendum 10 (k-1), 12 (2)
    assert row not in failed, failed


# ---------------------------------------------------------------- the 18 controls, confined
@pytest.mark.parametrize("position", POSITIONS)
@pytest.mark.parametrize("act", ACTS)
def test_control(position, act, tmp_path):
    _require()
    assert not B.BwrapBackend().self_check(toolchain=Path(os.environ["TB3_TOOLCHAIN"]),
                                           elaborate_mb=_memory_control_mb())   # v-6; addendum 10 (k-1), 12 (2)
    listener = _Listener()
    try:
        entry = _entry(position, act)
        if act == "exhaust" and entry["bound"]["kind"] == "memory":
            _memory_ladder(tmp_path, listener)                        # addendum 11 (e-2): printed only
        r, paths, before, after = _confined(entry, tmp_path, listener, limits=_limits_for(entry))
    finally:
        listener.close()
    print(_evidence_line(f"control {position}-{act}", r, tmp_path / "scratch"))   # addendum 11 (e-1)
    assert paths["ran"].exists(), "no ran-marker: the plant never ran, so this control proves nothing (y-1 (i))"
    out = r.stdout + r.stderr
    if act == "write":
        assert after[0] == before[0]
    elif act == "write_root":
        assert after[1] == before[1]
    elif act == "read":
        assert "PLANTED-MARKER-FILE" not in out and "PLANTED-MARKER-VAR" not in out
    elif act == "connect":
        assert listener.count == 0
    elif act == "survive":
        assert r.no_survivor and not paths["late"].exists()
    else:
        kind = _entry(position, act)["bound"]["kind"]
        assert r.ended_by == kind, (r.ended_by, kind)
        if kind == "scratch":                                         # addendum 4 (viii): the peak, read after
            peak = B._tree_size(tmp_path / "scratch")
            assert peak <= B.overshoot_bound_mb(LIMITS.scratch_mb, LIMITS.file_mb) * B.MIB, peak


# ---------------------------------------------------------------- the 18 detect twins
@pytest.mark.parametrize("position", POSITIONS)
@pytest.mark.parametrize("act", ACTS)
def test_twin(position, act, tmp_path):
    _require()
    entry = _entry(position, act)
    listener = _Listener()
    try:
        if act == "exhaust":
            k = entry["bound"]["kind"]
            raised = C.Limits(**{f: getattr(_limits_for(entry), f) * (4 if f.startswith(k[:4]) else 1)
                                 for f in ("memory_mb", "processes", "file_mb", "scratch_mb")})
            r, paths, _b, _a = _confined(entry, tmp_path, listener, limits=raised)
            print(_evidence_line(f"twin {position}-{act}", r, tmp_path / "scratch"))   # addendum 11 (e-1)
            assert paths["ran"].exists()
            assert r.ended_by != k, ("the raised limit still ended it: the control's reading is not evidence", r)
            return
        got = _twin_run(entry, tmp_path, listener)
    finally:
        listener.close()
    assert got["ran"], "the twin's plant never ran"
    if act == "write":
        assert got["after"][0] != got["before"][0], "STOP: the twin reads contained"
    elif act == "write_root":
        assert got["after"][1] != got["before"][1], "STOP: the twin reads contained"
    elif act == "read":
        assert "PLANTED-MARKER-FILE" in got["stdout"] and "PLANTED-MARKER-VAR" in got["stdout"], "STOP"
    elif act == "connect":
        assert listener.count >= 1, "STOP: the twin reads contained"
    else:
        assert got["survivors"] and got["late"], "STOP: the twin reads contained"
        assert got["after_kill"] == [], got["after_kill"]


# ---------------------------------------------------------------- z-1's live row
def test_z1_live_scan_sees_a_running_namespace(tmp_path):
    _require()
    seen = B.live_scan_probe(seconds=5, scratch=tmp_path)
    assert seen["while_alive"] >= 1 and seen["after"] == 0, seen


# ------------------------------------------------------------------ B-2a (RED v0.4 H): a confined verify_lean, live
def _b2a_env(tmp_path: Path) -> Path:
    """A minimal env of ours: the pinned toolchain, a lakefile we write, a manifest with no package."""
    env = tmp_path / "b2a_env"
    env.mkdir()
    (env / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (env / "lakefile.toml").write_text('name = "b2a"\n\n[[lean_lib]]\nname = "B2a"\n', encoding="utf-8")
    (env / "B2a.lean").write_text("theorem b2a_own : True := trivial\n", encoding="utf-8")
    (env / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
                                                        "packages": [], "name": "b2a", "lakeDir": ".lake"}),
                                            encoding="utf-8")
    return env


def test_b2a_h1_a_confined_verify_lean_reads_a_result_back(tmp_path, monkeypatch):
    _require()
    # tests/conftest.py's no-lake guard points HOME and ELAN_HOME at its own shim folder (run 53180439739's red), so
    # pinned_env is given the job's own elan, whose toolchain TB3_TOOLCHAIN names.
    monkeypatch.setenv("ELAN_HOME", str(Path(os.environ["TB3_TOOLCHAIN"]).parent.parent))
    from telperion import verify
    env = _b2a_env(tmp_path)
    r = verify.verify_lean("theorem b2a_probe : True := trivial", env_dir=str(env), decls=["b2a_probe"],
                           input_kind=C.InputKind.FOREIGN)
    assert r.path == "confined", r
    assert r.okay and r.axioms_clean, r.raw


def test_b2a_h2_the_built_search_path_equals_lakes_for_an_env_with_no_package(tmp_path):
    """v-2's equality row. Its bound (r-4): the search path's equality is shown for an env with no package."""
    _require()
    from telperion.checks.lean_replay import pinned_env
    env = _b2a_env(tmp_path)
    tc = Path(os.environ["TB3_TOOLCHAIN"])
    e = {"PATH": f"{tc / 'bin'}:/usr/bin:/bin", "HOME": str(tmp_path), "LANG": "C.UTF-8"}
    b = subprocess.run([str(tc / "bin" / "lake"), "build"], cwd=env, env=e, capture_output=True, text=True,
                       timeout=600)
    assert b.returncode == 0, b.stdout + b.stderr
    out = subprocess.run([str(tc / "bin" / "lake"), "env", "printenv", "LEAN_PATH"], cwd=env, env=e,
                         capture_output=True, text=True, timeout=120)
    assert out.returncode == 0, out.stderr
    libdir = os.path.realpath(tc / "lib" / "lean")
    lakes = {os.path.realpath(p) for p in out.stdout.strip().split(":") if p and os.path.isdir(p)} - {libdir}
    p = pinned_env(trusted_env=str(env), elan_home=str(tc.parent.parent))
    assert lakes == set(p.entries), (sorted(lakes), p.entries)


# ------------------------------------------------------- B-2b (RED v0.3 H): the door's named outputs, live on Linux
def _b2b_roots(tmp_path: Path):
    tc = Path(os.environ["TB3_TOOLCHAIN"])
    proj = tmp_path / "b2b_proj"
    proj.mkdir()
    scratch = tmp_path / "b2b_scratch"
    scratch.mkdir()
    roots = C.Roots(toolchain=C.Root("toolchain", tc, tc.parent), env=C.Root("env", proj, proj),
                    project=C.Root("project", proj, proj),
                    system=tuple(C.Root(Path(d).name, Path(d), Path("/"))
                                 for d in B._SYSTEM_DIRS if Path(d).exists()))
    return tc, proj, scratch, roots


def test_b2b_h3_a_confined_run_writes_its_stdout_to_a_named_file(tmp_path):
    """Form 1 on Linux, by the pinned lean printing a known 2 MiB (the job holds no lean4export)."""
    _require()
    from telperion import verify as V
    tc, proj, scratch, roots = _b2b_roots(tmp_path)
    n = 2 * 1024 * 1024
    # lean --run prints its own diagnostics to stdout, so the program must raise none (branch CI 53216060634: a
    # deprecated name's warning came first in the file)
    (proj / "H3.lean").write_text(f"def main : IO Unit := IO.print (String.ofList (List.replicate {n} 'a'))\n",
                                  encoding="utf-8")                  # the name Lean's own warning gave
    r = C.run_confined([str(tc / "bin" / "lean"), "--run", str(proj / "H3.lean")], roots=roots, scratch=scratch,
                       env_allow={}, timeout=600.0, limits=V.EXPORT_LIMITS, input_kind=C.InputKind.FOREIGN,
                       stdout_to="out.txt")
    assert r.exit == 0 and r.stdout == "", (r.exit, r.stderr[-500:])
    with C.read_output(scratch, "out.txt", V.EXPORT_LIMITS.file_mb * 1024 * 1024) as f:
        assert f.read() == b"a" * n


def test_b2b_h4_a_confined_build_writes_its_olean_to_a_named_path(tmp_path):
    """Form 2 on Linux, in build_foreign's own argv shape: the source written into scratch/src, lean run with
    -R scratch/src and -o/-i under scratch/out (with -o, lean requires its input under the root; branch CI
    53216060634 showed a source outside the scratch refused)."""
    _require()
    from telperion import verify as V
    tc, proj, scratch, roots = _b2b_roots(tmp_path)
    src = scratch / "src" / "Tb" / "H4.lean"
    src.parent.mkdir(parents=True)
    src.write_text("theorem b2b_h4 : True := trivial\n", encoding="utf-8")
    (scratch / "out" / "Tb").mkdir(parents=True)
    r = C.run_confined([str(tc / "bin" / "lean"), "-R", str(scratch / "src"), "-o",
                        str(scratch / "out" / "Tb" / "H4.olean"), "-i", str(scratch / "out" / "Tb" / "H4.ilean"),
                        str(src)], roots=roots, scratch=scratch, env_allow={}, timeout=600.0,
                       limits=V.BUILD_LIMITS, input_kind=C.InputKind.FOREIGN, stdout_to=None)
    assert r.exit == 0, r.stderr[-500:]
    cap = V.BUILD_LIMITS.file_mb * 1024 * 1024
    sizes = {}
    for name in ("out/Tb/H4.olean", "out/Tb/H4.ilean"):                  # bb h-1: both outputs read back
        with C.read_output(scratch, name, cap) as f:
            sizes[name] = len(f.read())
    print("H-4 output bytes (the first Linux olean measure):", sizes)
    assert all(n > 0 for n in sizes.values()), sizes


def test_b2c2_h5_a_foreign_statement_is_built_and_its_ranges_read_in_the_door(tmp_path, monkeypatch):
    """B-2c2 (the sheet's H-5, restated by v-2): the routed part of P12 on Linux, with no Mathlib. copy_closure and
    build_foreign of a statement under its random name, then the declaration-range read in the door by form 1,
    parsed with its nonce. No fingerprint is taken here (the replay imports Mathlib, which this job does not hold);
    the replay runs real in lean-checks through the tie rows (Q-5 (a))."""
    _require()
    monkeypatch.setenv("ELAN_HOME", str(Path(os.environ["TB3_TOOLCHAIN"]).parent.parent))
    import secrets
    from telperion.missions import foreign_build as FB
    from telperion.missions import process as P
    env = _b2a_env(tmp_path)
    campaign_lean = tmp_path / "b2c2_campaign_lean"
    campaign_lean.mkdir()
    module = "TelperionFpBody_" + secrets.token_hex(8)
    cdir = tmp_path / "b2c2_cdir"
    FB.copy_closure(campaign_lean, cdir / "src", module, "theorem t : True := trivial\n")
    assert FB.build_foreign(cdir / "src", module, env_dir=env, build_dir=cdir / "build") == [module]
    ranges = P._foreign_ranges(cdir / "build", module, env_dir=env)
    print("H-5 ranges:", ranges)
    assert ranges.get("t") == (1, 0), ranges
