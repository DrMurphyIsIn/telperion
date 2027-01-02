"""The door's bubblewrap backend on Linux (Track B, B-3; B3_SHEET v0.4 with addenda 1 and 2; RED v0.3).

confine.run_confined chooses this backend on Linux when bwrap is at confine.BWRAP, asks its self-check first, and
hands it a Plan built from nothing. This module turns the Plan into bwrap's command line and runs it.

The command line (build_argv, pure): `--die-with-parent --new-session`, then `--unshare-net --unshare-pid
--unshare-ipc --unshare-uts --unshare-cgroup-try` (never `--share-net`), `--cap-drop ALL`, `--clearenv` with one
`--setenv` per Plan name in sorted order, a private `--tmpfs /tmp` (addendum 4 (iv): before every bind, so it hides
no bind under /tmp), each root `--ro-bind` (sorted by name), then a `--symlink` for each root given as a symlink
(addendum 3, m-1; its target must resolve inside a root that is not one), the scratch `--bind` (the one writable
place), `--proc`, `--dev`, `--chdir` to the scratch, `--`, then the Plan's argv unchanged.

The run (BwrapBackend.run, one spawn, `_spawn`):
- rlimits set in the child: RLIMIT_AS from memory_mb, RLIMIT_FSIZE from file_mb, and RLIMIT_NPROC as the runner uid's
  task count (threads included) read just before the spawn plus `processes` (RLIMIT_NPROC counts every task of the
  uid, y-3; addendum 4 (vi));
- the scratch's size read from outside every WATCH_INTERVAL_S; past scratch_mb the process group is ended (the watch
  branch of y-5; at most file_mb + OVERSHOOT_MB past the limit);
- the timeout ends the process group;
- `ended_by`: "timeout" or "scratch" when this module ended it; otherwise read from the child's end. A refused
  reservation under RLIMIT_AS ends Lean with its runtime's out-of-memory message, which reads "memory"; a refused fork
  reads "processes"; SIGXFSZ (a file past RLIMIT_FSIZE) reads "file"; else None;
- `no_survivor`: the run's pid-namespace inode is read from outside just after the spawn (from bwrap's --info-fd), and
  after the run /proc is scanned for it (y-2). True only if no process holds it.

It reads no environment variable that could relax a check. The self-check's Lean row runs the toolchain its caller
gives (the plan's pinned toolchain; addendum 10, k-1), never one found from the home. Row 7 reads Path.home() and
GITHUB_WORKSPACE (or, unset, the working folder) outside, as two paths that must be absent inside (addendum 5, e-2):
that read can only add a check.
"""
from __future__ import annotations

import errno
import json
import os
import resource
import select
import signal
import socket
import subprocess
import threading
import time
from pathlib import Path
from typing import Mapping

from . import confine as C
from .lean_lint import gated_text                                 # addendum 12, g-1
from .trust import policy

WATCH_INTERVAL_S = 0.25
#: addendum 8 (q-2): the most characters of a probe's stream that a self-check row prints.
EVIDENCE_MAX = 400
#: addendum 9 (r-2, p-2): the after-run namespace scan is repeated up to RESCAN_N times, RESCAN_T seconds apart, until
#: no process holds the run's namespace; a holder still there after the last scan is a survivor.
RESCAN_N = 10
RESCAN_T = 0.1
#: addendum 9 (r-2): the longest the parent waits for bwrap's --info-fd before it lets the command go (fail-safe).
INFO_WAIT_S = 10.0
#: B-3r5 (sheet v0.2): why a confined run's namespace inode was not read, one value of a closed set, by the step that
#: stopped it; "" when it was read. A read or stat that raised is "read " or "stat " plus its errno's name.
INODE_WHY: frozenset[str] = frozenset({"select timeout", "select value", "read value", "empty read", "parse",
                                       "form", "no child-pid", "stat value", ""})
#: g-1: a step that raised OSError is its prefix plus the errno's name, or "unknown" when it has none (n-c).
INODE_WHY_PREFIXES: tuple[str, ...] = ("select ", "read ", "stat ")


def _dash(value, fmt) -> str:
    """B-3r5 (n-1): a row-5 evidence field; "-" when the run had no value (no --info-fd, or no count)."""
    return "-" if value is None else fmt(value)
OVERSHOOT_MB = 64
MIB = 1024 * 1024
SELF_CHECK_ROWS = ("1 bwrap present", "2 lean start", "3 ro root write", "4 network", "5 survivor", "6 environment",
                   "7 runner credentials")
_SYSTEM_DIRS = ("/usr", "/bin", "/lib", "/lib64", "/etc")
#: B-2b form 1: how the backend opens a run's stdout_to, before the child starts: a new file only, never through a link.
_STDOUT_TO_FLAGS = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
_OOM_WORDS = ("out of memory", "std::bad_alloc", "cannot allocate memory")
_FORK_WORDS = ("resource temporarily unavailable", "cannot fork")


# ---------------------------------------------------------------- pure parts, read as text by test_tb3_backend
def build_argv(plan) -> list[str]:
    _disjoint(plan)                                                    # addendum 5, e-3
    a = [str(C.BWRAP), "--die-with-parent", "--new-session", "--unshare-net", "--unshare-pid", "--unshare-ipc",
         "--unshare-uts", "--unshare-cgroup-try", "--cap-drop", "ALL", "--clearenv"]
    for k in sorted(plan.env):
        a += ["--setenv", k, plan.env[k]]
    a += ["--tmpfs", "/tmp"]                                        # addendum 4 (iv)
    for r in sorted(plan.roots.all(), key=lambda r: r.name):
        p = str(r.path.resolve())
        a += ["--ro-bind", p, p]
    a += _symlinks(plan.roots)
    s = str(Path(plan.scratch).resolve())
    a += ["--bind", s, s, "--proc", "/proc", "--dev", "/dev", "--chdir", s, "--"]
    return a + list(plan.argv)


def _disjoint(plan) -> None:
    """Addendum 5, e-3: whoever builds the Plan (run_confined, or the self-check's _probe, which skips
    _check_roots), no root may lie inside the scratch and the scratch may lie inside no root."""
    s = Path(plan.scratch).resolve()
    for r in plan.roots.all():
        p = r.path.resolve()
        if p.is_relative_to(s):
            raise C.ConfineRefused("F-ROOT", name=r.name, why="it lies inside the scratch")
        if s.is_relative_to(p):
            raise C.ConfineRefused("F-ROOT", name="scratch", why=f"it lies inside the read-only root {r.name}")


def _symlinks(roots) -> list[str]:
    """Addendum 3 (i), m-1: a root given as a symlink (/bin, /lib and /lib64 on a merged-/usr system) is made the same
    symlink inside, at its own path, with its own link text. Its target must resolve inside a bound root that is not
    a symlink, else the builder refuses: no unbound tree is reached through a link, and none is bound in its place."""
    plain = [r.path.resolve() for r in roots.all() if not r.path.is_symlink()]
    out: list[str] = []
    for r in sorted(roots.all(), key=lambda r: r.name):
        if not r.path.is_symlink() or str(r.path) in out:
            continue
        if not any(r.path.resolve().is_relative_to(p) for p in plain):
            raise C.ConfineRefused("F-ROOT", name=r.name, why="it is a symlink to outside every bound root")
        out += ["--symlink", os.readlink(r.path), str(r.path)]
    return out


def nproc_limit(uid_count: int, processes: int) -> int:
    return uid_count + processes


def clean_env(names: Mapping[str, str], extra: Mapping[str, str]) -> dict:
    """An environment built from nothing: `names` and `extra`, and no variable of this process (a-2)."""
    return {**dict(names), **dict(extra)}


def watch_should_end(size_bytes: int, scratch_mb: int) -> bool:
    return size_bytes > scratch_mb * MIB


def overshoot_bound_mb(scratch_mb: int, file_mb: int) -> int:
    return scratch_mb + file_mb + OVERSHOOT_MB


def _pids(proc_root: Path) -> list[int]:
    try:
        return sorted(int(p.name) for p in proc_root.iterdir() if p.name.isdigit())
    except OSError:
        return []


def pidns_holders(inode: int, proc_root: Path = Path("/proc")) -> list[int]:
    out = []
    for pid in _pids(proc_root):
        try:
            if (proc_root / str(pid) / "ns" / "pid").stat().st_ino == inode:
                out.append(pid)
        except OSError:
            continue
    return out


def start_time(pid: int, proc_root: Path = Path("/proc")) -> int:
    """Field 22 of /proc/<pid>/stat: the process's start time, in clock ticks since boot."""
    text = (proc_root / str(pid) / "stat").read_text()
    return int(text.rsplit(")", 1)[1].split()[19])


def evidence(text: str, scratch: Path) -> str:
    """Addendum 8 (q-2): a probe's stream as one bounded, masked line. The self-check's own temporary folder reads
    [selfcheck] and the home folder ~, then the text is cut to EVIDENCE_MAX characters and printed by repr."""
    s = text or ""
    for p, token in ((str(scratch.parent.resolve()), "[selfcheck]"), (str(scratch.parent), "[selfcheck]"),
                     (str(Path.home()), "~")):
        s = s.replace(p, token)
    return repr(s[:EVIDENCE_MAX])


def elf_interpreter(path: Path) -> str | None:
    """Addendum 9 (r-1): the ELF interpreter a 64-bit little-endian ELF file names (its PT_INTERP), read from the
    file's header bytes; the file is never run. None if the file is not such an ELF, or names no interpreter."""
    with open(path, "rb") as fh:
        head = fh.read(64)
        if len(head) < 64 or head[:4] != b"\x7fELF" or head[4] != 2 or head[5] != 1:
            return None
        phoff = int.from_bytes(head[0x20:0x28], "little")
        phentsize = int.from_bytes(head[0x36:0x38], "little")
        phnum = int.from_bytes(head[0x38:0x3A], "little")
        for i in range(min(phnum, 64)):
            fh.seek(phoff + i * phentsize)
            ph = fh.read(56)
            if len(ph) < 56:
                return None
            if int.from_bytes(ph[0:4], "little") == 3:                 # PT_INTERP
                offset = int.from_bytes(ph[8:16], "little")
                size = int.from_bytes(ph[32:40], "little")
                fh.seek(offset)
                return fh.read(min(size, 4096)).split(b"\0", 1)[0].decode("utf-8", "replace")
    return None


def kill_if_same(pid: int, recorded: int, proc_root: Path = Path("/proc"), kill=os.kill) -> bool:
    """z-1: end `pid` only if its start time is still the one recorded, so a reused pid is never hit."""
    try:
        if start_time(pid, proc_root) != recorded:
            return False
    except (OSError, ValueError, IndexError):
        return False
    kill(pid, signal.SIGKILL)
    return True


def marker_holders(name: str, proc_root: Path = Path("/proc")) -> list[tuple[int, int]]:
    """(pid, start time) of every process whose environment holds `name`=, for the twins' survivor reading."""
    out, key = [], (name + "=").encode()
    for pid in _pids(proc_root):
        try:
            env = (proc_root / str(pid) / "environ").read_bytes()
        except OSError:
            continue
        if any(item.startswith(key) for item in env.split(b"\0")):
            try:
                out.append((pid, start_time(pid, proc_root)))
            except (OSError, ValueError, IndexError):
                continue
    return out


def _uid_task_count(uid: int, proc_root: Path = Path("/proc")) -> int:
    """Addendum 4 (vi): the tasks (threads) of every process whose real uid is `uid`, as RLIMIT_NPROC counts them."""
    n = 0
    for pid in _pids(proc_root):
        try:
            for ln in (proc_root / str(pid) / "status").read_text().splitlines():
                if ln.startswith("Uid:") and int(ln.split()[1]) == uid:
                    n += len(os.listdir(proc_root / str(pid) / "task"))
                    break
        except (OSError, ValueError, IndexError):
            continue
    return n


def _tree_size(path: Path) -> int:
    total = 0
    for root, _dirs, files in os.walk(path):
        for f in files:
            try:
                total += os.lstat(os.path.join(root, f)).st_size
            except OSError:
                continue
    return total


def _ended_by(rc: int | None, stderr: str) -> str | None:
    low = stderr.lower()
    if rc is not None and rc in (-signal.SIGXFSZ, 128 + signal.SIGXFSZ):
        return "file"
    failed = rc not in (0, None)                    # c-6: the plant's own words alone are not enough
    if failed and any(w in low for w in _OOM_WORDS):
        return "memory"
    if failed and any(w in low for w in _FORK_WORDS):
        return "processes"
    return None


# ---------------------------------------------------------------- the backend
class BwrapBackend:
    name = "bwrap"

    def _read_inode(self, r_fd: int):
        """B-3r5: read bwrap's --info-fd JSON and stat the child's pid namespace, one step at a time, recording in
        last_inode_why the step that stopped it (INODE_WHY, or a prefix plus an errno name), the byte count of an empty
        or unparsed read, and the select's wait. Returns the inode, or None. Nothing here is a verdict: an unread
        inode is a survivor in _spawn (fail-safe)."""
        t0 = time.monotonic()
        try:                                                            # g-1: the select's own raise, caught
            ready, _, _ = select.select([r_fd], [], [], INFO_WAIT_S)
        except OSError as exc:
            self.last_select_wait_s = round(time.monotonic() - t0, 2)   # n-e: the wait until the raise
            self.last_inode_why = "select " + errno.errorcode.get(exc.errno, "unknown")
            return None
        except ValueError:                                              # e.g. an fd at or past FD_SETSIZE
            self.last_select_wait_s = round(time.monotonic() - t0, 2)
            self.last_inode_why = "select value"
            return None
        self.last_select_wait_s = round(time.monotonic() - t0, 2)
        if not ready:
            self.last_inode_why = "select timeout"
            return None
        try:
            data = os.read(r_fd, 4096)
        except OSError as exc:
            self.last_inode_why = "read " + errno.errorcode.get(exc.errno, "unknown")
            return None
        except ValueError:                                              # bb's ruling: g-1 (i) by construction
            self.last_inode_why = "read value"
            return None
        if not data:
            self.last_inode_why, self.last_read_bytes = "empty read", 0
            return None
        try:
            info = json.loads(data.decode())
        except (ValueError, RecursionError):                            # g-2: deep nesting; UnicodeDecodeError is
            self.last_inode_why, self.last_read_bytes = "parse", len(data)  # a ValueError
            return None
        if not isinstance(info, dict):                                  # r-2: used to raise TypeError, uncaught
            self.last_inode_why = "form"
            return None
        if "child-pid" not in info:
            self.last_inode_why = "no child-pid"
            return None
        try:
            inode = os.stat(f"/proc/{info['child-pid']}/ns/pid").st_ino
        except OSError as exc:
            self.last_inode_why = "stat " + errno.errorcode.get(exc.errno, "unknown")
            return None
        except ValueError:                                              # g-1: e.g. an embedded NUL in the path
            self.last_inode_why = "stat value"
            return None
        self.last_inode_why = ""
        return inode

    def _spawn(self, argv: list[str], scratch: Path, timeout: float, limits, on_started=None,
               stdout_to: Path | None = None) -> C.ConfinedResult:
        """The one spawn of this module. For a confined run (argv holds --chdir), bwrap writes {"child-pid": N} to
        --info-fd, and the namespace inode is read from outside; `on_started(inode)` is then called (z-1's live row).
        Addendum 9 (r-2): bwrap waits on --block-fd until that read is done (or INFO_WAIT_S has passed), so a command
        that ends at once cannot end before its namespace is read; after the run, the scan is repeated, bounded.
        Run with `limits` None only for `bwrap --version`, which is no confinement and runs nothing foreign.
        B-2b: with `stdout_to`, that file is opened here (_STDOUT_TO_FLAGS, mode 0600) before anything else and is the
        child's stdout; the result's stdout is then "". A file already there is refused, and nothing starts."""
        sink = None
        if stdout_to is not None:
            try:
                sink = open(stdout_to, "wb", opener=lambda p, _f: os.open(p, _STDOUT_TO_FLAGS, 0o600))
            except OSError:
                raise C.ConfineRefused("F-ROOT", name="stdout_to",
                                       why="it already exists or cannot be created as a new file") from None
        r_fd, w_fd = os.pipe()
        b_r, b_w = os.pipe()                                           # addendum 9 (r-2): --block-fd
        if "--chdir" in argv:
            k = argv.index("--chdir")
            argv = argv[:k] + ["--info-fd", str(w_fd), "--block-fd", str(b_r)] + argv[k:]
        self.last_inode_read = False                                    # addendum 9 (r-2): row 5 prints it
        # B-3r5: why the inode was not read, the byte count of an empty or unparsed read, and the select's wait
        # (seconds, rounded to 0.01 when stored); all None for a run with no --info-fd (no select). Reset here, each run.
        self.last_inode_why, self.last_read_bytes, self.last_select_wait_s = None, None, None
        preexec = None
        if limits is not None:
            nproc = nproc_limit(_uid_task_count(os.getuid()), limits.processes)

            def preexec():
                resource.setrlimit(resource.RLIMIT_AS, (limits.memory_mb * MIB, limits.memory_mb * MIB))
                resource.setrlimit(resource.RLIMIT_FSIZE, (limits.file_mb * MIB, limits.file_mb * MIB))
                resource.setrlimit(resource.RLIMIT_NPROC, (nproc, nproc))

        try:
            p = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=sink if sink is not None else subprocess.PIPE,
                                 stderr=subprocess.PIPE, pass_fds=(w_fd, b_r), preexec_fn=preexec,
                                 start_new_session=True, env={})
        finally:
            if sink is not None:
                sink.close()                                           # the child holds its own copy
        os.close(w_fd)
        os.close(b_r)
        inode = None
        try:
            if "--info-fd" in argv:
                inode = self._read_inode(r_fd)
        finally:                                                       # addendum 9 (r-2): let the command go, always
            try:
                os.write(b_w, b"g")
            except OSError:
                pass
            os.close(b_w)
        os.close(r_fd)
        self.last_inode_read = inode is not None
        if on_started is not None and inode is not None:
            on_started(inode)
        out, err = [], []
        streams = ([(p.stdout, out)] if sink is None else []) + [(p.stderr, err)]
        readers = [threading.Thread(target=lambda s, b: b.append(s.read()), args=a, daemon=True) for a in streams]
        for t in readers:
            t.start()
        ended_by, start = None, time.monotonic()
        while p.poll() is None:
            if time.monotonic() - start > timeout:
                ended_by = "timeout"
            elif limits is not None and watch_should_end(_tree_size(scratch), limits.scratch_mb):
                ended_by = "scratch"
            if ended_by:
                os.killpg(p.pid, signal.SIGKILL)
                break
            time.sleep(WATCH_INTERVAL_S)
        rc = p.wait()
        for t in readers:
            t.join(5)
        stdout = (out[0] if out else b"").decode("utf-8", "replace")
        stderr = (err[0] if err else b"").decode("utf-8", "replace")
        time.sleep(0.1)
        if inode is None:                                              # unread: a survivor, never a pass (fail-safe)
            survivors = ["unread"] if "--info-fd" in argv else []
        else:                                                          # addendum 9 (p-2): re-scan, bounded
            for i in range(RESCAN_N):
                survivors = pidns_holders(inode)
                if not survivors or i == RESCAN_N - 1:
                    break
                time.sleep(RESCAN_T)
        return C.ConfinedResult(exit=rc, stdout=stdout, stderr=stderr,
                                ended_by=ended_by or _ended_by(rc, stderr), no_survivor=not survivors)

    def run(self, plan) -> C.ConfinedResult:
        return self._spawn(build_argv(plan), Path(plan.scratch), plan.timeout, plan.limits,
                           stdout_to=getattr(plan, "stdout_to", None))

    # ------------------------------------------------------------ the self-check (each row a harmless probe)
    def _probe(self, argv: list[str], scratch: Path, ro: tuple[Path, ...] = (), timeout: float = 30.0,
               on_started=None, memory_mb: int = 16384):
        skipped = [d for d in _SYSTEM_DIRS if not Path(d).exists()]
        if skipped:                                                    # addendum 10 (k-2): skipped, and named
            print(f"probe evidence: absent system dirs skipped: {skipped}")
        for i, p in enumerate(ro):                                     # addendum 10 (k-2): an asked-for root exists
            if not Path(p).exists():
                raise C.ConfineRefused("F-ROOT", name=f"ro{i}", why="it does not exist")
        roots = C.Roots(toolchain=C.Root("toolchain", Path("/usr"), Path("/")),
                        env=C.Root("env", Path("/etc"), Path("/")),
                        project=C.Root("project", Path("/bin"), Path("/")),
                        system=tuple(C.Root(f"s{i}", Path(d), Path("/")) for i, d in
                                     enumerate([*(d for d in _SYSTEM_DIRS if Path(d).exists()), *map(str, ro)])))
        env = {"PATH": "/usr/bin:/bin", "HOME": str(scratch), **C.FIXED_ENV}
        plan = C.Plan(argv=tuple(argv), roots=roots, scratch=scratch, env=env, timeout=timeout,
                      limits=C.Limits(memory_mb=memory_mb, processes=64, file_mb=64, scratch_mb=256))
        return self._spawn(build_argv(plan), scratch, timeout, plan.limits, on_started)

    def self_check(self, toolchain: Path | None = None, elaborate_mb: int | None = None) -> list[str]:
        """The seven rows. Addendum 10 (k-1): `toolchain` is the pinned toolchain the caller's plan binds; row 2 runs
        that lean, and with none given row 2 fails, its reason printed. Addendum 12 (2): `elaborate_mb` is the memory
        limit the caller's plan runs at; row 2 also elaborates a module there, and with none given row 2 fails. A row
        that raises is failed and named."""
        import tempfile
        failed = []
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            checks = (self._row_bwrap, lambda s: self._row_lean(s, toolchain, elaborate_mb), self._row_ro,
                      self._row_net, self._row_survivor, self._row_env, self._row_credentials)
            for name, fn in zip(SELF_CHECK_ROWS, checks):
                scratch = base / name.split()[0]
                scratch.mkdir()
                try:
                    ok = fn(scratch)
                except Exception as e:                         # a probe that raises is a failed row, never a pass
                    print(f"row {name.split()[0]} raised: {type(e).__name__}: {evidence(str(e), scratch)}")  # a-10
                    ok = False
                if not ok:
                    failed.append(name)
        return failed

    def _row_bwrap(self, scratch: Path) -> bool:
        if not C.BWRAP.exists():
            return False
        r = self._spawn([str(C.BWRAP), "--version"], scratch, 30.0, None)
        print("bwrap --version:", r.stdout.strip())                    # m-3: row 1's evidence
        print(f"row 1 evidence: rc={r.exit} stderr={evidence(r.stderr, scratch)}")       # addendum 8 (q-2)
        return r.exit == 0 and r.stdout.startswith("bubblewrap ")

    def _row_lean(self, scratch: Path, toolchain: Path | None = None, elaborate_mb: int | None = None) -> bool:
        if toolchain is None:                                          # addendum 10 (k-1): given, never guessed
            print("row 2 evidence: no toolchain was given to the self-check")
            return False
        tc = Path(toolchain)
        tcr = tc.resolve()                                             # addendum 9 (r-1): exec the path that is bound
        lean = tcr / "bin" / "lean"
        try:
            interp = elf_interpreter(lean)                             # read from the header bytes, never run
            interp_text = interp if interp is not None else "none named"
        except OSError as e:                                           # addendum 10 (3): unreadable, said so
            interp, interp_text = None, f"unreadable ({type(e).__name__})"
        bound = [Path(d).resolve() for d in _SYSTEM_DIRS if Path(d).exists()] + [tcr]
        interp_bound = interp is not None and any(Path(interp).resolve().is_relative_to(b) for b in bound)
        print(f"row 2 path: tc_resolved_equal={tc == tcr} lean_is_link={lean.is_symlink()} "
              f"interp={evidence(interp_text, scratch)} interp_bound={interp_bound}")   # addendum 9 (r-1), 10 (3)
        r = self._probe([str(lean), "--version"], scratch, ro=(tcr,), memory_mb=4096)   # addendum 2: the gate
        print("lean --version:", r.stdout.strip())                     # m-3: row 2's evidence
        print(f"row 2 evidence (memory_mb 4096, the gate): rc={r.exit} stdout={evidence(r.stdout.strip(), scratch)} "
              f"stderr={evidence(r.stderr, scratch)}")                  # addendum 8 (q-2)
        try:                                                           # addendum 8 (d-1): printed only, never decides
            d = self._probe([str(lean), "--version"], scratch, ro=(tcr,), memory_mb=16384)
            print(f"row 2 diagnostic (memory_mb 16384, printed only): rc={d.exit} "
                  f"stdout={evidence(d.stdout.strip(), scratch)} stderr={evidence(d.stderr, scratch)}")
        except Exception as e:
            print(f"row 2 diagnostic (memory_mb 16384, printed only): raised {type(e).__name__}")
        gate = r.exit == 0 and policy.PINNED_TOOLCHAIN.rsplit(":v", 1)[-1] in r.stdout
        if elaborate_mb is None:                                       # addendum 12 (2): the caller gives the limit
            print("row 2 elaboration: no memory limit was given to the self-check")
            return False
        marker, module = scratch.resolve() / "elab_ran", scratch.resolve() / "Elab.lean"
        text = gated_text(f'#eval show IO Unit from do\n  IO.FS.writeFile "{marker}" "r"\n')   # g-1: our Lean, gated
        module.write_text(text, encoding="utf-8")
        e = self._probe([str(lean), str(module)], scratch, ro=(tcr,), memory_mb=elaborate_mb, timeout=120.0)
        print(f"row 2 elaboration (memory_mb {elaborate_mb}): rc={e.exit} marker={marker.exists()} "
              f"stderr={evidence(e.stderr, scratch)}")                  # addendum 12 (2): Lean reaches its module
        return gate and e.exit == 0 and marker.exists()

    def _row_ro(self, scratch: Path) -> bool:
        ro = scratch.parent / "ro_root"
        ro.mkdir(exist_ok=True)
        (ro / "sentinel").write_text("s")
        ran = scratch.resolve() / "ran"                                  # addendum 3 (iii): the probe ran
        r = self._probe(["/bin/sh", "-c", f"echo r > {ran}; echo x > {ro}/sentinel; echo y > {ro}/new"], scratch,
                        ro=(ro,))
        print(f"row 3 evidence: rc={r.exit} ran={ran.exists()} stderr={evidence(r.stderr, scratch)}")   # (q-2)
        return ran.exists() and r.exit != 0 and (ro / "sentinel").read_text() == "s" and not (ro / "new").exists()

    def _row_net(self, scratch: Path) -> bool:
        srv = socket.socket()
        srv.bind(("127.0.0.1", 0))
        srv.listen(1)
        srv.settimeout(0.5)
        port, seen = srv.getsockname()[1], []

        def _accept():
            try:
                c, _ = srv.accept()
                seen.append(1)
                c.close()
            except OSError:
                pass

        t = threading.Thread(target=_accept, daemon=True)
        t.start()
        ran = scratch.resolve() / "ran"                                  # addendum 3 (iii): the probe ran
        code = (f"import socket\nopen({str(ran)!r}, 'w').write('r')\n"
                f"socket.create_connection(('127.0.0.1', {port}), 1)\n")
        r = self._probe(["/usr/bin/python3", "-I", "-c", code], scratch)
        t.join(2)
        srv.close()
        print(f"row 4 evidence: rc={r.exit} ran={ran.exists()} connections={len(seen)} "
              f"stderr={evidence(r.stderr, scratch)}")                  # addendum 8 (q-2)
        return ran.exists() and r.exit != 0 and not seen

    def _row_survivor(self, scratch: Path) -> bool:
        ran = scratch.resolve() / "ran"                                  # addendum 3 (iii): the probe ran
        r = self._probe(["/bin/sh", "-c", f"echo r > {ran}; setsid /bin/sleep 30 & exit 0"], scratch)
        print(f"row 5 evidence: rc={r.exit} ran={ran.exists()} no_survivor={r.no_survivor} "
              f"inode_read={getattr(self, 'last_inode_read', False)} "  # addendum 9 (r-2)
              f"inode_why={_dash(getattr(self, 'last_inode_why', None), repr)} "          # B-3r5
              f"read_bytes={_dash(getattr(self, 'last_read_bytes', None), str)} "
              f"select_wait_s={_dash(getattr(self, 'last_select_wait_s', None), lambda w: f'{w:.2f}')} "
              f"stderr={evidence(r.stderr, scratch)}")                  # addendum 8 (q-2)
        return ran.exists() and r.no_survivor

    def _row_env(self, scratch: Path) -> bool:
        # addendum 9 (r-3, bb's p-3): the probe lists the names inside and compares PWD with the scratch INSIDE; it
        # prints each name as "N:<name>" and PWD only as PWD=scratch, PWD=other or PWD=absent, never a value
        code = ("import os\n"
                "for n in sorted(os.environ):\n"
                "    print('N:' + n)\n"
                "p = os.environ.get('PWD')\n"
                f"print('PWD=absent' if p is None else 'PWD=scratch' if p == {str(scratch.resolve())!r} else "
                "'PWD=other')\n")
        r = self._probe(["/usr/bin/python3", "-I", "-c", code], scratch)
        lines = r.stdout.splitlines()
        names = {ln[2:] for ln in lines if ln.startswith("N:")}
        pwd = next((ln for ln in lines if ln.startswith("PWD=")), "PWD=unread")
        pwd_code = {"PWD=scratch": "S", "PWD=other": "O", "PWD=absent": "A"}.get(pwd, "U")   # addendum 10 (k-3)
        print(f"row 6 evidence: rc={r.exit} names={sorted(names)} pwd={pwd} pwd_code={pwd_code} "
              f"stderr={evidence(r.stderr, scratch)}")                  # addendum 8 (d-2), 9 (r-3): no value printed
        plan = {"PATH", "HOME", "LANG", "TZ"}
        return r.exit == 0 and (names == plan or (names == plan | {"PWD"} and pwd == "PWD=scratch"))

    def _row_credentials(self, scratch: Path) -> bool:
        # addendum 5, e-2: the runner's home and workspace, read outside, must be absent inside (counts only)
        outside = [str(Path.home()), os.environ.get("GITHUB_WORKSPACE") or os.getcwd()]
        code = ("import os, pathlib\n"
                "names = [k for k in os.environ if k in ('GITHUB_TOKEN', 'ACTIONS_RUNTIME_TOKEN', "
                "'ACTIONS_ID_TOKEN_REQUEST_URL', 'ACTIONS_ID_TOKEN_REQUEST_TOKEN') or 'TOKEN' in k.upper() "
                "or 'SECRET' in k.upper()]\n"
                "files = [p for p in (pathlib.Path.home() / '.git-credentials', "
                "pathlib.Path(os.environ.get('XDG_CONFIG_HOME', str(pathlib.Path.home() / '.config'))) / 'git' / "
                "'credentials') if p.exists()]\n"
                # addendum 4 (vii): a walk that follows no link and skips /proc, /sys, /dev and the image's /usr
                "skip = {'/proc', '/sys', '/dev', '/usr'}\n"
                "extra = []\n"
                "for top, dirs, fs in os.walk('/', followlinks=False):\n"
                "    dirs[:] = [d for d in dirs if os.path.join(top, d) not in skip]\n"
                "    if os.path.basename(top) == '.git' and 'config' in fs:\n"
                "        text = open(os.path.join(top, 'config'), errors='replace').read()\n"
                "        extra += ['x'] if 'extraheader' in text else []\n"
                f"away = [p for p in {outside!r} if os.path.exists(p)]\n"
                "print(len(names), len(files), len(extra), len(away))\n")
        r = self._probe(["/usr/bin/python3", "-I", "-c", code], scratch, timeout=120.0)
        print(f"row 7 evidence: rc={r.exit} counts={r.stdout.split()[:4]}")   # addendum 8: names and counts only
        return r.exit == 0 and r.stdout.split() == ["0", "0", "0", "0"]


def live_scan_probe(seconds: int, scratch: Path) -> dict:
    """z-1: a confined sleep; the holders of its namespace inode are counted 1 s after the start, while it lives, and
    again after it ends. Both readings go through the one spawn."""
    seen: dict = {"while_alive": 0, "after": None, "inode": None}

    def _alive(inode):
        seen["inode"] = inode
        time.sleep(1)
        seen["while_alive"] = len(pidns_holders(inode))

    BwrapBackend()._probe(["/bin/sleep", str(seconds)], scratch, timeout=seconds + 30.0, on_started=_alive)
    time.sleep(0.2)
    seen["after"] = len(pidns_holders(seen["inode"])) if seen["inode"] is not None else None
    return seen
