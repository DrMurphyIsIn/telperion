"""One kernel check at a time per user and per TELPERION_HOME (K-4 K4-4; K4_SHEET v0.4 section 4; K4_4_NOTE v0.2
65c74a28; bb's reviews daa56a42 and 1742bd7a).

The lock is `$TELPERION_HOME/kernel.lock` (TELPERION_HOME defaults to ~/.telperion, as for the ledger), held with
`fcntl.flock(LOCK_EX | LOCK_NB)`. An flock belongs to an open file description and is freed when the last process
holding that description closes it or dies. It is advisory: `prove --kernel` (one goal or `--goals`) and the MCP tool
prove_kernel take it; the other commands that run Lean do not.

- The directory is created 0700 if absent; it must be yours, not a symlink, and not writable by group or others. The
  file is opened with O_NOFOLLOW, mode 0600, and must be a regular file of yours. Anything else refuses (LockRefused).
- The descriptor is non-inheritable: a Lean process never receives it. The MCP worker receives it on purpose
  (pass_fds), so that a server killed mid-call does not free the lock while the worker lives (bb r-1).
- `cli_lock()` is the CLI's policy: one try, then (when TELPERION_KERNEL_LOCK_WAIT, digits only, 0 to 86400, default
  600, allows) one stderr line and a poll every 0.5 s up to the bound; then LockRefused. A bad value of the variable
  also refuses. The pipeline turns a refusal into the set-up's INFRA (row 3b, exit 9).

Standard library only."""
from __future__ import annotations

import errno
import fcntl
import os
import re
import stat
import sys
import time

LOCK_NAME = "kernel.lock"
WAIT_VAR = "TELPERION_KERNEL_LOCK_WAIT"
DEFAULT_WAIT = 600
MAX_WAIT = 86400
BUSY = "another kernel check is running"


class LockRefused(ValueError):
    """The lock was not taken: busy (after any wait), unusable, or a bad wait setting."""


def lock_dir() -> str:
    home = os.environ.get("TELPERION_HOME")
    return home if home else os.path.join(os.path.expanduser("~"), ".telperion")


def open_lock() -> int:
    """The lock file's descriptor (not locked yet), or LockRefused."""
    d = lock_dir()
    try:
        os.makedirs(d, mode=0o700, exist_ok=True)
        st = os.lstat(d)
    except OSError as exc:
        raise LockRefused(f"the kernel lock is unusable: {d!r} cannot be made ({exc.strerror})") from None
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        raise LockRefused(f"the kernel lock is unusable: {d!r} is not a directory (or is a symlink)")
    if st.st_uid != os.getuid() or st.st_mode & 0o022:
        raise LockRefused(f"the kernel lock is unusable: {d!r} is not yours alone (owner, or group/other-writable)")
    path = os.path.join(d, LOCK_NAME)
    try:
        fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    except OSError as exc:
        raise LockRefused(f"the kernel lock is unusable: {path!r} cannot be opened ({exc.strerror})") from None
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode) or st.st_uid != os.getuid():
        os.close(fd)
        raise LockRefused(f"the kernel lock is unusable: {path!r} is not a regular file of yours")
    return fd


def try_lock(fd: int) -> bool:
    """One non-blocking try on `fd`: True, False if busy; LockRefused (K4-4b, bb m-2) on any other error of flock."""
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True
    except OSError as exc:
        if exc.errno in (errno.EWOULDBLOCK, errno.EAGAIN, errno.EACCES):
            return False
        raise LockRefused(f"the kernel lock is unusable: flock failed ({exc.strerror})") from None


def _try_or_close(fd: int) -> bool:
    """try_lock, closing `fd` when it refuses."""
    try:
        return try_lock(fd)
    except LockRefused:
        os.close(fd)
        raise


class Held:
    """A taken lock; `release()` closes this process's descriptor."""

    def __init__(self, fd: int):
        self.fd = fd

    def release(self) -> None:
        if self.fd is not None:
            try:
                os.close(self.fd)
            finally:
                self.fd = None


def try_take() -> Held | None:
    """MCP's policy: one try; None if busy. LockRefused if unusable."""
    fd = open_lock()
    if _try_or_close(fd):
        return Held(fd)
    os.close(fd)
    return None


def read_wait() -> int:
    raw = os.environ.get(WAIT_VAR)
    if raw is None:
        return DEFAULT_WAIT
    if not re.fullmatch(r"[0-9]+", raw) or int(raw) > MAX_WAIT:
        raise LockRefused(f"{WAIT_VAR} must be an integer from 0 to {MAX_WAIT} (seconds), not {raw[:40]!r}")
    return int(raw)


def cli_lock(poll: float = 0.5) -> Held:
    """The CLI's policy (module docstring). LockRefused when it cannot be taken within the bound."""
    wait = read_wait()
    fd = open_lock()
    if _try_or_close(fd):
        return Held(fd)
    if wait:
        print(f"telperion: {BUSY}; waiting up to {wait} s", file=sys.stderr)
        end = time.monotonic() + wait
        while time.monotonic() < end:
            time.sleep(min(poll, max(0.0, end - time.monotonic())))
            if _try_or_close(fd):
                return Held(fd)
    os.close(fd)
    raise LockRefused(f"{BUSY} (waited {wait} s)" if wait else BUSY)
