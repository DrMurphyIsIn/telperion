"""The landrun-compatible front for the door (Track B, B-3; the sandbox note's section 4): its mapping only.

Comparator runs its children through the program COMPARATOR_LANDRUN names, with landrun's flags. This module maps those
flags onto the door's terms: `--ro P` and `--rox P` become read-only roots, `--rw P` and `--rwx P` writable places,
`--env NAME=VALUE` an allowed variable, and everything after the first `--` is the command, kept exactly, later `--`
included. It has no caller in B-3; the island replay (P1) and prove2me (P14) use it in B-4. It runs nothing.

B-2b (bb's door-controls ruling (2)): it also holds the door's read-back of a run's output, `read_output` (reached
through `confine.read_output`), a descriptor walk that opens nothing by a followed link and reads no environment.
"""
from __future__ import annotations

import errno
import os
import stat
from pathlib import Path

#: B-2b (r-7): the errno of a failed walk step, mapped to its why; any other errno is "unreadable".
_ERRNO_WHY = {errno.ENOENT: "missing", errno.ELOOP: "a symbolic link", errno.ENOTDIR: "not a regular file"}


def _output_refused(name, why: str):
    from .confine import ConfineRefused
    return ConfineRefused("F-OUTPUT", name=str(name), why=why)

_RO = ("--ro", "--rox")
_RW = ("--rw", "--rwx")


def landrun_to_door(args: list[str]) -> dict:
    """{"ro": [...], "rw": [...], "env": {...}, "argv": [...]} from landrun's command line."""
    out: dict = {"ro": [], "rw": [], "env": {}, "argv": []}
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--":
            out["argv"] = list(args[i + 1:])
            break
        if a in _RO + _RW + ("--env",):
            if i + 1 >= len(args):
                raise ValueError(f"{a} needs a value")
            v = args[i + 1]
            if a in _RO:
                out["ro"].append(v)
            elif a in _RW:
                out["rw"].append(v)
            else:
                name, sep, value = v.partition("=")
                if not sep or not name:
                    raise ValueError(f"--env needs NAME=VALUE, not {v!r}")
                out["env"][name] = value
            i += 2
            continue
        raise ValueError(f"an unknown landrun flag: {a!r}")
    return out


def _openat(name: str, flags: int, dir_fd: int) -> int:
    return os.open(name, flags, dir_fd=dir_fd)


def _is_link(name: str, dir_fd: int) -> bool:
    """Whether `name` under `dir_fd` is a symbolic link, by lstat; False when it cannot be read."""
    try:
        return stat.S_ISLNK(os.stat(name, dir_fd=dir_fd, follow_symlinks=False).st_mode)
    except OSError:
        return False


def output_parts(relpath) -> list[str]:
    """The components of a relative output path, or F-OUTPUT "not a relative path": a str, not absolute, with no
    empty, `.` or `..` component and no NUL."""
    if not isinstance(relpath, str) or not relpath or relpath.startswith("/") or "\0" in relpath:
        raise _output_refused(relpath, "not a relative path")
    parts = relpath.split("/")
    if any(x in ("", ".", "..") for x in parts):
        raise _output_refused(relpath, "not a relative path")
    return parts


def read_output(scratch: Path, relpath: str, max_bytes: int):
    """B-2b: open a run's output `relpath` under `scratch` for reading, and return that open file (binary).

    Each directory component is opened by openat with O_NOFOLLOW|O_DIRECTORY, the file with O_NOFOLLOW|O_NONBLOCK (a
    FIFO never blocks the open); fstat on that same descriptor must show a regular file of at most `max_bytes`. The
    descriptor returned is the one fstat read, so nothing is re-opened by name. Every failure is F-OUTPUT with a why
    from OUTPUT_WHY."""
    parts = output_parts(relpath)
    try:
        fd = os.open(Path(scratch), os.O_RDONLY | os.O_DIRECTORY)
    except OSError:
        raise _output_refused(relpath, "unreadable") from None
    try:
        for i, part in enumerate(parts):
            last = i == len(parts) - 1
            flags = os.O_RDONLY | os.O_NOFOLLOW | (os.O_NONBLOCK if last else os.O_DIRECTORY)
            try:
                nxt = _openat(part, flags, fd)
            except OSError as exc:
                why = _ERRNO_WHY.get(exc.errno, "unreadable")
                if why == "not a regular file" and _is_link(part, fd):   # macOS: ENOTDIR for a linked directory
                    why = "a symbolic link"
                raise _output_refused(relpath, why) from None
            os.close(fd)
            fd = nxt
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise _output_refused(relpath, "not a regular file")
        if st.st_size > max_bytes:
            raise _output_refused(relpath, "over its size limit")
        os.set_blocking(fd, True)
        f = os.fdopen(fd, "rb")
        fd = -1
        return f
    finally:
        if fd >= 0:
            os.close(fd)
