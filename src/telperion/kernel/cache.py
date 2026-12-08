"""The build cache of `prove --kernel` (K-4 K4-3; K4_SHEET v0.4 section 3; K4_3_NOTE v0.1 8d1ecc6f; bb's review
085bb49a, r-1..r-4). Off by default; there is no verdict cache, and every KERNEL_CHECKED comes from a replay in the
same run (D-K4-1).

What it holds: the build of ONE module, the Cert (C-1). Stmt and Tie are built fresh from the run's own text, every
run. An entry is `<key>.entry` in the user's cache directory: one JSON header line (cache_version, the key, the key's
parts, each file's name, length and sha256, a UTC date) and then the files' bytes. The files are every file a Cert
build leaves and a later import of that module reads: `<module>.olean` alone. A Cert is a plain Lean file (validate
refuses a `module` header), `lean -o` writes the .olean only, and the K-2 block record shows exactly one file in a
build folder (run_20261203T233226Z, out/s1/TpS1a/build: TpS1a.olean).

Why serving a cached Cert is sound (r-4): the replay copies the goal's three oleans and re-checks every declaration in
them in the kernel, and AUDIT reads main's axioms from that replay. A Cert olean from the cache is replayed like any
untrusted module, so a forged or stale entry is either a proof the kernel accepts under clean axioms, or it is rejected
(rows 8, 11, 11b, 12) and C-2 discards the run and re-runs it cold. The cache skips the Cert's elaboration, never its
kernel check. C-1 suffices because the Stmt's name carries this run's fresh <rand>, drawn after any entry was written,
so nothing in an entry can name, shadow or re-declare this run's statement; an attempt is a clash at the Tie's import,
a failed build, and so C-2.

Not code-neutral (r-1): Lean LOADS a cached olean when it builds the Tie, and an olean carries what its module
registered (notation, macros, elaborators, attributes, instances). The cache directory must be yours alone, because
Lean loads what is in it. So the directory is checked (a real directory, not a symlink, owned by you, mode exactly
0700) when the cache is opened AND again before every read, and an entry is read only if it is a regular file owned by
you, opened without following a symlink. Anything else is a corrupted entry: marked bad, a miss. A limit, stated: the
directory check and the open are two steps by path; with the directory yours and mode 0700 this needs a writable parent
to exploit, and the owner check on the opened file still applies. No error from the cache's own file work leaves this
module: a read that fails is a miss, a store that fails is False (bb f-2). A platform without O_NOFOLLOW refuses the
cache (bb n-1).

This module imports the standard library only."""
from __future__ import annotations

import hashlib
import json
import os
import stat
import tempfile
import time

CACHE_VAR = "TELPERION_KERNEL_CACHE"
#: Bump by hand when build_module's options change (BUILD_ARGV below, pinned by a test beside this value).
CACHE_VERSION = 1
#: checks/build.build_module's command, as a shape: a change here without a CACHE_VERSION bump fails a test.
BUILD_ARGV = ("env", "LEAN_PATH=<search>", "<lean>", "[--memory=N]", "-R", "<src dir>", "-o", "<build>/<module>.olean",
              "<src dir>/<module>.lean")
#: The files of one entry, by suffix after the module name (r-3).
CERT_FILES = (".olean",)


def key(cert_text: str, toolchain: str, env_digest: str, lean_sha256: str, version: int = CACHE_VERSION) -> str:
    """sha256 over the length-prefixed parts (8-byte big-endian length, then the bytes)."""
    h = hashlib.sha256()
    for part in (cert_text, toolchain, env_digest, lean_sha256, str(int(version))):
        b = part.encode("utf-8")
        h.update(len(b).to_bytes(8, "big"))
        h.update(b)
    return h.hexdigest()


def check_dir(path: str) -> str | None:
    """None if `path` is a usable cache directory (a real directory, not a symlink, owned by you, mode 0700); else why
    not."""
    try:
        st = os.lstat(path)
    except OSError as exc:
        return f"{path!r} cannot be read ({exc.strerror})"
    if stat.S_ISLNK(st.st_mode):
        return f"{path!r} is a symlink"
    if not stat.S_ISDIR(st.st_mode):
        return f"{path!r} is not a directory"
    if st.st_uid != os.getuid():
        return f"{path!r} is not owned by you"
    if stat.S_IMODE(st.st_mode) != 0o700:
        return f"{path!r} has mode {oct(stat.S_IMODE(st.st_mode))}, not 0o700"
    return None


_fstat = os.fstat                                       # a seam for the foreign-owner test


def _utc() -> str:
    return time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())


class Cache:
    """One opened cache directory."""

    def __init__(self, path: str):
        self.path = path

    def entry(self, k: str) -> str:
        return os.path.join(self.path, f"{k}.entry")

    def mark_bad(self, k: str) -> None:
        """Move the entry aside so it is never served again; the cache never deletes. The aside name is
        `<entry>.bad-<UTC second>`, or that stamp followed by -1, -2, ..., the first that is free (K4-5d, bb Q-7: a
        second mark_bad of one key in the same second used to replace the first aside file). Nothing is replaced: the
        entry (a file or a symlink) is hard-linked to the free name and its own name then removed, so its bytes stay
        under the aside name; an entry that cannot be hard-linked (a directory) is renamed to a name found free."""
        src = self.entry(k)
        stamp = f"{src}.bad-{_utc()}"
        for i in range(10_000):
            dst = stamp if i == 0 else f"{stamp}-{i}"
            if os.path.lexists(dst):
                continue
            try:
                os.link(src, dst, follow_symlinks=False)
            except FileExistsError:
                continue
            except OSError:                             # not linkable (a directory), or gone: a rename to the name
                try:                                    # found free above
                    os.rename(src, dst)
                except OSError:
                    pass
                return
            try:
                os.unlink(src)
            except OSError:
                pass
            return

    def get(self, k: str, parts: dict) -> dict | None:
        """{suffix: bytes} for a valid entry, or None (a miss). A present but invalid entry is marked bad (r-1, r-3)."""
        if check_dir(self.path) is not None:            # r-1: at every read, before any entry is read
            return None
        try:
            fd = os.open(self.entry(k), os.O_RDONLY | os.O_NOFOLLOW)
        except FileNotFoundError:
            return None
        except OSError:                                 # a symlink entry (ELOOP), or unreadable
            self.mark_bad(k)
            return None
        try:
            st = _fstat(fd)
            if not stat.S_ISREG(st.st_mode) or st.st_uid != os.getuid():   # a directory, a device, not yours
                data = None
            else:
                with os.fdopen(os.dup(fd), "rb") as fh:
                    data = fh.read()
        except OSError:
            data = None
        finally:
            os.close(fd)
        if data is None:
            self.mark_bad(k)
            return None
        files = _parse(data, k, parts)
        if files is None:
            self.mark_bad(k)
        return files

    def put(self, k: str, parts: dict, files: dict) -> bool:
        """Write the entry atomically (a temporary file in the same directory, fsync, os.replace). False if not."""
        if check_dir(self.path) is not None or set(files) != set(CERT_FILES):
            return False
        names = sorted(files)
        header = {"cache_version": CACHE_VERSION, "key": k, "parts": parts, "date": _utc(),
                  "files": [{"name": n, "length": len(files[n]), "sha256": hashlib.sha256(files[n]).hexdigest()}
                            for n in names]}
        try:
            fd, tmp = tempfile.mkstemp(dir=self.path, prefix=".tmp-")
            with os.fdopen(fd, "wb") as fh:
                fh.write(json.dumps(header, sort_keys=True).encode("utf-8") + b"\n")
                for n in names:
                    fh.write(files[n])
                fh.flush()
                os.fsync(fh.fileno())
            os.replace(tmp, self.entry(k))
        except OSError:
            return False
        return True


def _parse(data: bytes, k: str, parts: dict) -> dict | None:
    """The files of an entry whose header matches (`k`, `parts`, CACHE_VERSION, CERT_FILES) and whose bytes match
    every recorded length and sha256; else None."""
    nl = data.find(b"\n")
    if nl < 0:
        return None
    try:
        h = json.loads(data[:nl].decode("utf-8"))
        if (h["cache_version"] != CACHE_VERSION or h["key"] != k or h["parts"] != parts
                or [f["name"] for f in h["files"]] != sorted(CERT_FILES)):
            return None
        out, pos = {}, nl + 1
        for f in h["files"]:
            b = data[pos:pos + int(f["length"])]
            if len(b) != int(f["length"]) or hashlib.sha256(b).hexdigest() != f["sha256"]:
                return None
            out[f["name"]] = b
            pos += len(b)
        if pos != len(data):
            return None
        return out
    except (ValueError, KeyError, TypeError, UnicodeDecodeError):
        return None


def open_cache() -> tuple[Cache | None, str | None, str | None]:
    """(the Cache or None, the state "on" | "refused" | None (unset: off), why refused)."""
    raw = os.environ.get(CACHE_VAR)
    if raw is None:
        return None, None, None
    if not hasattr(os, "O_NOFOLLOW"):
        return None, "refused", "this platform has no O_NOFOLLOW (an entry must open without following a symlink)"
    if not raw or not os.path.isabs(raw):
        return None, "refused", f"{CACHE_VAR} must be an absolute path, not {raw[:80]!r}"
    why = check_dir(raw)
    if why is not None:
        return None, "refused", why
    return Cache(raw), "on", None
