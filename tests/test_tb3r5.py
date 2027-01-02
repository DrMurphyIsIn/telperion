"""Track B, B-3r5 (sheet v0.2; RED expectation v0.2a): the self-check's row-5 diagnostic.

_spawn records, for each run, why the pid-namespace inode was not read (one value of a closed set, branched by step),
the byte count of an empty or unparsed read, and the select's wait; a run with no --info-fd has all three None. Row 5's
evidence line prints them. The verdict does not change: an unread inode is a survivor (fail-safe). "form" (JSON that is
not an object) is now caught [BC]: the run reaches the watch loop and the survivor scan.

On fakes only (test_tb3_backend's fake Popen and fake /proc); nothing starts bwrap.
"""
from __future__ import annotations

import errno
import os


from telperion import confine as C
from telperion import confine_bwrap as B
from test_tb3_backend import _InfoProc, _fake_ns

LIMITS = C.Limits(memory_mb=16384, processes=64, file_mb=64, scratch_mb=256)


class _RawProc(_InfoProc):
    """As _InfoProc, but writes `raw` bytes (not JSON of `info`) to the --info-fd; counts wait()."""
    info = None
    raw = b""
    waits = 0

    def __init__(self, argv, **kw):
        super().__init__(argv, **kw)
        if type(self).raw:
            os.write(kw["pass_fds"][0], type(self).raw)

    def wait(self):
        type(self).waits += 1
        return 0


def _proc(raw=b"", info=None):
    return type("P", (_RawProc,), {"raw": raw, "info": info, "made": [], "waits": 0})


def _run(tmp_path, monkeypatch, proc, backend=None):
    monkeypatch.setattr(B.subprocess, "Popen", proc)
    b = backend or B.BwrapBackend()
    r = b._spawn(["bwrap", "--chdir", str(tmp_path), "--", "true"], tmp_path, 5.0, LIMITS)
    return b, r


def _unread(b, r):
    assert r.no_survivor is False and b.last_inode_read is False, (r, b.last_inode_why)


def test_W1_select_timeout(tmp_path, monkeypatch):
    monkeypatch.setattr(B.select, "select", lambda r, w, x, t: ([], [], []))
    b, r = _run(tmp_path, monkeypatch, _proc())
    assert b.last_inode_why == "select timeout" and b.last_read_bytes is None
    assert isinstance(b.last_select_wait_s, float)
    _unread(b, r)


def test_W2_read_raising(tmp_path, monkeypatch):
    def read(fd, n):
        raise OSError(errno.EIO, "planted")
    monkeypatch.setattr(B.os, "read", read)
    b, r = _run(tmp_path, monkeypatch, _proc())
    assert b.last_inode_why == "read EIO"
    _unread(b, r)


def test_W3_empty_read(tmp_path, monkeypatch):
    """The fake writes nothing and _spawn closes its end, so select is ready at EOF and the read is b"" (today's
    test_a9_r2 unread row is this case, not a timeout)."""
    b, r = _run(tmp_path, monkeypatch, _proc())
    assert b.last_inode_why == "empty read" and b.last_read_bytes == 0
    _unread(b, r)


def test_W4_parse(tmp_path, monkeypatch):
    b, r = _run(tmp_path, monkeypatch, _proc(raw=b"{not json"))
    assert b.last_inode_why == "parse" and b.last_read_bytes == 9
    _unread(b, r)


def test_W5_form_is_caught_and_the_run_is_watched(tmp_path, monkeypatch):
    """[BC] (r-2): JSON that is not an object used to raise TypeError out of _spawn, before the watch loop."""
    proc = _proc(raw=b"[1, 2]")
    b, r = _run(tmp_path, monkeypatch, proc)
    assert b.last_inode_why == "form"
    assert isinstance(r, C.ConfinedResult) and proc.waits == 1
    _unread(b, r)


def test_W6_no_child_pid(tmp_path, monkeypatch):
    b, r = _run(tmp_path, monkeypatch, _proc(raw=b'{"x": 1}'))
    assert b.last_inode_why == "no child-pid"
    _unread(b, r)


def test_W7_stat_raising_is_planted(tmp_path, monkeypatch):
    """r-b: the fake /proc holds 4242 only, so child-pid 5151 is an ENOENT there; no host /proc is read."""
    _fake_ns(tmp_path, monkeypatch)
    b, r = _run(tmp_path, monkeypatch, _proc(info={"child-pid": 5151}))
    assert b.last_inode_why == "stat ENOENT"
    _unread(b, r)


def test_W8_a_read_inode(tmp_path, monkeypatch):
    _fake_ns(tmp_path, monkeypatch)
    monkeypatch.setattr(B, "pidns_holders", lambda inode, proc_root=None: [])
    b, r = _run(tmp_path, monkeypatch, _proc(info={"child-pid": 4242}))
    assert b.last_inode_why == "" and b.last_read_bytes is None
    assert isinstance(b.last_select_wait_s, float) and b.last_select_wait_s >= 0
    assert b.last_inode_read is True and r.no_survivor is True, r


def _evidence(tmp_path, monkeypatch, capsys, why, nbytes, wait, read):
    def probe(self, argv, scratch, *a, **kw):
        self.last_inode_read, self.last_inode_why = read, why
        self.last_read_bytes, self.last_select_wait_s = nbytes, wait
        (scratch.resolve() / "ran").write_text("r")
        return C.ConfinedResult(exit=0, stdout="", stderr="", ended_by=None, no_survivor=read)
    monkeypatch.setattr(B.BwrapBackend, "_probe", probe)
    d = tmp_path / "5"
    d.mkdir(exist_ok=True)
    B.BwrapBackend()._row_survivor(d)
    return next(ln for ln in capsys.readouterr().out.splitlines() if ln.startswith("row 5 evidence:"))


def test_W9_no_select_leaves_all_three_none_and_nothing_stale(tmp_path, monkeypatch, capsys):
    """n-1 and r-a: on one backend, a read run, then a run with no --chdir (no --info-fd, no select)."""
    _fake_ns(tmp_path, monkeypatch)
    monkeypatch.setattr(B, "pidns_holders", lambda inode, proc_root=None: [])
    b, _r = _run(tmp_path, monkeypatch, _proc(info={"child-pid": 4242}))
    assert b.last_select_wait_s is not None
    monkeypatch.setattr(B.subprocess, "Popen", _proc())
    b._spawn(["bwrap", "--version"], tmp_path, 5.0, None)
    assert (b.last_inode_why, b.last_read_bytes, b.last_select_wait_s) == (None, None, None)
    line = _evidence(tmp_path, monkeypatch, capsys, None, None, None, False)
    assert "inode_why=- read_bytes=- select_wait_s=-" in line and "0.00" not in line, line


def test_W10_row5_prints_the_fields_in_order_and_no_path_or_pid(tmp_path, monkeypatch, capsys):
    line = _evidence(tmp_path, monkeypatch, capsys, "", None, 0.12, True)
    assert "inode_read=True inode_why='' read_bytes=- select_wait_s=0.12" in line, line
    line = _evidence(tmp_path, monkeypatch, capsys, "empty read", 0, 0.01, False)
    assert "inode_read=False inode_why='empty read' read_bytes=0 select_wait_s=0.01" in line, line
    assert str(tmp_path) not in line and "4242" not in line


def test_W11_the_whys_are_a_closed_set():
    assert B.INODE_WHY == frozenset({"select timeout", "select value", "read value", "empty read", "parse", "form",
                                     "no child-pid", "stat value", ""})
    assert B.INODE_WHY_PREFIXES == ("select ", "read ", "stat ")
    names = set(errno.errorcode.values()) | {"unknown"}                  # n-c: "unknown" allowed on purpose
    for why in ("read EIO", "stat ENOENT", "select EBADF", "stat unknown"):
        p = next(p for p in B.INODE_WHY_PREFIXES if why.startswith(p))
        assert why[len(p):] in names


def _raising_select(exc):
    def select(r, w, x, t):
        raise exc
    return select


def test_W12_select_raising_value_error_is_caught_and_the_run_watched(tmp_path, monkeypatch):
    """g-1: e.g. an fd at or past FD_SETSIZE; the 193f421f block caught it (fail-closed), so must the new read."""
    monkeypatch.setattr(B.select, "select", _raising_select(ValueError("filedescriptor out of range in select()")))
    proc = _proc()
    b, r = _run(tmp_path, monkeypatch, proc)
    assert b.last_inode_why == "select value" and isinstance(b.last_select_wait_s, float)   # n-e
    assert proc.waits == 1
    _unread(b, r)


def test_W13_select_raising_os_error_is_caught_and_the_run_watched(tmp_path, monkeypatch):
    monkeypatch.setattr(B.select, "select", _raising_select(OSError(errno.EBADF, "planted")))
    proc = _proc()
    b, r = _run(tmp_path, monkeypatch, proc)
    assert b.last_inode_why == "select EBADF" and isinstance(b.last_select_wait_s, float)   # n-e
    assert proc.waits == 1
    _unread(b, r)


def test_W14_stat_raising_value_error_is_caught_and_the_run_watched(tmp_path, monkeypatch):
    """g-1: a child-pid holding a NUL; os.stat raises ValueError ("embedded null byte")."""
    _fake_ns(tmp_path, monkeypatch)
    proc = _proc(info={"child-pid": "4\u00002"})
    b, r = _run(tmp_path, monkeypatch, proc)
    assert b.last_inode_why == "stat value"
    assert proc.waits == 1
    _unread(b, r)


def test_W15_read_raising_value_error_is_caught_and_the_run_watched(tmp_path, monkeypatch):
    """bb's ruling: g-1 (i) by construction; the 193f421f block caught a ValueError from os.read too."""
    def read(fd, n):
        raise ValueError("planted")
    monkeypatch.setattr(B.os, "read", read)
    proc = _proc()
    b, r = _run(tmp_path, monkeypatch, proc)
    assert b.last_inode_why == "read value"
    assert proc.waits == 1
    _unread(b, r)


def test_W16_a_recursion_error_in_the_parse_is_a_parse_and_the_run_watched(tmp_path, monkeypatch):
    """g-2, as ruled (f8e8d5d4): json.loads can raise RecursionError, not a ValueError, on deep nesting (seen on
    3.9.6; not seen within 4096 bytes on 3.14.6, so version-dependent). The raise is planted, so the row holds on any
    host and version: caught as "parse" with the byte count."""
    def loads(s, *a, **k):
        raise RecursionError("planted")
    monkeypatch.setattr(B.json, "loads", loads)
    proc = _proc(raw=b"[[[[")
    b, r = _run(tmp_path, monkeypatch, proc)
    assert b.last_inode_why == "parse" and b.last_read_bytes == 4
    assert proc.waits == 1
    _unread(b, r)
