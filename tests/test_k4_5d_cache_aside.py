"""K-4 K4-5d (bb's runner v1 review 4b44bb5e, Q-7): Cache.mark_bad never replaces an earlier aside file. At 36c2102..
09903cc it renamed the entry to `<key>.entry.bad-<UTC second>` with os.replace, so a second mark_bad of one key in the
same second replaced the first .bad- file: "the cache never deletes" was false there. Now the aside name is the stamp,
or the stamp with -1, -2, ... after it, whichever is free, and the entry is moved there without replacing anything
(a hard link then the entry's own name removed, for a file or a symlink; a rename to the free name otherwise). No Lean."""
from __future__ import annotations

import os

import pytest


def _c():
    import importlib
    return importlib.import_module("telperion.kernel.cache")


@pytest.fixture
def cache(tmp_path, monkeypatch):
    d = tmp_path / "cache"
    d.mkdir()
    os.chmod(d, 0o700)
    C = _c()
    monkeypatch.setattr(C, "_utc", lambda: "20261207T000000Z")          # every mark_bad in "the same second"
    return C.Cache(str(d)), d


def asides(d, k):
    return sorted(p.name for p in d.iterdir() if p.name.startswith(f"{k}.entry.bad-"))


@pytest.mark.parametrize("times", [2, 3])
def test_mark_bad_twice_in_one_second_keeps_both(cache, times):
    c, d = cache
    k = "a" * 64
    for i in range(times):
        (d / f"{k}.entry").write_bytes(f"entry {i}".encode())
        c.mark_bad(k)
        assert not (d / f"{k}.entry").exists()
    names = asides(d, k)
    stamp = f"{k}.entry.bad-20261207T000000Z"
    assert names == sorted([stamp] + [f"{stamp}-{i}" for i in range(1, times)])
    assert sorted((d / n).read_bytes() for n in names) == sorted(f"entry {i}".encode() for i in range(times))


def test_mark_bad_a_directory_entry_twice(cache):
    c, d = cache
    k = "b" * 64
    for i in range(2):
        (d / f"{k}.entry").mkdir()
        (d / f"{k}.entry" / "inside").write_text(str(i))
        c.mark_bad(k)
        assert not (d / f"{k}.entry").exists()
    names = asides(d, k)
    assert len(names) == 2 and sorted((d / n / "inside").read_text() for n in names) == ["0", "1"]
