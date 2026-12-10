"""G7-8f0 (G7_CLOSE_NOTE v0.1 DELTA_8f0 a433fea5; bb c8d62d2d way (2), fdd075d2 (a), (b)): the registered readings'
extracts live in a directory of their own, <island>/readings/, written only by `island read-inner`.

They were under replay/, which a recording removes whole, on pass and on fail: a replay recorded after read-inner left
its island self-reported, and read-inner on an island holding a stored record made `island check` refuse the extract
as an unexpected file in the archived evidence. Now no recording reaches readings/. read_inner makes it by a one-level
mkdir, refuses it as a symlink or a non-directory before writing anything, and creates its extract by exclusive create;
`island check` refuses a symlinked readings/ or extract before reading through it, and reports a file there that no
[inner] row names (left by a failed registry write, or by an entry removed in a reviewed diff) as a problem."""
from __future__ import annotations

import hashlib
import inspect
import json
import shutil
from pathlib import Path

import pytest

from k5_check_fixtures import island_doc
from test_islands import CHALLENGE_SHA, THEOREMS, _island
from test_k5_4a_islands import ISL_MODULE, _ext, _isl_doc, _synthetic

import telperion.missions.schema as SCH
from telperion import cli, islands

T0, T1 = THEOREMS
READER, LINE = "test-reader", "read: nothing inside (a test registration)"


def _object() -> bytes:
    """The demo island's statements-only object, every theorem at nothing inside."""
    doc = island_doc(THEOREMS, module=ISL_MODULE, source_sha256=CHALLENGE_SHA, inner=islands.INNER_NOTHING)
    return (json.dumps(doc) + "\n").encode()


def _read_inner(root: Path, theorem: str):
    return islands.read_inner(root, "demo", check_json=_object(), theorem=theorem, reader=READER, line=LINE,
                              date="2026-12-10")


def _snap(d: Path) -> dict:
    """readings/'s file list and each file's sha256."""
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(d.iterdir())}


def _demo(tmp_path, *, stored: bool) -> tuple[Path, Path]:
    root = _island(tmp_path / "repo", replay="default" if stored else None)
    return root, root / "islands" / "demo"


def _record(root: Path, tmp_path, doc=None):
    return islands.record_replay(root, "demo", date="2026-12-08", comparator_tag="v4.35.0",
                                 **_ext(tmp_path, _isl_doc() if doc is None else doc))


# ---------------------------------------------------------------- the place
def test_the_extract_is_written_under_readings_and_never_under_replay(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    r = _read_inner(root, T0)
    ex = d / "readings" / f"inner_{hashlib.sha256(T0.encode()).hexdigest()[:12]}.json"
    assert islands._extract_name(T0) == ex.relative_to(d).as_posix()
    assert hashlib.sha256(ex.read_bytes()).hexdigest() == r.extract_sha256
    assert not (d / "replay").exists()


# ---------------------------------------------------------------- recordings never touch readings/
def test_a_passing_recording_leaves_readings_byte_equal_and_the_island_verified(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    for t in THEOREMS:
        _read_inner(root, t)
    before = _snap(d / "readings")
    assert _record(root, tmp_path).verdict == "pass"
    assert _snap(d / "readings") == before and len(before) == len(THEOREMS)
    assert islands.island_problems(root, "demo") == [] and islands.status(root, "demo") == "verified"


def test_a_failing_recording_leaves_readings_byte_equal_and_the_readings_read(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    for t in THEOREMS:
        _read_inner(root, t)
    before, inner = _snap(d / "readings"), islands.load_island(root, "demo").inner
    bad = _isl_doc(vac=_synthetic(["V3FULL=inconclusive", "V4=PROBE_ONLY", "V9=UNDECLARED"]))
    assert _record(root, tmp_path, bad).verdict == "fail"
    assert _snap(d / "readings") == before
    isl = islands.load_island(root, "demo")
    assert isl.inner == inner and islands._inner_problems(root, isl) == []


def test_read_inner_on_a_stored_three_replays_record_keeps_it_verified(tmp_path, capsys):
    root, d = _demo(tmp_path, stored=True)
    assert islands.load_island(root, "demo").replay.source == ""          # the three-replays kind
    _read_inner(root, T0)
    assert islands.island_problems(root, "demo") == []
    capsys.readouterr()
    rc = cli.main(["island", "check", "demo", "--root", str(root)])
    assert rc == 0 and "SELF-REPORTED" not in capsys.readouterr().out


# ---------------------------------------------------------------- the directory is read_inner's alone
def test_readings_is_made_by_a_one_level_mkdir_only_and_a_missing_island_is_never_created(tmp_path):
    src = inspect.getsource(islands.read_inner)
    assert "READINGS_DIR).mkdir()" in src and "parents=" not in src
    root, _d = _demo(tmp_path, stored=False)
    with pytest.raises(islands.IslandError):
        islands.read_inner(root, "elsewhere", check_json=_object(), theorem=T0, reader=READER, line=LINE,
                           date="2026-12-10")
    assert not (root / "islands" / "elsewhere").exists()


# ---------------------------------------------------------------- symlinks: the directory and the file, read and write
def test_a_symlinked_readings_is_refused_at_read(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    _read_inner(root, T0)
    other = tmp_path / "elsewhere"
    shutil.copytree(d / "readings", other)
    shutil.rmtree(d / "readings")
    (d / "readings").symlink_to(other)
    probs = islands.island_problems(root, "demo")
    assert any("readings/ is a symlink" in p for p in probs), probs
    assert not any("its extract" in p for p in probs), probs          # nothing read through it


def test_a_symlinked_readings_is_refused_before_a_write(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    other = tmp_path / "elsewhere"
    other.mkdir()
    (d / "readings").symlink_to(other)
    toml = (d / "island.toml").read_bytes()
    with pytest.raises(islands.IslandError, match="readings/"):
        _read_inner(root, T0)
    assert list(other.iterdir()) == [] and (d / "island.toml").read_bytes() == toml


def test_a_symlinked_extract_is_refused_at_read(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    _read_inner(root, T0)
    ex = d / islands._extract_name(T0)
    copy = tmp_path / "copy.json"
    copy.write_bytes(ex.read_bytes())
    ex.unlink()
    ex.symlink_to(copy)
    probs = islands.island_problems(root, "demo")
    assert any(p.startswith(f"[inner] {T0!r}: its extract:") and "symlink" in p for p in probs), probs


def test_a_symlinked_extract_name_is_refused_before_a_write_even_with_the_same_bytes(tmp_path):
    root_a, d_a = _demo(tmp_path / "a", stored=False)
    _read_inner(root_a, T0)
    same = tmp_path / "same.json"
    same.write_bytes((d_a / islands._extract_name(T0)).read_bytes())
    root, d = _demo(tmp_path / "b", stored=False)
    (d / "readings").mkdir()
    (d / islands._extract_name(T0)).symlink_to(same)
    toml = (d / "island.toml").read_bytes()
    with pytest.raises(islands.IslandError, match="exists"):
        _read_inner(root, T0)
    assert (d / "island.toml").read_bytes() == toml and islands.load_island(root, "demo").inner == ()


# ---------------------------------------------------------------- an extract no [inner] row names: a problem
def test_an_unnamed_extract_is_left_reported_naming_the_retry_and_the_reviewed_diff(tmp_path, monkeypatch):
    root, d = _demo(tmp_path, stored=False)
    real = SCH.atomic_write_text

    def boom(*a, **k):
        raise OSError("planted: the registry write failed")
    monkeypatch.setattr(SCH, "atomic_write_text", boom)
    with pytest.raises(OSError):
        _read_inner(root, T0)
    monkeypatch.setattr(SCH, "atomic_write_text", real)
    name = Path(islands._extract_name(T0)).name
    probs = islands.island_problems(root, "demo")
    hit = [p for p in probs if p.startswith(f"readings/{name} is named by no [inner] entry")]
    assert len(hit) == 1 and "island read-inner" in hit[0] and "reviewed diff" in hit[0], probs
    assert (d / "readings" / name).exists()                             # left, never deleted
    _read_inner(root, T0)                                               # the retry completes it (G7-Ib)
    assert not any("named by no [inner] entry" in p for p in islands.island_problems(root, "demo"))


def test_a_second_registration_is_refused_and_writes_nothing(tmp_path):
    root, d = _demo(tmp_path, stored=False)
    _read_inner(root, T0)
    before = _snap(d / "readings")
    with pytest.raises(islands.IslandError, match="already"):
        _read_inner(root, T0)
    assert _snap(d / "readings") == before
