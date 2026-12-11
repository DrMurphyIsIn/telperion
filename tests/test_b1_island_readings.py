"""B-1 (arch B1_DELTA_NOTE v0.2, bdacc5d5; bb's review 059700bc): an island reading bound to what its reader read
(the island's commit, the challenge's sha256, the env, and on a check-built record the fingerprint), a stale reading
refused at recording with nothing written, the count of unread theorems in `island check` and `island list` under
both statuses, and the committed registry at the door.

RED rows, written before any code: each row names the note's row (section 3) and fails at fbdd1f17 for the reason in
that row's "today" column; each `..._control` passes today and after. R-9 is an OPEN row: it asserts today's
behaviour exactly and passes by design until the step that closes it."""
from __future__ import annotations

import hashlib
import json
import re
import shutil
from pathlib import Path

import pytest

from k5_check_fixtures import FP_ENV, FPRINT, register_readings
from telperion import cli, islands
from test_islands import CHALLENGE, CHALLENGE_SHA, COMMIT, ROOT, THEOREMS, _check_doc, _dump, _island, _log

T0, T1 = THEOREMS
READER = "test-reader"
OTHER_COMMIT = "ab" * 20
OTHER_SHA = "ab" * 32
OTHER_ENV = "8" * 64
ZZ = "zeta-zeros-v2"
COUNT = "theorems without a registered INNER reading: {n} of {m}"
OLD_LINE = "verified without an INNER reading: no reading of its statements is registered"
TAIL = "read it again, and remove this entry and its extract file in the same reviewed diff"
S57 = ("readings on a three-replays record are bound to the challenge's sha256 and the island's commit; their "
       "fingerprints and env are not compared with the record's, which come from another door")
JUDGED_AGAIN = ("A stored check-built record (one archived check object) is judged again by `island check` under the "
                "table of the Telperion that runs it, the uniform rule included")


# ---------------------------------------------------------------- helpers
def _dir(root: Path, name: str = "demo") -> Path:
    return root / "islands" / name


def _ext(tmp: Path, tag: str, *, log_kw=None, **doc_kw) -> dict:
    """The sandbox's two files for record-replay: a Comparator log and ONE check-built object, every fingerprint
    FPRINT (the readings' own, k5_check_fixtures.register_readings) unless `doc_kw` says otherwise."""
    ext = tmp / tag
    ext.mkdir(parents=True, exist_ok=True)
    (ext / "comparator.out").write_text(_log(**(log_kw or {})))
    doc_kw.setdefault("fingerprint", FPRINT)
    (ext / "check.json").write_bytes(_dump(_check_doc(**doc_kw)))
    return {"log": ext / "comparator.out", "check_json": ext / "check.json"}


def _record(root: Path, tmp: Path, tag: str = "ext", **kw):
    return islands.record_replay(root, "demo", date="2026-12-11", comparator_tag="v4.35.0", **_ext(tmp, tag, **kw))


def _read_both(root: Path) -> None:
    register_readings(root, {T0: islands.INNER_NOTHING, T1: islands.INNER_NOTHING}, reader=READER, name="demo")


def _base(tmp: Path) -> Path:
    """The demo island, both theorems read, a check-built replay recorded whose object uses the readings'
    fingerprint and env: verified, today and after B-1."""
    root = _island(tmp / "repo", replay=None)
    _read_both(root)
    res = _record(root, tmp)
    assert res.verdict == "pass", res.problems
    return root


def _extract(root: Path, thm: str, name: str = "demo") -> Path:
    return _dir(root, name) / islands._extract_name(thm)


def _edit_extract(root: Path, thm: str, name: str = "demo", **changes) -> None:
    """Rewrite one extract with keys changed (None removes one) in read_inner's own form, and move its
    extract_sha256 in island.toml with it, so the extract's hash check still passes."""
    p = _extract(root, thm, name)
    old = p.read_bytes()
    ex = json.loads(old)
    for k, v in changes.items():
        if v is None:
            ex.pop(k, None)
        else:
            ex[k] = v
    new = (json.dumps(ex, indent=1, sort_keys=True, ensure_ascii=True) + "\n").encode("ascii")
    p.write_bytes(new)
    t = _dir(root, name) / "island.toml"
    text = t.read_text()
    assert text.count(hashlib.sha256(old).hexdigest()) == 1
    t.write_text(text.replace(hashlib.sha256(old).hexdigest(), hashlib.sha256(new).hexdigest()))


def _snapshot(root: Path, name: str = "demo") -> dict:
    d = _dir(root, name)
    return {str(p.relative_to(d)): p.read_bytes() for p in sorted(d.rglob("*")) if p.is_file()}


def _change_challenge(root: Path) -> str:
    new = CHALLENGE.replace(b"1 + 1 = 2", b"2 + 2 = 4")
    sha2 = hashlib.sha256(new).hexdigest()
    (_dir(root) / "challenge.lean").write_bytes(new)
    t = _dir(root) / "island.toml"
    t.write_text(t.read_text().replace(CHALLENGE_SHA, sha2))
    return sha2


def _change_commit(root: Path) -> None:
    t = _dir(root) / "island.toml"
    t.write_text(t.read_text().replace(COMMIT, OTHER_COMMIT))


def _refused(fragment: str) -> str:
    """5.4: the recording refusal's words, with one binding or table problem inside."""
    return re.escape("nothing recorded: ") + ".*" + re.escape(fragment)


def _cli_out(capsys, *argv) -> tuple[int, str]:
    capsys.readouterr()
    rc = cli.main(list(argv))
    return rc, capsys.readouterr().out


def _help(capsys, *argv) -> str:
    capsys.readouterr()
    try:
        cli.main([*argv, "--help"])
    except SystemExit:
        pass
    return " ".join(capsys.readouterr().out.split())


def _zz_copy(tmp: Path) -> Path:
    root = tmp / "reg"
    shutil.copytree(_dir(ROOT, ZZ), _dir(root, ZZ))
    return root


def _read_zz(root: Path, k: int) -> None:
    isl = islands.load_island(root, ZZ)
    register_readings(root, {t: islands.INNER_NOTHING for t in isl.theorems[:k]}, reader=READER, name=ZZ)


# ---------------------------------------------------------------- R-1, R-1b, R-1c: the challenge and the commit
def test_R1_an_extract_read_on_another_challenge_is_refused(tmp_path):
    root = _base(tmp_path)
    _edit_extract(root, T0, source_sha256=OTHER_SHA)
    want = (f"[inner] {T0!r}: its extract was read on source_sha256 {OTHER_SHA}, not the registered challenge_sha256 "
            f"{CHALLENGE_SHA}: the reading is of another statement; {TAIL}")
    assert want in islands.island_problems(root, "demo")


def test_R1_control_the_base_island_is_verified(tmp_path):
    assert islands.island_problems(_base(tmp_path), "demo") == []


def test_R1b_a_replay_of_a_changed_challenge_under_kept_readings_is_refused(tmp_path):
    root = _base(tmp_path)
    sha2 = _change_challenge(root)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(
            f"theorem {T0!r}: its registered reading was read with source_sha256 {CHALLENGE_SHA}, and the island "
            f"has {sha2}")):
        _record(root, tmp_path, "ext2", log_kw={"sha": sha2}, source_sha256=sha2)
    assert _snapshot(root) == before


def test_R1b_control_a_second_replay_of_the_same_challenge_passes(tmp_path):
    root = _base(tmp_path)
    res = _record(root, tmp_path, "ext2")
    assert res.verdict == "pass", res.problems


def test_R1c_a_replay_at_another_commit_with_identical_challenge_bytes_is_refused(tmp_path):
    root = _base(tmp_path)
    _change_commit(root)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(
            f"theorem {T0!r}: its registered reading was read with commit {COMMIT}, and the island has "
            f"{OTHER_COMMIT}")):
        _record(root, tmp_path, "ext2", log_kw={"commit": OTHER_COMMIT})
    assert _snapshot(root) == before


# ---------------------------------------------------------------- R-2, R-2e, R-2k, R-2t: fingerprint and env
def test_R2_an_extract_with_another_fingerprint_on_a_check_built_record_is_refused(tmp_path):
    root = _base(tmp_path)
    _edit_extract(root, T0, fingerprint=OTHER_SHA)
    want = (f"[inner] {T0!r}: its extract's fingerprint {OTHER_SHA} is not the check-built replay's {FPRINT} "
            f"([replay.checks]): the reading is of another statement; {TAIL}")
    assert want in islands.island_problems(root, "demo")


def test_R2e_an_extract_read_under_another_env_is_a_named_problem(tmp_path):
    root = _base(tmp_path)
    _edit_extract(root, T0, trusted_env_sha256=OTHER_ENV)
    want = (f"[inner] {T0!r}: its extract was read under trusted env {OTHER_ENV}, and the check-built replay ran "
            f"under {FP_ENV}: read under another env; {TAIL}")
    assert want in islands.island_problems(root, "demo")


def test_R2e_control_an_extract_with_the_records_env_and_the_islands_commit(tmp_path):
    root = _base(tmp_path)
    _edit_extract(root, T0, trusted_env_sha256=FP_ENV, commit=COMMIT)
    assert islands.island_problems(root, "demo") == []


@pytest.mark.parametrize("key", ["commit", "trusted_env_sha256"])
def test_R2k_an_extract_without_a_binding_key_is_refused(tmp_path, key):
    root = _base(tmp_path)
    _edit_extract(root, T0, **{key: None})
    want = f"[inner] {T0!r}: its extract has no {key} (an extract written before B-1): {TAIL}"
    assert want in islands.island_problems(root, "demo")


def test_R2t_a_three_replays_record_does_not_compare_fingerprints_and_says_so(tmp_path, capsys):
    root = _island(tmp_path / "repo")                                   # the three-replays kind
    register_readings(root, {T0: islands.INNER_NOTHING}, reader=READER, name="demo")
    _edit_extract(root, T0, fingerprint=OTHER_SHA)
    rc, out = _cli_out(capsys, "island", "check", "demo", "--root", str(root))
    assert rc == 0 and "VERIFIED demo" in out.splitlines() and "  " + S57 in out.splitlines(), out


def test_R2t_control_a_three_replays_record_with_no_reading_prints_no_such_sentence(tmp_path, capsys):
    root = _island(tmp_path / "repo")
    rc, out = _cli_out(capsys, "island", "check", "demo", "--root", str(root))
    assert rc == 0 and "VERIFIED demo" in out.splitlines() and S57 not in out, out


# ---------------------------------------------------------------- R-3, R-3k, R-3e, R-3b, R-3t: refused at recording
def test_R3_a_replay_whose_fingerprint_is_not_the_readings_is_refused_nothing_written(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(
            f"theorem {T0!r}: its registered reading was read with fingerprint {FPRINT}, and this replay has "
            f"{OTHER_SHA}")):
        _record(root, tmp_path, per={T0: {"fingerprint": OTHER_SHA}})
    assert _snapshot(root) == before and not (_dir(root) / "replay").exists()


def test_R3_control_the_same_object_with_equal_fingerprints_passes(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    res = _record(root, tmp_path)
    assert res.verdict == "pass", res.problems


def test_R3k_the_earlier_record_and_its_evidence_are_kept(tmp_path):
    root = _base(tmp_path)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(f"theorem {T0!r}: its registered reading was read with "
                                                           f"fingerprint {FPRINT}")):
        _record(root, tmp_path, "ext2", per={T0: {"fingerprint": OTHER_SHA}})
    assert _snapshot(root) == before


def test_R3e_a_replay_under_another_env_is_refused(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    with pytest.raises(islands.IslandError, match=_refused(
            f"theorem {T0!r}: its registered reading was read with trusted_env_sha256 {FP_ENV}, and this replay has "
            f"{OTHER_ENV}")):
        _record(root, tmp_path, top={"trusted_env_sha256": OTHER_ENV})


def test_R3b_replay_island_refuses_a_stale_reading_before_anything_runs(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    _change_commit(root)
    calls = []
    with pytest.raises(islands.IslandError) as ei:
        islands.replay_island(root, "demo", run=lambda *a, **k: calls.append(a), tools=tmp_path / "tools",
                              leanlock=None)
    assert calls == [] and (f"theorem {T0!r}: its registered reading was read with commit {COMMIT}, and the island "
                            f"has {OTHER_COMMIT}") in str(ei.value), str(ei.value)


def test_R3b_control_with_the_commit_unchanged_the_next_refusal_is_the_missing_clone(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    calls = []
    with pytest.raises(islands.IslandError, match="no clone at"):
        islands.replay_island(root, "demo", run=lambda *a, **k: calls.append(a), tools=tmp_path / "tools",
                              leanlock=None)
    assert calls == []


def test_R3t_a_recording_with_no_reading_is_refused_nothing_written(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(f"theorem {T0!r}: {islands.NO_READING}")):
        _record(root, tmp_path)
    assert _snapshot(root) == before


def test_R3t_an_unequal_reading_refuses_and_keeps_the_earlier_record(tmp_path):
    root = _base(tmp_path)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(f"theorem {T1!r}: the INNER reading 0/0/1/0/NONE is not "
                                                           "the registered")):
        _record(root, tmp_path, "ext2",
                per={T1: {"inner": "0/0/1/0/NONE", "examined_full": "UNREACHED(1 heads not opened)"}})
    assert _snapshot(root) == before


# ---------------------------------------------------------------- R-4, R-5, R-6: the count, check and list
def test_R4a_eleven_of_twelve_unread_prints_the_count(tmp_path, capsys):
    root = _zz_copy(tmp_path)
    _read_zz(root, 1)
    rc, out = _cli_out(capsys, "island", "check", ZZ, "--root", str(root))
    assert rc == 0 and out.splitlines()[:2] == [f"VERIFIED {ZZ}", "  " + COUNT.format(n=11, m=12)], out


def test_R4b_none_read_prints_twelve_of_twelve(tmp_path, capsys):
    root = _zz_copy(tmp_path)
    rc, out = _cli_out(capsys, "island", "check", ZZ, "--root", str(root))
    assert rc == 0 and out.splitlines()[:2] == [f"VERIFIED {ZZ}", "  " + COUNT.format(n=12, m=12)], out


def test_R4_control_all_twelve_read_prints_no_count(tmp_path, capsys):
    root = _zz_copy(tmp_path)
    _read_zz(root, 12)
    rc, out = _cli_out(capsys, "island", "check", ZZ, "--root", str(root))
    assert rc == 0 and f"VERIFIED {ZZ}" in out.splitlines() and "theorems without" not in out \
        and OLD_LINE not in out, out


def test_R5_list_prints_the_count_under_the_row(tmp_path, capsys):
    root = _zz_copy(tmp_path)
    _read_zz(root, 1)
    rc, out = _cli_out(capsys, "island", "list", "--root", str(root))
    lines = out.splitlines()
    assert rc == 0 and len(lines) == 2 and lines[0].startswith(f"{ZZ}  verified  ") \
        and lines[1] == "  " + COUNT.format(n=11, m=12), out


def test_R5_control_list_of_a_fully_read_island_is_its_row_only(tmp_path, capsys):
    root = _zz_copy(tmp_path)
    _read_zz(root, 12)
    rc, out = _cli_out(capsys, "island", "list", "--root", str(root))
    lines = out.splitlines()
    assert rc == 0 and len(lines) == 1 and lines[0].startswith(f"{ZZ}  verified  "), out


def test_R6_check_prints_the_count_under_self_reported(tmp_path, capsys):
    root = _island(tmp_path / "repo", replay=None)
    rc, out = _cli_out(capsys, "island", "check", "demo", "--root", str(root))
    assert rc == 1 and out.splitlines()[0] == "SELF-REPORTED demo" \
        and out.splitlines()[-1] == "  " + COUNT.format(n=2, m=2), out


def test_R6_list_prints_the_count_under_a_self_reported_row(tmp_path, capsys):
    root = _island(tmp_path / "repo", replay=None)
    rc, out = _cli_out(capsys, "island", "list", "--root", str(root))
    lines = out.splitlines()
    assert rc == 0 and len(lines) == 2 and lines[0].startswith("demo  self-reported  ") \
        and lines[1] == "  " + COUNT.format(n=2, m=2), out


def test_R6_control_both_read_prints_no_count_in_either(tmp_path, capsys):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    rc1, out1 = _cli_out(capsys, "island", "check", "demo", "--root", str(root))
    rc2, out2 = _cli_out(capsys, "island", "list", "--root", str(root))
    assert rc1 == 1 and rc2 == 0 and "theorems without" not in out1 + out2, out1 + out2


# ---------------------------------------------------------------- R-7: the committed registry at the door
CHECK_AT_ROOT = (
    "VERIFIED riemann-jensen\n"
    "  " + COUNT.format(n=4, m=4) + "\n"
    "SELF-REPORTED weil\n"
    "  - not replayed: no [replay] record (self-reported until a replay passes and is recorded)\n"
    "  " + COUNT.format(n=2, m=2) + "\n"
    "VERIFIED zeta-zeros-v2\n"
    "  " + COUNT.format(n=12, m=12) + "\n")
LIST_AT_ROOT = (
    "riemann-jensen  verified  leanprover/lean4:v4.35.0  c1e023fa3ae7  https://github.com/AxiomMath/RiemannJensen\n"
    "  " + COUNT.format(n=4, m=4) + "\n"
    "weil  self-reported  leanprover/lean4:v4.34.0-rc2  27cdb2049be6  https://github.com/AxiomMath/Weil\n"
    "  " + COUNT.format(n=2, m=2) + "\n"
    "zeta-zeros-v2  verified  leanprover/lean4:v4.34.0-rc2  1d7edeb4e670  https://github.com/AxiomMath/ZetaZerosV2\n"
    "  " + COUNT.format(n=12, m=12) + "\n")


def test_R7_island_check_on_the_committed_registry(capsys):
    rc, out = _cli_out(capsys, "island", "check", "--root", str(ROOT))
    assert (rc, out) == (1, CHECK_AT_ROOT), out


def test_R7_island_list_on_the_committed_registry(capsys):
    rc, out = _cli_out(capsys, "island", "list", "--root", str(ROOT))
    assert (rc, out) == (0, LIST_AT_ROOT), out


def test_R7_control_a_copy_with_one_challenge_byte_changed_is_self_reported(tmp_path, capsys):
    root = tmp_path / "reg"
    shutil.copytree(ROOT / "islands", root / "islands")
    p = _dir(root, "riemann-jensen") / "challenge.lean"
    data = bytearray(p.read_bytes())
    data[-2] = ord("X") if data[-2] != ord("X") else ord("Y")
    p.write_bytes(bytes(data))
    rc, out = _cli_out(capsys, "island", "check", "riemann-jensen", "--root", str(root))
    assert rc == 1 and out.splitlines()[0] == "SELF-REPORTED riemann-jensen" and "challenge.lean sha256" in out, out


# ---------------------------------------------------------------- R-8: the help
def test_R8_island_check_help_names_the_count(capsys):
    text = _help(capsys, "island", "check")
    assert ("every island with a theorem that has no registered reading gets a line with the count, here and in "
            "`island list` (B-1); the count is of registered entries, not of sound readings") in text, text


def test_R8_island_list_help_names_the_count(capsys):
    text = _help(capsys, "island")
    assert ("each registered island, verified or self-reported, and the count of its theorems with no registered "
            "reading") in text, text


def test_R8_control_check_help_still_says_a_check_built_record_is_judged_again(capsys):
    assert JUDGED_AGAIN in _help(capsys, "island", "check")


# ---------------------------------------------------------------- R-9: OPEN (bb f-5; red-corpus RC-B1-8)
def test_R9_OPEN_a_three_replays_record_anywhere_on_disk_reads_verified(tmp_path):
    """OPEN, not closed by B-1: a record of the old form is read as verified wherever it lies on disk (IS-8's part
    left out). This asserts today's behaviour exactly; it flips in the commit of the step that closes it, and a gate
    sentence counts it by name, never as refused."""
    root = _island(tmp_path / "anywhere" / "not-a-checkout")
    assert islands.island_problems(root, "demo") == [] and islands.status(root, "demo") == "verified"


# ---------------------------------------------------------------- R-11: the extract's two new keys
def test_R11_read_inner_writes_the_commit_and_the_env_into_the_extract(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    ex = json.loads(_extract(root, T0).read_bytes())
    assert (ex.get("commit"), ex.get("trusted_env_sha256")) == (COMMIT, FP_ENV), ex


def test_R11_control_the_extract_keeps_its_existing_keys(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    _read_both(root)
    ex = json.loads(_extract(root, T0).read_bytes())
    assert {"theorem", "inner", "fingerprint", "source_sha256", "check_sha256"} <= set(ex) and ex["theorem"] == T0


# ---------------------------------------------------------------- g-3 (bb, on F-1): the mixed case and its twin
def test_g3_a_replay_that_fails_on_its_own_with_a_stale_reading_is_a_fail_with_the_reading_listed(tmp_path):
    root = _base(tmp_path)
    res = _record(root, tmp_path, "ext2", log_kw={"rc": 1}, per={T0: {"fingerprint": OTHER_SHA}})
    stale = (f"theorem {T0!r}: its registered reading was read with fingerprint {FPRINT}, and this replay has "
             f"{OTHER_SHA}: the reading is of another statement")
    assert res.verdict == "fail" and stale in res.problems and len(res.problems) > 1, res.problems
    assert islands.load_island(root, "demo").replay is None and not (_dir(root) / "replay").exists()


def test_g3_twin_the_stale_reading_alone_is_refused_and_the_earlier_record_is_intact(tmp_path):
    root = _base(tmp_path)
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(f"theorem {T0!r}: its registered reading was read with "
                                                           f"fingerprint {FPRINT}")):
        _record(root, tmp_path, "ext2", per={T0: {"fingerprint": OTHER_SHA}})
    assert _snapshot(root) == before and islands.load_island(root, "demo").replay is not None


# ---------------------------------------------------------------- bb's table-order ruling (4a54b842): F-1 restated
_BAD_OPEN = ["V3FULL=inconclusive", "V4=PROBE_ONLY", "V9=UNDECLARED"]


def _bad_open_for(thm):
    from test_k5_4a_islands import _synthetic
    return {thm: {"vac": _synthetic(_BAD_OPEN)}}


def test_table_order_no_reading_and_a_bad_open_column_is_refused_nothing_written(tmp_path):
    """G-7's table judges an unread theorem NO_READING and nothing else, so every problem REPORTED is a reading
    problem: the recording is REFUSED (F-1 as restated), nothing written."""
    root = _island(tmp_path / "repo", replay=None)
    register_readings(root, {T1: islands.INNER_NOTHING}, reader=READER, name="demo")
    before = _snapshot(root)
    with pytest.raises(islands.IslandError, match=_refused(f"theorem {T0!r}: {islands.NO_READING}")) as ei:
        _record(root, tmp_path, per=_bad_open_for(T0))
    assert "V3FULL=inconclusive" not in str(ei.value) and _snapshot(root) == before


def test_table_order_twin_with_the_reading_registered_fails_on_the_open_column(tmp_path):
    """The twin: T0's reading registered, so the table reads its open columns, and the recording FAILS on them,
    dropping the earlier record."""
    root = _base(tmp_path)
    res = _record(root, tmp_path, "ext2", per=_bad_open_for(T0))
    assert res.verdict == "fail" and any(f"theorem {T0!r}" in p and "V3FULL=inconclusive" in p
                                         for p in res.problems), res.problems
    assert islands.load_island(root, "demo").replay is None and not (_dir(root) / "replay").exists()
