"""G7-8f (G7_CLOSE_NOTE v0.1 section 2.7; bb 6b259c94, ae8aee3c, and his p-1..p-4; the user's 8b): the island
table's uniform rule.

Every island theorem needs an INNER reading registered by a named reader (`island read-inner`, the only writer), and
the replay must equal it; a theorem with no registered reading is refused, "nothing inside" (0/0/0/0/NONE) included.
The old rule 3, which let 0/0/0/0/NONE pass unread, is gone; the equality rule stays.

Where the table is met: at recording a replay (`island replay`, `island record-replay`), and at `island check` of a
stored CHECK-BUILT record, whose archived check object is judged again under the table of the Telperion that runs the
check, so the uniform rule reaches it. A stored three-replays record is judged by its probe and fingerprint files and
never meets the table: `island check` keeps its line for an island with no registered reading (the repository's
riemann-jensen and zeta-zeros-v2 hold such records). The statements-only object (G7-S) is not a third record kind: it
is the check object of a check-built record, the only one the island route takes since G7-S, so `island check` meets
the table for it."""
from __future__ import annotations

import dataclasses
import json
import shutil

import pytest

from k5_check_fixtures import island_doc, island_entry, register_readings
from test_islands import CHALLENGE_SHA, THEOREMS, _island
from test_k5_4a_islands import ISL_MODULE, _evaluate, _ext, _isl_doc

from telperion import cli, islands

T0, T1 = THEOREMS
READER = "test-reader"
NO_READING = ("no registered reading: every island theorem needs a reading registered by a named reader, which the "
              "replay must equal")
WORDS = ("The island table reads the label as check-built gives it on the registered challenge's statements (the "
         "statements-only object), the INNER reading included. Every registered theorem needs a reading registered by "
         "a named reader, and the replay must equal it; a theorem with no registered reading is refused. The reader's "
         "line is text a person typed, not a check. The table has no signoff.")
JUDGED_AGAIN = ("A stored check-built record (one archived check object) is judged again by `island check` under the "
                "table of the Telperion that runs it, the uniform rule included")
READ = islands.InnerReading(reading=islands.INNER_NOTHING, reader=READER, line="a test reading", date="2026-12-10",
                            extract_sha256="0" * 64)
NOTHING = {t: islands.INNER_NOTHING for t in THEOREMS}


def _doc(**inner):
    """The demo island's statements-only object, every theorem at nothing inside unless `inner` names it."""
    per = {t: dict(inner=v, examined_full="UNREACHED(1 heads not opened)" if v.split("/")[2] != "0" else "1/1")
           for t, v in inner.items()}
    return island_doc(THEOREMS, module=ISL_MODULE, source_sha256=CHALLENGE_SHA, per=per, inner=islands.INNER_NOTHING)


def _record(root, tmp_path):
    return islands.record_replay(root, "demo", date="2026-12-08", comparator_tag="v4.35.0",
                                 **_ext(tmp_path, _isl_doc()))


def _check(root, capsys) -> tuple[int, str]:
    capsys.readouterr()
    rc = cli.main(["island", "check", "demo", "--root", str(root)])
    return rc, capsys.readouterr().out


# ---------------------------------------------------------------- the rule
def test_no_registered_reading_is_refused_nothing_inside_included():
    e = island_entry()
    assert e["inner"] == islands.INNER_NOTHING
    assert islands.island_table_problem(e) == NO_READING
    assert islands.island_table_problem(e, READ) is None


def test_a_replay_without_registered_readings_is_refused_naming_each_theorem(tmp_path):
    probs = _evaluate(tmp_path, _doc()).problems
    assert probs == tuple(f"theorem {t!r}: {NO_READING}" for t in THEOREMS), probs


def test_a_whole_recording_without_readings_is_refused_in_the_rules_words(tmp_path):
    """p-3: a whole record-replay flow with no registration call: refused, nothing recorded. B-1 (bb F-1): the
    reading problems are the only problems, so the recording is REFUSED (an IslandError, nothing written), no longer a
    FAIL."""
    root = _island(tmp_path / "repo", replay=None)
    with pytest.raises(islands.IslandError) as ei:
        _record(root, tmp_path)
    assert islands.load_island(root, "demo").replay is None and not (root / "islands" / "demo" / "REPLAY.md").exists()
    assert "nothing recorded: " in str(ei.value)
    assert [t for t in THEOREMS if f"theorem {t!r}: {NO_READING}" in str(ei.value)] == list(THEOREMS)


def test_every_registered_theorem_needs_a_reading_the_one_missing_is_named(tmp_path):
    """p-3: every theorem registered but ONE: refused, naming that one."""
    root = _island(tmp_path / "repo", replay=None)
    register_readings(root, {T0: islands.INNER_NOTHING}, reader=READER, name="demo")
    with pytest.raises(islands.IslandError) as ei:             # B-1 (bb F-1): refused, no longer a FAIL
        _record(root, tmp_path)
    assert f"theorem {T1!r}: {NO_READING}" in str(ei.value) and f"theorem {T0!r}" not in str(ei.value)


def test_equal_registered_readings_pass(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    register_readings(root, {T0: islands.INNER_NOTHING, T1: "0/0/1/0/NONE"}, reader=READER, name="demo")
    assert _evaluate(tmp_path, _doc(**{T1: "0/0/1/0/NONE"})).problems == ()


def test_an_unequal_registered_reading_is_refused(tmp_path):
    root = _island(tmp_path / "repo", replay=None)
    register_readings(root, {T0: islands.INNER_NOTHING, T1: "0/0/1/0/NONE"}, reader=READER, name="demo")
    probs = _evaluate(tmp_path, _doc()).problems
    assert len(probs) == 1 and probs[0].startswith(f"theorem {T1!r}: the INNER reading 0/0/0/0/NONE is not the "
                                                   "registered 0/0/1/0/NONE"), probs


# ---------------------------------------------------------------- `island check` of stored records (bb ae8aee3c (2))
def test_island_check_a_three_replays_record_without_readings_still_prints_its_line(tmp_path, capsys):
    """Part 1: the kind the repository's records are: judged by its probe and fingerprint files, never the table."""
    root = _island(tmp_path)
    assert islands.load_island(root, "demo").replay.source == "" and islands.load_island(root, "demo").inner == ()
    rc, out = _check(root, capsys)
    assert rc == 0 and "  theorems without a registered INNER reading: 2 of 2" in out.splitlines()       # B-1: the count replaces G7-I's line


def _stored_check_built(tmp_path):
    """A stored check-built record of the demo island, recorded with both readings registered."""
    root = _island(tmp_path / "repo", replay=None)
    register_readings(root, NOTHING, reader=READER, name="demo")
    assert _record(root, tmp_path).verdict == "pass"
    isl = islands.load_island(root, "demo")
    assert isl.replay.source == "check-built"
    archived = json.loads((root / "islands" / "demo" / "replay" / "check.json").read_text())
    assert archived["mode"] == "statements_only"                     # the statements-only kind (G7-S)
    return root, isl


def _unregister(root, isl, theorems) -> None:
    """Take readings off a stored record, as an older registry without them would hold it: the [inner] rows by
    rewriting island.toml, and their extracts."""
    keep = tuple((t, r) for t, r in isl.inner if t not in theorems)
    text = islands._dumps_island(dataclasses.replace(isl, inner=keep), isl.replay)
    (root / "islands" / "demo" / "island.toml").write_text(text)
    for t in theorems:
        (root / "islands" / "demo" / islands._extract_name(t)).unlink()


def test_island_check_refuses_a_check_built_record_without_readings(tmp_path, capsys):
    """Part 2: a stored check-built record with no registered reading is refused by `island check`, as designed."""
    root, isl = _stored_check_built(tmp_path)
    _unregister(root, isl, THEOREMS)
    shutil.rmtree(root / "islands" / "demo" / "readings")
    rc, out = _check(root, capsys)
    assert rc == 1
    for t in THEOREMS:
        assert f"archived evidence: theorem {t!r}: {NO_READING}" in out, out


def test_island_check_meets_the_table_for_the_statements_only_kind(tmp_path, capsys):
    """Part 3: `island check` meets the table for it, the equality rule included: verified with its readings; with
    one reading registered other than the replay's, refused naming that theorem."""
    root, isl = _stored_check_built(tmp_path)
    rc, out = _check(root, capsys)
    assert rc == 0 and "SELF-REPORTED" not in out, out
    _unregister(root, isl, [T1])
    register_readings(root, {T1: "0/0/1/0/NONE"}, reader=READER, name="demo")
    rc, out = _check(root, capsys)
    assert rc == 1 and f"archived evidence: theorem {T1!r}: the INNER reading 0/0/0/0/NONE is not the registered " \
                       "0/0/1/0/NONE" in out, out


# ---------------------------------------------------------------- the words
def test_island_limit_says_the_uniform_rule_in_its_three_copies():
    assert islands.ISLAND_LIMIT == WORDS and cli._ISLAND_LIMIT == WORDS
    assert WORDS in " ".join(islands.island_table_problem.__doc__.split())


def test_island_checks_help_says_a_check_built_record_is_judged_again(capsys):
    try:
        cli.main(["island", "check", "--help"])
    except SystemExit:
        pass
    assert JUDGED_AGAIN in " ".join(capsys.readouterr().out.split())
