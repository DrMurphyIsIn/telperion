"""G7-I: the island rule after G-7, read at registration (G7_ISLAND_NOTE v0.2 9bc9e682, FIT to RED by bb b3c3e822 with
e-1 and e-2; the user's choice on i-2). A registered theorem may carry an INNER reading and a named reader's line in
island.toml, written only by `telperion island read-inner`, which copies the reading from a statements-only check
object and stores an extract; the replay table holds the live reading to it, and without one passes only "nothing
inside". No Lean."""
from __future__ import annotations

import copy
import hashlib
import json
import tomllib

import pytest

from telperion import cli, islands
from k5_check_fixtures import island_doc, register_readings
from test_islands import CHALLENGE_SHA, THEOREMS, _island
from test_k5_4a_islands import ISL_MODULE, _evaluate

T0, T1 = THEOREMS
LIMIT = ("The island table reads the label as check-built gives it on the registered challenge's statements (the "
         "statements-only object), the INNER reading included. Every registered theorem needs a reading registered by "
         "a named reader, and the replay must equal it; a theorem with no registered reading is refused. The reader's "
         "line is text a person typed, not a check. The table has no signoff.")   # G7-8f


def _doc(**per_inner):
    """A statements-only object of the demo island's challenge (each theorem's outer count 1/1, its inner nothing
    inside); `per_inner` sets a theorem's g/q/u/r/st inner, with the examined_full and V3FULL the reader requires."""
    per = {}
    for t, v in per_inner.items():
        g, q, u, r, st = v.split("/")
        ex = "UNREACHED(1 heads not opened)" if int(u) else f"{1 + int(q)}/{1 + int(q)}"
        per[t] = dict(inner=v, examined_full=ex, **({"V3FULL": "VACUOUS"} if st == "PROVED CLEAN" else {}))
    return island_doc(THEOREMS, module=ISL_MODULE, source_sha256=CHALLENGE_SHA, per=per, inner="0/0/0/0/NONE")


def _write(tmp_path, doc, name="check.json"):
    p = tmp_path / name
    p.write_text(json.dumps(doc) + "\n")
    return p


def _read_inner(root, tmp_path, doc, theorem=T0, reader="bb", line="read: the head is a library inductive"):
    return islands.read_inner(root, "demo", check_json=_write(tmp_path, doc).read_bytes(), theorem=theorem,
                              reader=reader, line=line, date="2026-12-10")


# ---------------------------------------------------------------- registrable values (Q-1)
@pytest.mark.parametrize("v,ok", [("0/0/0/0/NONE", True), ("1/1/0/0/FAILED", True), ("4/4/1/0/INCOMPLETE", True),
                                  ("0/0/1/0/NONE", True), ("1/2/0/0/PROVED CLEAN", False),
                                  ("1/2/0/0/PROVED UNCLEAN", False), ("1/1/0/0/TIMEOUT", False),
                                  ("1/1/0/0/RUNTIME", False), ("TIMEOUT", False), ("RUNTIME", False),
                                  ("FAILED", False), ("NOT_MEASURED", False), ("ERROR", False), ("1/1/0/0", False)])
def test_what_a_reading_can_be(v, ok):
    assert islands.registrable(v) is ok


# ---------------------------------------------------------------- read-inner (section 3)
def test_read_inner_copies_the_reading_and_stores_an_extract(tmp_path):
    root = _island(tmp_path)
    _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}))
    isl = islands.load_island(root, "demo")
    reg = dict(isl.inner)[T0]
    assert (reg.reading, reg.reader, reg.date) == ("0/0/1/0/NONE", "bb", "2026-12-10")
    ex = root / "islands" / "demo" / "readings" / f"inner_{hashlib.sha256(T0.encode()).hexdigest()[:12]}.json"
    data = ex.read_bytes()
    assert hashlib.sha256(data).hexdigest() == reg.extract_sha256
    got = json.loads(data)
    assert set(got) == {"theorem", "inner", "label_v3", "examined_full", "V3FULL", "S3_HEAD", "fingerprint",
                        "check_sha256", "olean_sha256", "source_sha256",
                        "commit", "trusted_env_sha256"}         # B-1 (bb f-1): the commit and the env
    assert got["inner"] == "0/0/1/0/NONE" and "detail" not in got


def test_a_home_path_in_the_object_never_reaches_the_extract(tmp_path):
    root = _island(tmp_path)
    doc = _doc(**{T0: "0/0/1/0/NONE"})
    doc["theorems"][T0]["detail"] = "/" + "Users/someone/secret/x.lean: a refused path"
    doc["replay_detail"] = "/" + "home/someone/y"
    _read_inner(root, tmp_path, doc)
    ex = next((root / "islands" / "demo" / "readings").glob("inner_*.json")).read_text()
    assert islands.home_path_problem(ex) is None and "someone" not in ex


def test_the_home_path_rule_is_the_products_own(tmp_path):
    assert islands.home_path_problem("~" + "/x") and islands.home_path_problem("/" + "Users/a/b")
    assert islands.home_path_problem("/" + "home/a/b") and islands.home_path_problem("$" + "HOME/a")
    assert islands.home_path_problem("UNREACHED(1 heads not opened)") is None
    root = _island(tmp_path)
    with pytest.raises(islands.IslandError, match="home"):
        _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}), line="see /" + "Users/a/notes")


@pytest.mark.parametrize("change,needle", [
    (lambda d: d.update(mode="full"), "statements-only"),
    (lambda d: d.update(module="Other.Basic"), "module"),
    (lambda d: d.update(source_sha256="ee" * 32), "source"),
], ids=["full-mode", "module", "source"])
def test_read_inner_refuses_another_object(tmp_path, change, needle):
    root = _island(tmp_path)
    doc = _doc(**{T0: "0/0/1/0/NONE"})
    change(doc)
    if doc.get("mode") == "full":
        for e in doc["theorems"].values():
            e["audit_verdict"] = "PASS"
    with pytest.raises(islands.IslandError, match=needle):
        _read_inner(root, tmp_path, doc)


def test_read_inner_refuses_a_theorem_not_of_the_island_and_a_second_entry(tmp_path):
    root = _island(tmp_path)
    with pytest.raises(islands.IslandError, match="theorem"):
        _read_inner(root, tmp_path, _doc(), theorem="Demo.Challenge.other")
    _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}))
    with pytest.raises(islands.IslandError, match="already"):
        _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}))


def test_read_inner_refuses_a_value_that_is_not_registrable(tmp_path):
    root = _island(tmp_path)
    doc = _doc(**{T0: "1/2/0/0/PROVED CLEAN"})
    with pytest.raises(islands.IslandError, match="INNER value .* is not registrable"):   # the command's own refusal
        _read_inner(root, tmp_path, doc)
    assert not (root / "islands" / "demo" / "readings").exists()       # G7-8f0: nothing written, readings/ not made


def test_the_help_says_what_the_line_is_and_that_it_is_published():
    import contextlib
    import io
    out = io.StringIO()
    with contextlib.redirect_stdout(out), pytest.raises(SystemExit):
        cli.main(["island", "read-inner", "--help"])
    h = " ".join(out.getvalue().split())
    assert "text a named person typed" in h and "not a check" in h
    assert "public repository" in h and "published" in h
    assert "home directory" in h


# ---------------------------------------------------------------- the table (section 4)
def test_without_a_reading_every_theorem_is_refused_nothing_inside_included(tmp_path):
    """G7-8f (bb p-2): the uniform rule; was test_without_a_reading_only_nothing_inside_passes (rule 3)."""
    for v in ("0/0/0/0/NONE", "0/0/1/0/NONE", "1/1/0/0/FAILED", "0/0/0/1/NONE"):
        probs = _evaluate(tmp_path, _doc(**{T0: v})).problems
        assert f"theorem {T0!r}: {islands.NO_READING}" in probs, (v, probs)


@pytest.mark.parametrize("v", ["NOT_MEASURED", "TIMEOUT", "1/1/0/0/TIMEOUT"])
def test_an_unreadable_inner_is_refused(tmp_path, v):
    d = _doc()
    d["theorems"][T0]["inner"] = v
    if v == "TIMEOUT":
        d["theorems"][T0]["examined_full"] = "UNREACHED(inner reading did not finish: TIMEOUT)"
    probs = _evaluate(tmp_path, d).problems
    assert probs and any("INNER" in p for p in probs), probs


def test_a_registered_reading_must_be_equalled(tmp_path):
    root = _island(tmp_path / "r")
    _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}))
    register_readings(root, {T1: islands.INNER_NOTHING}, reader="test-reader", name="demo")   # G7-8f (bb p-2)
    isl = islands.load_island(root, "demo")
    ok = islands.evaluate_check_replay(isl, log_text=_log_for(), check_doc=_doc(**{T0: "0/0/1/0/NONE"}),
                                       nanoda_rev=islands.pinned_nanoda_rev()[0], comparator_tag="v4.35.0",
                                       config_sha256=islands._config_sha256(root, "demo"))
    assert ok.problems == (), ok.problems
    off = islands.evaluate_check_replay(isl, log_text=_log_for(), check_doc=_doc(**{T0: "1/1/0/0/FAILED"}),
                                        nanoda_rev=islands.pinned_nanoda_rev()[0], comparator_tag="v4.35.0",
                                        config_sha256=islands._config_sha256(root, "demo"))
    assert any("not the registered" in p and "bb" in p for p in off.problems), off.problems


def _log_for():
    from test_islands import _log
    return _log()


# ---------------------------------------------------------------- island check (e-2) and the extract re-check
def test_island_check_says_verified_without_an_inner_reading(tmp_path, capsys):
    root = _island(tmp_path)
    rc = cli.main(["island", "check", "demo", "--root", str(root)])
    out = capsys.readouterr().out
    assert rc == 0 and "  theorems without a registered INNER reading: 2 of 2" in out.splitlines()       # B-1: the count replaces G7-I's line


def test_a_registered_reading_lowers_the_count_and_a_tampered_extract_is_refused(tmp_path, capsys):
    root = _island(tmp_path)
    _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}))
    capsys.readouterr()
    rc = cli.main(["island", "check", "demo", "--root", str(root)])
    out = capsys.readouterr().out
    assert rc == 0 and "  theorems without a registered INNER reading: 1 of 2" in out.splitlines(), out   # B-1
    ex = next((root / "islands" / "demo" / "readings").glob("inner_*.json"))
    ex.write_text(ex.read_text().replace("0/0/1/0/NONE", "0/0/0/0/NONE"))
    assert any("extract" in p for p in islands.island_problems(root, "demo"))


def test_island_toml_refuses_an_unknown_key_in_an_inner_entry(tmp_path):
    root = _island(tmp_path)
    _read_inner(root, tmp_path, _doc(**{T0: "0/0/1/0/NONE"}))
    p = root / "islands" / "demo" / "island.toml"
    p.write_text(p.read_text().replace('reader = "bb"', 'reader = "bb", extra = "x"'))
    assert any("unknown key" in x for x in islands.island_problems(root, "demo"))


# ---------------------------------------------------------------- ISLAND_LIMIT
def test_island_limit_says_the_rule():
    assert islands.ISLAND_LIMIT == LIMIT and cli._ISLAND_LIMIT == LIMIT
