"""G7-Ib (bb REVIEW_G7_I_4fb9b23 a6f7d329, o-1 and o-2): read_inner and the island route compare the object's source
digest with the island's registered one through one helper (an overlay island keeps it under overlay_sha256); and a
registry write that fails after the extract was written does not block the next attempt. No Lean."""
from __future__ import annotations

import json

import pytest

from telperion import islands
import telperion.missions.schema as SCH
from k5_check_fixtures import island_doc
from test_islands import (CHALLENGE_SHA, OV_MODULE, OV_THEOREMS, OVERLAY_SHA, THEOREMS, _island, _ov_island)
from test_k5_4a_islands import ISL_MODULE


def _stmt(theorems, module, sha, t, inner="0/0/1/0/NONE"):
    return island_doc(theorems, module=module, source_sha256=sha, inner="0/0/0/0/NONE",
                      per={t: dict(inner=inner, examined_full="UNREACHED(1 heads not opened)")})


def _bytes(doc):
    return (json.dumps(doc) + "\n").encode()


# ---------------------------------------------------------------- o-1
def test_one_helper_names_the_islands_own_digest_key(tmp_path):
    up = islands.load_island(_island(tmp_path / "u"), "demo")
    ov = islands.load_island(_ov_island(tmp_path / "o"), "demo")
    assert islands.source_digest_problem({"source_sha256": CHALLENGE_SHA}, up) is None
    assert islands.source_digest_problem({"source_sha256": OVERLAY_SHA}, ov) is None
    p = islands.source_digest_problem({"source_sha256": "ee" * 32}, ov)
    assert p and "overlay_sha256" in p
    p = islands.source_digest_problem({"source_sha256": "ee" * 32}, up)
    assert p and "challenge_sha256" in p


def test_read_inner_registers_on_an_overlay_island(tmp_path):
    root = _ov_island(tmp_path)
    t = OV_THEOREMS[0]
    r = islands.read_inner(root, "demo", check_json=_bytes(_stmt(OV_THEOREMS, OV_MODULE, OVERLAY_SHA, t)), theorem=t,
                           reader="bb", line="read: an overlay statement", date="2026-12-10")
    assert r.reading == "0/0/1/0/NONE" and dict(islands.load_island(root, "demo").inner)[t] == r


def test_the_island_route_and_read_inner_use_the_helper():
    import inspect
    assert "source_digest_problem(" in inspect.getsource(islands.read_inner)
    assert "source_digest_problem(" in inspect.getsource(islands.evaluate_check_replay)


# ---------------------------------------------------------------- o-2
def test_a_failed_registry_write_does_not_block_the_retry(tmp_path, monkeypatch):
    root = _island(tmp_path)
    t = THEOREMS[0]
    data = _bytes(_stmt(THEOREMS, ISL_MODULE, CHALLENGE_SHA, t))
    real = SCH.atomic_write_text

    def boom(path, text):
        raise OSError("planted: the registry write failed")
    monkeypatch.setattr(SCH, "atomic_write_text", boom)
    with pytest.raises(OSError):
        islands.read_inner(root, "demo", check_json=data, theorem=t, reader="bb", line="read", date="2026-12-10")
    assert islands.load_island(root, "demo").inner == ()
    monkeypatch.setattr(SCH, "atomic_write_text", real)
    r = islands.read_inner(root, "demo", check_json=data, theorem=t, reader="bb", line="read", date="2026-12-10")
    assert dict(islands.load_island(root, "demo").inner)[t] == r


def test_an_existing_extract_with_other_bytes_is_refused(tmp_path):
    root = _island(tmp_path)
    t = THEOREMS[0]
    d = root / "islands" / "demo" / islands._extract_name(t)
    d.parent.mkdir(parents=True, exist_ok=True)
    d.write_text("{}\n")
    with pytest.raises(islands.IslandError, match="exists"):
        islands.read_inner(root, "demo", check_json=_bytes(_stmt(THEOREMS, ISL_MODULE, CHALLENGE_SHA, t)), theorem=t,
                           reader="bb", line="read", date="2026-12-10")
    assert islands.load_island(root, "demo").inner == ()
