"""K-3 K3-10: re-registration of t_false_real from the v3 block record (K3_10_NOTE v0.1 52c71748; bb REVIEW_K3_10_NOTE_v0.1
ca5ca398, t-3, v-1, Q-1, Q-3), with no Lean.

The values were MEASURED in Lean at the v3 block (arch/k3/block/run_20261206T173708Z, gate 733059bc) and are read from
ONE fixture, tests/fixtures/k3_block_173708Z.json, written by an extraction script (arch/k3/code/K3_10_extract_v0.1.py)
that checked each record file's md5 against the run's RUNDIR list first and refused unless the L9h line's V3FULL[probe]
equals the recorded label's suffix and agrees with TELE's FALSE status (v-1). i-2: the record files are not in this
tree, so CI cannot see them; this file pins the fixture's md5, and the fixture names each source file and its md5.
- t_false_real: today F, expected V3FULL[probe] and LABEL_V3 move from predicted to measured; the block printed
  "h-6 CLOSED". The measured values equal the K3-9 predictions, so this changes provenance, not values.
Still not shown by any block (bb's block review):
- h-1: exits 12, 8 and 11 at the vacuity, refuted and inconsistent stages, through the door on real Lean.
- h-2: an n = 0 goal cannot be made through the CLI; it exists only on the API path (a ProveUnit with no symbols),
  which no block has run.
- h-3: the Tainted and AxiomGuard builds. h-4: the S-1 and missions limits are stated, not measured."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

import pytest

import k3_zoo_v3 as z3

FIX = Path(__file__).parent / "fixtures" / "k3_block_173708Z.json"
FIXTURE_MD5 = "4c1a518bf5c6b64f7d1d856f419cf865"
RECORD_FILES = {"LINES.txt", "records/zoo/t_false_real.json"}
DOC = json.loads(FIX.read_text(encoding="utf-8"))
V = DOC["values"]


def test_fixture_md5():
    assert hashlib.md5(FIX.read_bytes()).hexdigest() == FIXTURE_MD5
    assert DOC["run"] == "run_20261206T173708Z"


def test_fixture_sources_named_by_md5():
    assert set(DOC["sources"]) == RECORD_FILES
    assert all(re.fullmatch(r"[0-9a-f]{32}", m) for m in DOC["sources"].values())
    for key, v in V.items():
        assert v["source"] in RECORD_FILES and v["source_md5"] == DOC["sources"][v["source"]], key


# (row, side, field) -> fixture key; side "LABEL_V3" is the registered label
PAIRS = {("t_false_real", "today", "F"): "t_false_real/today F",
         ("t_false_real", "expected", "V3FULL[probe]"): "t_false_real/expected V3FULL[probe]",
         ("t_false_real", "LABEL_V3", None): "t_false_real/LABEL_V3"}


@pytest.mark.parametrize("row,side,field", sorted(PAIRS, key=str), ids=lambda x: str(x))
def test_registry_equals_the_record(row, side, field):
    """The registry value equals the fixture's, and the registry names that fixture key as its source (j-1)."""
    got = z3.LABEL_V3[row] if side == "LABEL_V3" else z3.REG[row][side][field]
    assert got == V[PAIRS[(row, side, field)]]["value"]
    assert z3.MEASURED_IN[(row, side, field)] == PAIRS[(row, side, field)]


def test_h6_closed_in_the_record():
    """bb Q-3: the block's own verdict line, as extracted."""
    assert V["t_false_real/h-6"]["value"] == "h-6 CLOSED"
