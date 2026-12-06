"""K-3 K3-8: re-registration from the K-3 block record (K3_8_SHEET_NOTE v0.1 27a859ef; bb REVIEW_K3_8_NOTE_v0.1
6c13d318, g-1..g-4, i-2, j-1, j-2), with no Lean.

The values were MEASURED in Lean at the K-3 block (arch/k3/block/run_20261205T190244Z, gate af8df98b) and are read
from ONE fixture, tests/fixtures/k3_block_190244Z.json, written by an extraction script (arch/k3/code/
K3_8_extract_v0.1.py) that checked each record file's md5 first. i-2: the record files are not in this tree, so CI
cannot see them; this file pins the fixture's md5, and the fixture names each source file and its md5.
- g-1 t_false_arrow: F REFUTED(kernel-checked) (P := true, Q := true), label FALSE (refuted).
- g-2 t_inst: F NOT_REFUTED.
- g-3, g-4 t_fin0_after, t_empty_mixed: V6FULL (and t_empty_mixed's V6) FLAG(omega); their labels are unchanged.
- j-2 (h-6): t_false_arrow's old label, the [elab only] False-form open label with F UNSEARCHED and V3FULL[probe]
  PROBE_ONLY, is still built by label_v3 here, on that input. h-6 was later CLOSED on t_false_real at the v3 block
  (K3-10)."""
from __future__ import annotations

import hashlib
import json
import re
from dataclasses import replace
from pathlib import Path

import pytest

import k3_zoo_v3 as z3
import test_k3_label_v3 as tlab
from telperion import vacuity_battery as vb

FIX = Path(__file__).parent / "fixtures" / "k3_block_190244Z.json"
FIXTURE_MD5 = "bb2c7ae849e353c3dc770da07728beaa"
RECORD_FILES = {"LINES.txt", "records/zoo/t_false_arrow.json", "records/zoo/t_inst.json",
                "records/zoo/t_fin0_after.json", "records/zoo/t_empty_mixed.json"}
DOC = json.loads(FIX.read_text(encoding="utf-8"))
V = DOC["values"]


def test_fixture_md5():
    assert hashlib.md5(FIX.read_bytes()).hexdigest() == FIXTURE_MD5
    assert DOC["run"] == "run_20261205T190244Z"


def test_fixture_sources_named_by_md5():
    assert set(DOC["sources"]) == RECORD_FILES
    assert all(re.fullmatch(r"[0-9a-f]{32}", m) for m in DOC["sources"].values())
    for key, v in V.items():
        assert v["source"] in RECORD_FILES and v["source_md5"] == DOC["sources"][v["source"]], key


# (row, side, field) -> fixture key; side "LABEL_V3" is the registered label
PAIRS = {("t_false_arrow", "today", "F"): "t_false_arrow/today F",
         ("t_false_arrow", "LABEL_V3", None): "t_false_arrow/LABEL_V3",
         ("t_inst", "today", "F"): "t_inst/today F",
         ("t_inst", "LABEL_V3", None): "t_inst/LABEL_V3",
         ("t_fin0_after", "expected", "V6FULL"): "t_fin0_after/expected V6FULL",
         ("t_empty_mixed", "today", "V6"): "t_empty_mixed/today V6",
         ("t_empty_mixed", "expected", "V6FULL"): "t_empty_mixed/expected V6FULL"}


@pytest.mark.parametrize("row,side,field", sorted(PAIRS, key=str), ids=lambda x: str(x))
def test_registry_equals_the_record(row, side, field):
    got = z3.LABEL_V3[row] if side == "LABEL_V3" else z3.REG[row][side][field]
    assert got == V[PAIRS[(row, side, field)]]["value"]


@pytest.mark.parametrize("row", ["t_fin0_after", "t_empty_mixed"])
def test_g3_g4_labels_unchanged(row):
    """The V6FULL FLAG is printed, but VACUOUS by the empty binder comes first: the measured label is the registered
    one, and label v3 on the (re-registered) input gives it."""
    assert V[f"{row}/LABEL_V3"]["value"] == z3.LABEL_V3[row] == vb.label_v3(tlab._new_input(row))


def test_h6_the_false_form_open_label_on_t_false_arrows_input():
    """j-2: the [elab only] False-form open label with F UNSEARCHED and V3FULL[probe] PROBE_ONLY, built by label_v3 from
    t_false_arrow's input with F set to UNSEARCHED. h-6 is CLOSED: the v3 block measured this string on t_false_real
    (run_20261206T173708Z; K3-10)."""
    x = tlab._new_input("t_false_arrow")
    x = replace(x, row=replace(x.row, F=z3.UNS))
    assert vb.label_v3(x) == (f"kernel-checked; open: V3=OPEN(no kernel record) | F: {z3.UNS} | UNCONDITIONAL | "
                              f"shape={z3.RS} | V3[probe]=PROBE_ONLY | V3FULL[probe]=PROBE_ONLY")
