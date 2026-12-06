"""K-3 K3-9: the zoo row t_false_real for h-6 (K3_9_SHEET_NOTE v0.1 31ff402a; bb REVIEW_K3_9_NOTE_v0.1 02e65d8c, p-1,
Q-1, Q-2, Q-6), with no Lean.

h-6: the [elab only] False-form open label with F UNSEARCHED and V3FULL[probe] PROBE_ONLY has not met Lean (the K-3
block measured F REFUTED on t_false_arrow). t_false_real is the row that can show it at the next block.
- p-1: its statement and proof are sos_ref_x2_plus_1's, which built at the K-3 block and read V3FULL[probe]
  PROBE_ONLY there (LINES.txt 6b267b4b line 62). They are copied by extraction from the frozen corpus file, never
  typed; the zoo module is a different file and the row has no emitter, so F and V3FULL[probe] stay PREDICTED.
- V3FULL[probe] is "PROBE_ONLY or VACUOUS" (EITHER); REG holds PROBE_ONLY, h-6's value. Read with VACUOUS, the
  label is string B, which is NOT h-6's combination.
Every value here is a registration or a prediction; nothing here is measured in Lean."""
from __future__ import annotations

import hashlib
from dataclasses import replace
from pathlib import Path

import pytest

import k3_zoo_v3 as z3
import test_k3_label_v3 as tlab
import test_k3_tele as ttele
from telperion import vacuity_battery as vb
from telperion.kernel import telescope as T

ROW = "t_false_real"
FROZEN = Path(__file__).resolve().parents[1] / "examples" / "sos_refutation" / "frozen" / "SOSRefutation.lean"


def _frozen_text() -> str:
    """sos_ref_x2_plus_1's statement and proof (lines 12-16 of the frozen corpus file), renamed."""
    assert hashlib.md5(FROZEN.read_bytes()).hexdigest() == ttele.SOSREF_SOURCES["S3bCorpus_SOSRefutation.lean"]
    block = FROZEN.read_text(encoding="utf-8").split("\n")[11:16]
    assert block[0].startswith("theorem sos_ref_x2_plus_1 : ")
    return "\n".join([block[0].replace("theorem sos_ref_x2_plus_1 ", f"theorem {ROW} ", 1), *block[1:]])


def test_the_row_text_and_flags():
    """p-1: the row's text is the block-built corpus text, renamed; no witness, no sorry; its own module."""
    row = next(r for r in z3.ZOO_V3 if r.name == ROW)
    assert row.lean == _frozen_text()
    assert row.witness is None and row.allow_sorry is False and row.module == f"S3Zoo_{ROW}"


@pytest.mark.parametrize("alt", ["PROBE_ONLY", "VACUOUS"])
def test_label_either(alt):
    """Each of EITHER's two V3FULL[probe] readings gives its registered string: _FR + the reading."""
    assert alt in z3.EITHER[ROW]["V3FULL[probe]"]
    x = tlab._new_input(ROW)
    x = replace(x, full=replace(x.full, V3FULL_probe=alt))
    assert vb.label_v3(x) == z3._FR + alt


def test_registered_label_is_the_h6_combination():
    """A prediction; not measured in Lean (h-6). The same string test_k3_8_reregister's j-2 test builds on
    t_false_arrow's input with F UNSEARCHED."""
    assert z3.LABEL_V3[ROW] == (f"kernel-checked; open: V3=OPEN(no kernel record) | F: {z3.UNS} | UNCONDITIONAL | "
                                f"shape={z3.RS} | V3[probe]=PROBE_ONLY | V3FULL[probe]=PROBE_ONLY")


def test_predicted_fields():
    """Q-1, Q-2: F and V3FULL[probe] are predicted (g-1); REG holds h-6's value, EITHER the bound."""
    exp = z3.REG[ROW]["expected"]
    assert exp["predicted"] == ("F", "V3FULL[probe]")
    assert z3.EITHER[ROW] == {"V3FULL[probe]": ("PROBE_ONLY", "VACUOUS")}
    assert exp["V3FULL[probe]"] == "PROBE_ONLY" and z3.REG[ROW]["today"]["F"] == z3.UNS


@pytest.mark.parametrize("false", ["PROVED CLEAN", "FAILED"])
def test_column_rule_either(false):
    """The full FALSE status through the column rule (as c-6's SOSREF test): PROVED CLEAN gives VACUOUS, FAILED gives
    PROBE_ONLY; both are in EITHER, with V3FULL N/A(refutation), examined[full] 1/1 and V6FULL "-"."""
    exp = z3.REG[ROW]["expected"]
    p, k, n, m = exp["pkm"]
    c = T.full_columns(ttele._counts(p, k, n, m, false=false, triv="NONE"), ttele._s3(p, head="HEAD OK False"))
    assert c.V3FULL_probe == ("VACUOUS" if false == "PROVED CLEAN" else "PROBE_ONLY")
    assert c.V3FULL_probe in z3.EITHER[ROW]["V3FULL[probe]"]
    assert (c.V3FULL, c.examined_full, c.V6FULL) == (exp["V3FULL"], exp["examined"], exp["V6FULL"])
