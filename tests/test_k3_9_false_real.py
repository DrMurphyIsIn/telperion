"""K-3 K3-9: the zoo row t_false_real for h-6 (K3_9_SHEET_NOTE v0.1 31ff402a; bb REVIEW_K3_9_NOTE_v0.1 02e65d8c, p-1,
Q-1, Q-2, Q-6), with no Lean.

h-6: the [elab only] False-form open label with F UNSEARCHED and V3FULL[probe] PROBE_ONLY (the K-3 block measured F
REFUTED on t_false_arrow). It met Lean on t_false_real at the v3 block (run_20261206T173708Z): h-6 CLOSED.
- p-1: its statement and proof are sos_ref_x2_plus_1's, which built at the K-3 block and read V3FULL[probe]
  PROBE_ONLY there (LINES.txt 6b267b4b line 62). They are copied by extraction from the frozen corpus file, never
  typed.
- K3-10 (bb t-3): F, V3FULL[probe] and the label are MEASURED (read from the K3-10 fixture, k3_block_173708Z.json);
  EITHER ("PROBE_ONLY or VACUOUS") stays as the bound the v3 runner read. Read with VACUOUS, the label would have been
  string B, which is NOT h-6's combination.
No Lean runs here."""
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
    """Measured at the v3 block: h-6 CLOSED (K3-10). The same string test_k3_8_reregister's j-2 test builds on
    t_false_arrow's input with F UNSEARCHED."""
    assert z3.LABEL_V3[ROW] == (f"kernel-checked; open: V3=OPEN(no kernel record) | F: {z3.UNS} | UNCONDITIONAL | "
                                f"shape={z3.RS} | V3[probe]=PROBE_ONLY | V3FULL[probe]=PROBE_ONLY")


def test_the_three_fields_are_measured():
    """K3-10 (bb t-3): F, V3FULL[probe] and the label are MEASURED, no longer predicted; the block read h-6's values;
    EITHER is unchanged and holds the measured V3FULL[probe]."""
    exp = z3.REG[ROW]["expected"]
    assert "predicted" not in exp
    assert {(ROW, "today", "F"), (ROW, "expected", "V3FULL[probe]"), (ROW, "LABEL_V3", None)} <= set(z3.MEASURED_IN)
    assert exp["V3FULL[probe]"] == "PROBE_ONLY" and z3.REG[ROW]["today"]["F"] == z3.UNS
    assert z3.EITHER[ROW] == {"V3FULL[probe]": ("PROBE_ONLY", "VACUOUS")}
    assert exp["V3FULL[probe]"] in z3.EITHER[ROW]["V3FULL[probe]"]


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
