"""S3c-1 (VACUITY_S3C_SHEET v0.2 8e743317, sections 2 and 3.2): the 35 S3b corpus theorems under label v3, as the two
K-3 Lean blocks recorded them, in the repository (G-1), with no Lean.

The rows are read from ONE fixture, tests/fixtures/k3_corpus_173708Z.json, through tests/k3_corpus_v3.py. An extraction
script outside this tree (s3/s3c/code/S3C_extract_corpus_v0.1.py) wrote it from the v3 block's 35 records
(run_20261206T173708Z, gate 733059bc), each checked against that run's RUNDIR list, and refused unless each equalled the
K-3 block's record of the same theorem (run_20261205T190244Z, gate af8df98b), which it also checked. The record files are
not in this tree, so CI cannot see them: this file pins the fixture's md5, and the fixture names each source and its md5s.

The three rebuild tests are the point (G-1): they run the shipped functions on the recorded Lean output, the calls the
block runner made (k3_block_v3.py bc33388c lines 564-566: telescope.examined_of, telescope.full_columns,
telescope.same_telescope, vacuity_battery.label_v3 on the recorded Row), so a later change to either function that moves
a corpus value fails here. Nothing here is predicted: the values predate this file, so RED is weak on values and the
plants are the evidence (sheet 3.2, 3.3).
PROBE_ONLY is not "non-vacuous": it says one fixed tactic did not prove False (sheet section 2)."""
from __future__ import annotations

import hashlib
import importlib
import json
import re
from pathlib import Path

import pytest

FIX = Path(__file__).parent / "fixtures" / "k3_corpus_173708Z.json"
FIXTURE_MD5 = "f04f89895968cd883eef92ae4061cff8"
DOC = json.loads(FIX.read_text(encoding="utf-8"))
NAMES = sorted(DOC["rows"])


def _kc():
    """The registry module, imported per test (so each test, not the collection, fails while it is absent)."""
    return importlib.import_module("k3_corpus_v3")


def test_fixture_md5():
    assert hashlib.md5(FIX.read_bytes()).hexdigest() == FIXTURE_MD5
    assert DOC["run"] == "run_20261206T173708Z" and DOC["equal_to"] == "run_20261205T190244Z"


def test_sources_named_by_md5_and_the_35_names():
    import test_k3_label_v3 as tlab
    rows = DOC["rows"]
    assert len(rows) == 35 and set(rows) == {t for t, *_ in tlab.CORPUS_SHAPES}
    assert set(DOC["rundir_lists"]) == {DOC["run"], DOC["equal_to"]}
    for q, v in rows.items():
        assert v["source"] == f"records/corpus/{q}.json", q
        assert re.fullmatch(r"[0-9a-f]{32}", v["source_md5"]) and re.fullmatch(r"[0-9a-f]{32}", v["block1_md5"]), q


@pytest.mark.parametrize("q", NAMES)
def test_label_rebuilt_from_the_record(q):
    """label_v3 on the recorded Row, with examined, full and same rebuilt from the recorded TELE and S3 (the runner's
    label_of), equals the recorded label."""
    kc = _kc()
    assert kc.label_rebuilt(q) == kc.ROWS[q]["label_v3"]


@pytest.mark.parametrize("q", NAMES)
def test_examined_rebuilt_from_pknm_and_premises(q):
    kc = _kc()
    from telperion.kernel import telescope as T
    assert T.examined_of(kc.tele_of(q), kc.s3_of(q)) == kc.ROWS[q]["examined"]


@pytest.mark.parametrize("q", NAMES)
def test_full_columns_rebuilt_from_tele(q):
    kc = _kc()
    from telperion.kernel import telescope as T
    assert T.full_columns(kc.tele_of(q), kc.s3_of(q)) == kc.full_of(q)


def test_section_2_counts():
    """Sheet section 2: 8 / 18 / 7 / 2; V6FULL FLAG on 2; F NOT_REFUTED 9 and UNSEARCHED 26; TELE FALSE INCOMPLETE 5."""
    kc = _kc()
    assert {g: len(v) for g, v in kc.groups().items()} == {"ordinary, named": 8, "ordinary, arrows": 18,
                                                            "ordinary, no hypotheses": 7, "refutation": 2}
    rows = kc.ROWS.values()
    assert sorted(q for q in kc.ROWS if kc.ROWS[q]["full"]["V6FULL"].startswith("FLAG(")) == \
        ["BernoulliInequality.bernoulli_k2", "G1.SturmPositive.sturm_x2_plus_1"]
    assert sum(r["S3"]["F"].startswith("NOT_REFUTED") for r in rows) == 9
    assert sum(r["S3"]["F"].startswith("UNSEARCHED") for r in rows) == 26
    assert sum(r["tele"]["false"] == "INCOMPLETE" for r in rows) == 5


def test_r1_rows_are_exactly_the_unexamined_and_read_n_of_n():
    """R-1 (S3b's review 9968fc84): the 20 rows whose hypotheses the old split never examined. Each reads
    UNEXAMINED(0 of n) and n/n on the full telescope; no other row reads UNEXAMINED."""
    kc = _kc()
    assert len(kc.R1) == 20
    assert {q for q, r in kc.ROWS.items() if r["examined"].startswith("UNEXAMINED")} == set(kc.R1)
    for q in kc.R1:
        n = kc.ROWS[q]["pknm"][2]
        assert kc.ROWS[q]["examined"] == f"UNEXAMINED(0 of {n})" and kc.ROWS[q]["full"]["examined_full"] == f"{n}/{n}", q


def test_no_ordinary_row_reads_v3full_vacuous_and_the_refutation_probes():
    kc = _kc()
    ordinary = [q for q, r in kc.ROWS.items() if not r["row"]["shape"].startswith("refutation")]
    assert len(ordinary) == 33 and all(kc.ROWS[q]["full"]["V3FULL"] == "PROBE_ONLY" for q in ordinary)
    assert {q: (kc.ROWS[q]["full"]["V3FULL"], kc.ROWS[q]["full"]["V3FULL_probe"]) for q in kc.ROWS
            if q not in ordinary} == {"G1.SOSRef.sos_ref_x2_plus_1": ("N/A(refutation)", "PROBE_ONLY"),
                                      "G1.SOSRef.sos_ref_x_nonneg_and_x_plus_1": ("N/A(refutation)", "VACUOUS")}


def test_g2_rows_carry_their_measured_v6full():
    """G-2: the six "may FLAG" rows (F-5) were MEASURED, not registered; here they are registered from the record. One
    flags (sturm_x2_plus_1, positivity: true of the statement); five read "-"."""
    kc = _kc()
    assert set(kc.G2_ROWS) == {"G1.PolyaZeros.polya_zeros_cauchy", "G1.PolyaZeros.polya_zeros_cpr_near_tie",
                               "G1.RationalIdentity.rational_identity_g1v1",
                               "G1.RationalIdentity.rational_identity_g2_product",
                               "G1.SturmPositive.sturm_x2_plus_1", "G1.SturmPositive.sturm_x2_minus_3x_plus_3"}
    assert all(kc.G2_V6FULL[q] == kc.ROWS[q]["full"]["V6FULL"] for q in kc.G2_ROWS)
    assert {q for q in kc.G2_ROWS if kc.G2_V6FULL[q] != "-"} == {"G1.SturmPositive.sturm_x2_plus_1"}
    assert kc.G2_V6FULL["G1.SturmPositive.sturm_x2_plus_1"] == "FLAG(conclusion provable without hypotheses: positivity)"
