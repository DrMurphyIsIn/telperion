"""S3c-1 (VACUITY_S3C_SHEET v0.2 8e743317, section 3.2): the 35 S3b corpus theorems under label v3, as recorded by the
v3 Lean block (run_20261206T173708Z, gate 733059bc) and equal record for record to the K-3 block's (run_20261205T190244Z,
gate af8df98b). Test data only: nothing here runs Lean.

Every value is read from tests/fixtures/k3_corpus_173708Z.json by its key, never typed (the extraction script and its
refusals: s3/s3c/code/S3C_extract_corpus_v0.1.py, outside this tree). The rebuild helpers make the objects the block
runner made from the same recorded fields (k3_block_v3.py bc33388c lines 564-566), so the tests run the shipped
functions on recorded Lean output. The only typed values are two registrations named by S3b's review (9968fc84, R-1):
the 15 theorems outside R-1, and G-2's six names (F-5's "may FLAG" rows)."""
from __future__ import annotations

import json
from dataclasses import fields
from pathlib import Path

from telperion import vacuity_battery as vb
from telperion.checks.vacuity_sections import S3Columns
from telperion.kernel import telescope as T

FIX = Path(__file__).parent / "fixtures" / "k3_corpus_173708Z.json"
DOC = json.loads(FIX.read_text(encoding="utf-8"))
ROWS: dict = DOC["rows"]

_S3_FIELDS = {f.name for f in fields(S3Columns)}


def s3_of(q: str) -> S3Columns:
    """S3's columns as recorded (the fixture leaves out only olean_sha256 and axioms, which no column reads)."""
    return S3Columns(**{k: v for k, v in ROWS[q]["S3"].items() if k in _S3_FIELDS})


def tele_of(q: str) -> T.TeleResult:
    """TELE's result: the recorded pknm and FALSE / TRIV / V5 statuses."""
    t = ROWS[q]["tele"]
    return T.TeleResult(t["status"], *ROWS[q]["pknm"], t["false"], t["triv"], t["v5"], t["detail"])


def row_of(q: str) -> vb.Row:
    """The battery Row as recorded (the runner's vp.battery_row result, line 695)."""
    return vb.Row(**ROWS[q]["row"])


def full_of(q: str) -> T.FullColumns:
    """The six recorded full columns."""
    return T.FullColumns(**ROWS[q]["full"])


def label_rebuilt(q: str) -> str:
    """The runner's label_of (lines 564-566) on recorded inputs: examined, full and same rebuilt from TELE and S3."""
    tele, s3 = tele_of(q), s3_of(q)
    x = vb.LabelV3Input(row=row_of(q), examined=T.examined_of(tele, s3), full=T.full_columns(tele, s3),
                        same=T.same_telescope(tele, s3), head=s3.HEAD, author=None)
    return vb.label_v3(x)


# S3b's review R-1 (9968fc84): "P-2 = 0 is a statement about 8 theorems (the 5 Bernoulli rows, le_pow_mul_of_le_mul,
# padicValRat_mul3, wz_row_invariant)"; 7 "truly have none: binom_2n_wz, rational_sos_motzkin and the five v23 rows".
# R-1 is the other 20.
NAMED_8 = ("bernoulli_k2", "bernoulli_k3", "bernoulli_k4", "bernoulli_k5", "bernoulli_k6", "le_pow_mul_of_le_mul",
           "padicValRat_mul3", "wz_row_invariant")
NO_HYP_7 = ("binom_2n_wz", "rational_sos_motzkin", "v23_root_num", "v23_root_den", "v23_child_num", "v23_child_den",
            "v23_tree_denominator")
R1 = tuple(q for q in ROWS if q.rsplit(".", 1)[1] not in NAMED_8 + NO_HYP_7)

# G-2 (sheet section 0): F-5's six "may FLAG" rows, measured at L6 and registered here from the record
G2_ROWS = ("G1.PolyaZeros.polya_zeros_cauchy", "G1.PolyaZeros.polya_zeros_cpr_near_tie",
           "G1.RationalIdentity.rational_identity_g1v1", "G1.RationalIdentity.rational_identity_g2_product",
           "G1.SturmPositive.sturm_x2_plus_1", "G1.SturmPositive.sturm_x2_minus_3x_plus_3")
G2_V6FULL = {q: ROWS[q]["full"]["V6FULL"] for q in G2_ROWS}


def groups() -> dict:
    """Sheet section 2's four groups, by the recorded shape and examined."""
    out: dict = {"ordinary, named": [], "ordinary, arrows": [], "ordinary, no hypotheses": [], "refutation": []}
    for q, r in ROWS.items():
        if r["row"]["shape"].startswith("refutation"):
            out["refutation"].append(q)
        elif r["examined"].startswith("UNEXAMINED"):
            out["ordinary, arrows"].append(q)
        elif r["examined"].startswith("N/A"):
            out["ordinary, no hypotheses"].append(q)
        else:
            out["ordinary, named"].append(q)
    return out
