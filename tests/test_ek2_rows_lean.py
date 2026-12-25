"""The emitter-kernel-2 job's Lean file (EK2 item; bb's FIT of the EK2 note, Q-E2 and the S1.43 ruling).

The workflow .github/workflows/emitter-kernel-2.yml runs this file with --lean-block in the pinned env it builds; its
tables and raw Lean outputs go to $EK2_OUT (tests/ek2_helpers.ek2_out). Its first content is the BASE row: the census's
SOS pair (S1.43 true, S1T.43 forged), built again here by the census's rules, so each run of this job has a live
must-fail control and a build of the same work as the other Lean job's census. The pair's texts are held by md5
against the L1 record (src/telperion/trust/records/census_twins_51522136285.tsv). Later rows join by their own items.

Without TELPERION_LEAN_ENV the lean row skips; the N rows run anywhere.
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path

import pytest

import c7_census as C
import ek2_helpers as H

ROOT = Path(__file__).resolve().parents[1]
LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
needs_env = pytest.mark.skipif(not LEAN_ENV, reason="TELPERION_LEAN_ENV not set (built Mathlib project)")
BASE_EMITTER = "SOSEmitter"
BASE_ROWS = ("S1.43", "S1T.43")
RECORD = ROOT / "src" / "telperion" / "trust" / "records" / "census_twins_51522136285.tsv"
RECORD_MD5 = "b5ce2997c73e586ccbc4d8527758ccbf"


def _base_pair() -> dict:
    rows = [r for r in C.census_texts() if r["emitter"] == BASE_EMITTER]
    assert len(rows) == 1, [r["nn"] for r in rows]
    return rows[0]


def _record_md5s() -> dict:
    assert hashlib.md5(RECORD.read_bytes()).hexdigest() == RECORD_MD5
    out = {}
    for ln in RECORD.read_text(encoding="utf-8").splitlines()[2:]:
        f = ln.split("\t")
        if f and f[0] in BASE_ROWS:
            out[f[0]] = f[3]
    return out


def _md5(text: str) -> str:
    return hashlib.md5(text.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------- N: no Lean
def test_NB1_the_base_pair_is_the_census_sos_pair_of_the_l1_record():
    r, rec = _base_pair(), _record_md5s()
    assert r["nn"] == BASE_ROWS[0].split(".")[1], r["nn"]
    assert (_md5(r["true"]), _md5(r["forged"])) == (rec[BASE_ROWS[0]], rec[BASE_ROWS[1]]), rec


def test_NB2_the_base_table_is_written_with_its_head(tmp_path):
    rows = [{"row": "S1.43", "emitter": "E", "kind": "true", "text_md5": "a", "outcome": "BUILT", "claim": "-",
             "wall_s": 1.5},
            {"row": "S1T.43", "emitter": "E", "kind": "forged", "text_md5": "b", "outcome": "NOT BUILT",
             "claim": "AT its claim", "wall_s": 2.0}]
    p = H.write_base(tmp_path, rows)
    assert p == tmp_path / "base_readings.tsv"
    assert p.read_text(encoding="utf-8").splitlines() == [
        H.BASE_HEAD, "S1.43\tE\ttrue\ta\tBUILT\t-\t1.5", "S1T.43\tE\tforged\tb\tNOT BUILT\tAT its claim\t2.0"]


def test_NB3_the_base_rule_on_fakes():
    assert H.base_problems("BUILT", "NOT BUILT", True) == []
    assert H.base_problems("BUILT", "BUILT", None) == ["VOID: the forged twin BUILT"]
    assert H.base_problems("BUILT", "NOT BUILT", False) == ["VOID: the forged twin fails NOT at its claim"]
    assert H.base_problems("NOT BUILT", "NOT BUILT", True) == ["the true twin NOT BUILT"]


# ---------------------------------------------------------------- the Lean rows
@pytest.mark.lean
@needs_env
def test_B1_the_sos_pair_builds_and_its_forged_twin_fails_at_its_claim():
    from lean_env import session_trusted_manifest
    session_trusted_manifest(LEAN_ENV)
    r, rec = _base_pair(), _record_md5s()
    out = H.ek2_out()
    build = H.pinned_builder(LEAN_ENV, out)
    t_out, _t_fe, _t_raw, t_w = build(r["true"], f"Census_T{r['nn']}")
    f_out, _f_fe, f_raw, f_w = build(r["forged"], f"Census_F{r['nn']}")
    _line, at, host = C.claim_rule(r["true"], r["forged"], f_raw) if f_out != "BUILT" else (None, None, "-")
    claim = "-" if f_out == "BUILT" else ("AT its claim" if at else f"NOT at its claim ({host})")
    H.write_base(out, [
        {"row": BASE_ROWS[0], "emitter": BASE_EMITTER, "kind": "true", "text_md5": _md5(r["true"]),
         "outcome": t_out, "claim": "-", "wall_s": t_w},
        {"row": BASE_ROWS[1], "emitter": BASE_EMITTER, "kind": "forged", "text_md5": _md5(r["forged"]),
         "outcome": f_out, "claim": claim, "wall_s": f_w}])
    print(f"EK2 BASE {BASE_ROWS[0]} {t_out} {t_w}s | {BASE_ROWS[1]} {f_out} {claim} {f_w}s", flush=True)
    assert (_md5(r["true"]), _md5(r["forged"])) == (rec[BASE_ROWS[0]], rec[BASE_ROWS[1]])
    assert H.base_problems(t_out, f_out, at) == [], (t_out, f_out, claim)
