"""L1 staging 2, R-7 (bb R-431, R-443 e-3; also R-425 n-2): the record still describes the texts the tool makes TODAY.
Outside trust/ on purpose: it makes every census text again at HEAD, with tests/c7_census.py's own functions and no
Lean, and compares each md5 with the record (src/telperion/trust/records/census_twins_51522136285.tsv):
- every true and forged twin with its S1 / S1T row's text_md5;
- every AXQ query (axioms_query(true text, "Census_T<nn>")) with its S1 row's axioms_query_md5, where it BUILT;
- every committed frozen example file with its X.<name> row's text_md5.
A difference, a record row with no text at HEAD, or a text at HEAD with no record row fails, naming the rows. Then a
new run must be recorded. coverage.rung_of's lapse key is the module FILE; this row covers what that key cannot see:
lean.py's skeletons, helpers in other files, and the census adapters in negative_control.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

import c7_census as C

ROOT = Path(__file__).resolve().parents[1]
TSV = ROOT / "src" / "telperion" / "trust" / "records" / "census_twins_51522136285.tsv"
COLUMNS = ("row", "emitter_or_example", "kind", "text_md5", "bytes", "outcome", "class", "first_error", "claim",
           "masked_output_md5", "wall_s", "note", "axioms", "axioms_query_md5", "refusals")   # read by name (n-2)


def _record():
    rows = [dict(zip(COLUMNS, ln.split("\t"))) for ln in TSV.read_text(encoding="utf-8").splitlines()[2:]
            if ln.strip()]
    return {r["row"]: r for r in rows}


def _md5(text: str) -> str:
    return hashlib.md5(text.encode("utf-8")).hexdigest()


def test_R7_every_census_text_and_query_at_head_equals_the_record():
    rec = _record()
    now = {}
    for r in C.census_texts():
        for kind, sec in (("true", "S1"), ("forged", "S1T")):
            now[f"{sec}.{r['nn']}"] = ("text", _md5(r[kind]) if r[kind] is not None else None)
        if r["true"] is not None:
            now[f"S1.{r['nn']}:query"] = ("query", _md5(C.axioms_query(r["true"], f"Census_T{r['nn']}")))
    want = {}
    for k, row in rec.items():
        if row["kind"] in ("true", "forged"):
            want[k] = ("text", row["text_md5"])
            if row["kind"] == "true" and row["axioms_query_md5"] != "-":
                want[f"{k}:query"] = ("query", row["axioms_query_md5"])
    # a true twin that did not build has no recorded query; its query at HEAD is not compared
    for k in [k for k in now if k.endswith(":query") and k not in want and rec[k[:-6]]["outcome"] != "BUILT"]:
        del now[k]
    bad = sorted(k for k in set(now) | set(want) if now.get(k) != want.get(k))
    assert bad == [], f"{len(bad)} census text(s) at HEAD differ from the record (a new run must be recorded): {bad}"


def test_R7_every_frozen_example_file_at_head_equals_the_record():
    rec = {k[2:]: row for k, row in _record().items() if row["kind"] == "example"}
    now = {p.parent.parent.name: hashlib.md5(p.read_bytes()).hexdigest() for p in C.frozen_examples()}
    bad = sorted(n for n in set(now) | set(rec) if now.get(n) != (rec[n]["text_md5"] if n in rec else None))
    assert bad == [], f"frozen example file(s) at HEAD differ from the record: {bad}"
