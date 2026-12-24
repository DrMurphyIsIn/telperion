"""L1 as a tool feature, staging 2 (amendment A-2 item 3; bb R-423, R-431, R-443; the note
arch/r2/r1c/L1_NOTE_v0.2_scratch.md): the rung L1, its record, and the coverage table in docs/TRUST.md. No Lean.

- R-1: telperion.trust.claims gains Rung (L0, L1) and RUNG_SENTENCE. No door prints a rung. Status, SENTENCE,
  KERNEL_EXIT, STAGE_SENTENCE, NONKERNEL_SENTENCE, GATE_STAGES and RESERVED_EXIT are unchanged (a frozen copy).
  L1's words name the builder as what it is ("built by the emitter-kernel CI job ... not tied"), never "judge" nor
  "kernel-checked", and so do the coverage heading and its "does NOT show" lines.
- R-2: telperion.trust.coverage.load_record refuses a record whose run id is "-", whose md5 is not the recorded one,
  or whose ENV digest or Lean commit is not the pinned one.
- R-3: the rule on fixed rows, each part failing alone, including the lapse when a module file changes (f-1).
- R-4: an INDEPENDENT re-reading of the record, written here and not imported from coverage, gives every module the
  same rung as coverage.
- R-5: docs/TRUST.md's coverage section says R-4's counts (test_r1c_o11_trust_doc holds TRUST.md equal to render()).
- R-6: the record's head line carries the ENV digest and the Lean commit, and its columns are the census's 15.
R-7 (the texts at HEAD against the record) is in tests/test_l1_record_texts.py, outside trust/.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
RECORDS = ROOT / "src" / "telperion" / "trust" / "records"
TSV = RECORDS / "census_twins_51522136285.tsv"
MAP = RECORDS / "census_map_51522136285.json"
CLEAN = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN = re.compile(r"judge|kernel-check", re.IGNORECASE)
#: R-1: md5 of the json of the tables that existed before the rung (taken at 98d51fe4)
FROZEN_TABLES_MD5 = "105bd49e625c8443122852c412b63175"
COLUMNS = ["row", "emitter_or_example", "kind", "text_md5", "bytes", "outcome", "class", "first_error", "claim",
           "masked_output_md5", "wall_s", "note", "axioms", "axioms_query_md5", "refusals"]


def coverage():
    from telperion.trust import coverage as cv
    return cv


# ---------------------------------------------------------------- R-1
def test_R1_the_rung_table_and_the_frozen_tables():
    from telperion.trust import claims as c
    assert [r.value for r in c.Rung] == ["L0", "L1"]
    t = {"Status": [s.value for s in c.Status], "SENTENCE": {k.value: v for k, v in c.SENTENCE.items()},
         "KERNEL_EXIT": {k.value: v for k, v in c.KERNEL_EXIT.items()}, "STAGE_SENTENCE": c.STAGE_SENTENCE,
         "NONKERNEL_SENTENCE": c.NONKERNEL_SENTENCE, "GATE_STAGES": list(c.GATE_STAGES),
         "RESERVED_EXIT": c.RESERVED_EXIT}
    assert hashlib.md5(json.dumps(t, sort_keys=True).encode()).hexdigest() == FROZEN_TABLES_MD5
    l1 = c.RUNG_SENTENCE[c.Rung.L1]
    assert "built by the emitter-kernel CI job in the pinned environment, not tied" in l1 and l1.isascii()
    assert not FORBIDDEN.search(l1), l1
    from telperion.trust import trust_doc
    for text in (trust_doc.COVERAGE_HEADING, *trust_doc.COVERAGE_NOT_SHOWN):
        assert not FORBIDDEN.search(text), text


# ---------------------------------------------------------------- R-2
def _variant(tmp_path, edit):
    lines = TSV.read_text(encoding="utf-8").split("\n")
    lines[0] = edit(lines[0])
    p = tmp_path / "v.tsv"
    p.write_text("\n".join(lines), encoding="utf-8")
    return p


def test_R2_load_record_refuses_what_is_not_the_record(tmp_path):
    cv = coverage()
    rec = cv.load_record()
    assert rec["run"] == "51522136285" and len(rec["rows"]) == 127
    for name, edit in (("run", lambda h: h.replace("run 51522136285", "run -")),
                       ("digest", lambda h: h.replace("8da859f4", "0da859f4")),
                       ("lean", lambda h: h.replace("eb6cafb7", "0b6cafb7"))):
        p = _variant(tmp_path, edit)
        rec_md5 = hashlib.md5(p.read_bytes()).hexdigest()
        with pytest.raises(cv.RecordError):                      # the md5 is right for the file, the field is not
            cv.load_record(tsv=p, record=dict(cv.RECORD, tsv_md5=rec_md5))
        with pytest.raises(cv.RecordError):                      # and the recorded md5 refuses it anyway
            cv.load_record(tsv=p)
    with pytest.raises(cv.RecordError):
        cv.load_record(record=dict(cv.RECORD, map_md5="0" * 32))


# ---------------------------------------------------------------- R-3
def _row(row, who, kind, outcome="BUILT", claim="-", axioms="-", refusals="-"):
    return {"row": row, "emitter_or_example": who, "kind": kind, "outcome": outcome, "claim": claim,
            "axioms": axioms, "refusals": refusals}


def _rec(rows, adapters, modules):
    return {"run": "R", "commit": "C", "rows": rows, "map": {"adapters": adapters, "modules": modules}}


def _pair(nn, who, **kw):
    t = dict(outcome="BUILT", axioms="Classical.choice,Quot.sound,propext", refusals="none")
    f = dict(outcome="NOT BUILT", claim="AT its claim")
    t.update({k[2:]: v for k, v in kw.items() if k.startswith("t_")})
    f.update({k[2:]: v for k, v in kw.items() if k.startswith("f_")})
    return [_row(f"S1.{nn}", who, "true", **t), _row(f"S1T.{nn}", who, "forged", **f)]


@pytest.mark.parametrize("case, kw, want", [
    ("all good", {}, ("L1", None)),
    ("true not built", {"t_outcome": "NOT BUILT", "t_axioms": "-", "t_refusals": "-"}, ("L0", "true twin")),
    ("forged built", {"f_outcome": "BUILT", "f_claim": "-"}, ("L0", "forged twin built")),
    ("forged off its claim", {"f_claim": "NOT at its claim (c-a: ...)"}, ("L0", "sample only")),
    ("an axiom outside", {"t_axioms": "Classical.choice,Quot.sound,propext,sorryAx"}, ("L0", "axioms")),
    ("a refused token", {"t_refusals": "native_decide@7"}, ("L0", "refused token")),
])
def test_R3_the_rule_each_part_alone(case, kw, want):
    cv = coverage()
    rec = _rec(_pair("01", "AEmitter", **kw), {"AEmitter": "telperion.emit_a"}, {"telperion.emit_a": "m" * 32})
    rung, why = cv.rungs(rec, md5_now=lambda m: "m" * 32)["telperion.emit_a"]
    assert rung.value == want[0], (case, rung, why)
    assert want[1] is None or want[1] in why, (case, why)


def test_R3_two_adapters_one_failing_and_the_lapse():
    cv = coverage()
    rows = _pair("01", "AEmitter") + _pair("02", "BEmitter", f_outcome="BUILT", f_claim="-")
    rec = _rec(rows, {"AEmitter": "telperion.emit_ab", "BEmitter": "telperion.emit_ab"},
               {"telperion.emit_ab": "m" * 32, "telperion.emit_c": "c" * 32})
    got = cv.rungs(rec, md5_now=lambda m: {"telperion.emit_ab": "m" * 32, "telperion.emit_c": "c" * 32}[m])
    assert got["telperion.emit_ab"][0].value == "L0"                       # one of two adapters fails
    assert got["telperion.emit_c"] == (cv.Rung.L0, "no sample with a must-fail twin")
    rec = _rec(_pair("01", "AEmitter"), {"AEmitter": "telperion.emit_a"}, {"telperion.emit_a": "m" * 32})
    rung, why = cv.rungs(rec, md5_now=lambda m: "x" * 32)["telperion.emit_a"]   # f-1: the module file changed
    assert rung.value == "L0" and why == "changed since run R"


# ---------------------------------------------------------------- R-4 (independent of coverage's rule)
def _head_md5(module: str) -> str | None:
    """The module's file at HEAD, hashed here (bb R-451 r-1: the independent reading applies the lapse key itself)."""
    p = ROOT / "src" / (module.replace(".", "/") + ".py")
    return hashlib.md5(p.read_bytes()).hexdigest() if p.is_file() else None


def _axioms(cell: str) -> set:
    """Row 83: an axioms cell as a set; "none" and "" are no axioms (as trust/coverage.py reads them)."""
    return set() if cell in ("none", "") else set(cell.split(","))


def _independent() -> dict[str, str]:
    rows = [dict(zip(COLUMNS, ln.split("\t"))) for ln in TSV.read_text(encoding="utf-8").splitlines()[2:]
            if ln.strip()]
    rec_map = json.loads(MAP.read_text(encoding="utf-8"))
    by_emitter: dict[str, list] = {}
    for r in rows:
        if r["kind"] in ("true", "forged"):
            by_emitter.setdefault(r["emitter_or_example"], []).append(r)
    out = {}
    for mod, md5 in rec_map["modules"].items():
        ems = [e for e, m in rec_map["adapters"].items() if m == mod]
        ok = bool(ems) and _head_md5(mod) == md5                        # the lapse key, then the twin rule
        for e in ems:
            t = next(r for r in by_emitter[e] if r["kind"] == "true")
            f = next(r for r in by_emitter[e] if r["kind"] == "forged")
            ok = ok and t["outcome"] == "BUILT" and _axioms(t["axioms"]) <= CLEAN \
                and t["refusals"] == "none" and f["outcome"] == "NOT BUILT" and f["claim"].startswith("AT its claim")
        out[mod] = "L1" if ok else "L0"
    return out


def test_R4_an_independent_reading_agrees_module_by_module():
    cv = coverage()
    got = {m: r.value for m, (r, _why) in cv.rungs().items()}
    assert got == _independent()



def test_R4_reads_an_axioms_cell_none_as_empty(tmp_path, monkeypatch):
    """Row 83 (bb R-456 n-3; R-508 f-2): an axioms cell "none" means no axioms, to BOTH readers. On one copy of the
    record's rows with one L1 module's true-twin axioms set to "none", the independent reading and coverage's own
    reading (rungs, on the same rows) both still read that module L1."""
    cv = coverage()
    rec = cv.load_record()
    now = _independent()
    adapters = rec["map"]["adapters"]
    mod = next(m for m in sorted(rec["map"]["modules"]) if now[m] == "L1")
    emitter = sorted(e for e, m in adapters.items() if m == mod)[0]
    rows = [dict(r) for r in rec["rows"]]
    twin = next(r for r in rows if r["emitter_or_example"] == emitter and r["kind"] == "true")
    twin["axioms"] = "none"
    head, cols = TSV.read_text(encoding="utf-8").splitlines()[:2]
    copy = tmp_path / TSV.name
    copy.write_text("\n".join([head, cols, *("\t".join(r[c] for c in COLUMNS) for r in rows)]) + "\n",
                    encoding="utf-8")
    monkeypatch.setitem(globals(), "TSV", copy)
    assert _independent()[mod] == "L1", f"{mod}: the independent reading reads an axioms cell 'none' as an axiom"
    assert cv.rungs(record={**rec, "rows": rows})[mod][0] == cv.Rung.L1, f"{mod}: coverage's reading differs"


# ---------------------------------------------------------------- R-5
def test_R5_trust_md_says_the_records_counts():
    want = _independent()
    text = (ROOT / "docs" / "TRUST.md").read_text(encoding="utf-8")
    n1, n0 = sum(v == "L1" for v in want.values()), sum(v == "L0" for v in want.values())
    assert f"| `L1` | {n1} |" in text and f"| `L0` | {n0} |" in text, (n1, n0)


# ---------------------------------------------------------------- R-6
def test_R6_the_records_head_line_and_columns():
    cv = coverage()
    head, cols = TSV.read_text(encoding="utf-8").splitlines()[:2]
    assert f"content digest {cv.PINNED_ENV_DIGEST}" in head and f"lean commit {cv.PINNED_LEAN_COMMIT}" in head
    assert "run 51522136285" in head and "commit 052b5689d91ecf873dd35ccc0bc0e32dd9dd0860" in head
    assert cols.split("\t") == COLUMNS
    assert hashlib.md5(TSV.read_bytes()).hexdigest() == cv.RECORD["tsv_md5"] == "b5ce2997c73e586ccbc4d8527758ccbf"
