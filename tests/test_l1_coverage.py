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
L2 staging 2 (bb R-703; L2_STAGING2_SHEET v0.1): R-4 and R-5 also read L2, by each module's HIGHEST rung;
test_R7_* to test_R10_* below are L2's (the record loader, the rule, the 10 and the 1, the sentence).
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
#: R-1: md5 of the json of the tables that existed before the rung (R-1; taken at 98d51fe4; moved at S1A1 for a-1's
#: [BC] tables)
FROZEN_TABLES_MD5 = "a171ae1a9150afe14f66f26bbd56b8ea"
COLUMNS = ["row", "emitter_or_example", "kind", "text_md5", "bytes", "outcome", "class", "first_error", "claim",
           "masked_output_md5", "wall_s", "note", "axioms", "axioms_query_md5", "refusals"]


def coverage():
    from telperion.trust import coverage as cv
    return cv


# ---------------------------------------------------------------- R-1
def test_R1_the_rung_table_and_the_frozen_tables():
    from telperion.trust import claims as c
    assert [r.value for r in c.Rung] == ["L0", "L1", "L2", "L3"]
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


#: L2 staging 2: the L2 record, read here independently of coverage (its own parse and its own rule).
L2_TSV = RECORDS / "l2_readings_51704066332.tsv"
L2_HEAD = "row\temitter\tmodule\ttext_md5\texit\twall_s\tV3FULL\topen_columns\texamined_full\tnote"
_L2_BAD = ("VACUOUS", "REFUTED", "INCONSISTENT", "ERROR")


def _L2_ROWS() -> dict:
    """{emitter class: row} of the L2 record; the plant row is never a module's reading."""
    lines = L2_TSV.read_text(encoding="utf-8").splitlines()
    head = lines[0].split("\t")
    rows = [dict(zip(head, ln.split("\t"))) for ln in lines[1:] if ln.strip()]
    return {r["emitter"]: r for r in rows if r["row"] != "L2.PLANT"}


def _l2_reason(row, l1_text_md5):
    """The L2 rule (R-636 k-2/k-3; R-703 (i)): None when the reading passes, else the first reason."""
    if row is None:
        return "no vacuity reading recorded"
    if row["V3FULL"] == "-" or row["examined_full"] == "-":
        return "the vacuity reading was not read"
    if row["text_md5"] != l1_text_md5:
        return "the reading is not of the recorded text"
    if row["V3FULL"] in _L2_BAD:
        return row["V3FULL"]
    for e in (row["open_columns"].split(",") if row["open_columns"] else []):
        name = e.split("=", 1)[0]
        if name not in ("V4", "V9"):
            return f"open column {name}"
    ex = row["examined_full"]
    if ex == "N/A(no hypotheses)":
        return None
    m = re.fullmatch(r"(\d+)/(\d+)", ex)
    if m and int(m.group(1)) == int(m.group(2)) >= 1:
        return None
    if m and int(m.group(1)) < int(m.group(2)):
        return f"hypotheses examined {ex}"
    return f"hypotheses not examined: {ex}"


L3_TSV = RECORDS / "l3_readings_52147108973.tsv"       # L3B2 item 2: the record of run 52147108973
L3_HEAD = ("row\temitter\tmodule\tkind\ttwin_md5\tcert_md5\tstmt_md5\tcert_body_md5\ttwin_body_md5\tstatus\t"
           "verdict_row\tverdict_emitter\tattributed\taxioms\twall_s\tnote")
_L3_REFUSALS = ("KERNEL_REJECTED", "NOT_TIED")


def _L3_ROWS() -> list:
    lines = L3_TSV.read_text(encoding="utf-8").splitlines()
    assert lines[0] == L3_HEAD
    head = lines[0].split("\t")
    return [dict(zip(head, ln.split("\t"))) for ln in lines[1:] if ln.strip()]


def _l3_reason(rows, emitter, l1_true_md5, l1_forged_md5):
    """The L3 rule (L3S2 sheet v0.1 section 4; bb 6bca4511, s-3; v-1), test-side: None, or the first reason."""
    def one(kind, who=emitter):
        return next((r for r in rows if r.get("kind") == kind and r.get("emitter") == who), None)
    t = one("true")
    if t is None:
        return "no tie reading recorded"
    if t.get("twin_md5") != l1_true_md5 or t.get("cert_body_md5") is None \
            or t.get("cert_body_md5") != t.get("twin_body_md5"):
        return "the tie is not of the recorded text"
    if t.get("status") != "KERNEL_CHECKED":
        return f"tie {t.get('status')} at row {t.get('verdict_row')}"
    if t.get("attributed") != "True":
        return "not attributed"
    if t.get("verdict_emitter") != emitter:
        return f"tied by {t.get('verdict_emitter')}"
    outside = sorted(set(filter(None, (t.get("axioms") or "").split(","))) - CLEAN)
    if outside:
        return "axioms outside the clean set: " + ",".join(outside)
    f = one("forged")
    if f is None:
        return "no forged reading recorded"
    if f.get("twin_md5") != l1_forged_md5 or f.get("cert_body_md5") is None \
            or f.get("cert_body_md5") != f.get("twin_body_md5"):
        return "the forged reading is not of the recorded text"
    if f.get("status") not in _L3_REFUSALS:
        return "forged twin not refused by name"
    p, sos = one("plant", "SOSEmitter"), one("true", "SOSEmitter")
    if p is None or sos is None or (p.get("status"), p.get("verdict_row"), p.get("verdict_emitter")) != \
            ("NOT_TIED", "6", "SOSEmitter") or p.get("cert_body_md5") != sos.get("cert_body_md5"):
        return "the run's plant was not refused"
    for q in rows:                                             # (e''), the user's choice: every other plant counts
        if q.get("kind") != "plant" or q.get("emitter") == "SOSEmitter":
            continue
        own = one("true", q.get("emitter"))
        if own is None or (q.get("status"), q.get("verdict_row"), q.get("verdict_emitter")) != \
                ("NOT_TIED", "6", q.get("emitter")) or q.get("cert_body_md5") != own.get("cert_body_md5"):
            return "the run's plant was not refused"
    return None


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
        if ok:                                                         # L2 rests on L1 (bb R-703)
            texts = {e: next(r for r in by_emitter[e] if r["kind"] == "true")["text_md5"] for e in ems}
            if all(_l2_reason(_L2_ROWS().get(e), texts[e]) is None for e in ems):
                out[mod] = "L2"
                forged = {e: next(r for r in by_emitter[e] if r["kind"] == "forged")["text_md5"] for e in ems}
                if all(_l3_reason(_L3_ROWS(), e, texts[e], forged[e]) is None for e in ems):
                    out[mod] = "L3"                                    # L3 rests on L2 (L3S2, bb 6bca4511)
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
    n3, n2, n1, n0 = (sum(v == r for v in want.values()) for r in ("L3", "L2", "L1", "L0"))   # by the HIGHEST rung
    assert f"| `L3` | {n3} |" in text and f"| `L2` | {n2} |" in text and f"| `L1` | {n1} |" in text \
        and f"| `L0` | {n0} |" in text, (n3, n2, n1, n0)


# ---------------------------------------------------------------- R-6
def test_R6_the_records_head_line_and_columns():
    cv = coverage()
    head, cols = TSV.read_text(encoding="utf-8").splitlines()[:2]
    assert f"content digest {cv.PINNED_ENV_DIGEST}" in head and f"lean commit {cv.PINNED_LEAN_COMMIT}" in head
    assert "run 51522136285" in head and "commit 052b5689d91ecf873dd35ccc0bc0e32dd9dd0860" in head
    assert cols.split("\t") == COLUMNS
    assert hashlib.md5(TSV.read_bytes()).hexdigest() == cv.RECORD["tsv_md5"] == "b5ce2997c73e586ccbc4d8527758ccbf"


# ---------------------------------------------------------------- L2 (staging 2: R-7 to R-10)
def _l2_row(**kw) -> dict:
    base = {"row": "S1.99", "emitter": "XEmitter", "module": "Census_T99", "text_md5": "m" * 32, "exit": "13",
            "wall_s": "55.0", "V3FULL": "PROBE_ONLY", "open_columns": "V4=PROBE_ONLY,V9=UNDECLARED",
            "examined_full": "2/2", "note": "-"}
    base.update(kw)
    return base


@pytest.mark.parametrize("case", ["loads", "wrong_md5", "wrong_header"])
def test_R7_load_l2_record(case, tmp_path):
    cv = coverage()
    if case == "loads":
        rec = cv.load_l2_record()
        assert (rec["run"], rec["commit"], len(rec["rows"])) == (
            "51704066332", "ee5470ab749d67d60ba0f04b484458286fd53b6e", 12)
        return
    data = L2_TSV.read_text(encoding="utf-8")
    bad = tmp_path / L2_TSV.name
    if case == "wrong_md5":
        bad.write_text(data + "\n", encoding="utf-8")
        with pytest.raises(cv.RecordError):
            cv.load_l2_record(tsv=bad)
    else:
        bad.write_text(data.replace("V3FULL", "V3", 1), encoding="utf-8")
        rec = {**cv.L2_RECORD, "tsv_md5": hashlib.md5(bad.read_bytes()).hexdigest()}
        with pytest.raises(cv.RecordError):
            cv.load_l2_record(tsv=bad, record=rec)


_R8 = [
    ("passes_na_no_hypotheses", "L1", _l2_row(examined_full="N/A(no hypotheses)"), "L2", None),
    ("passes_n_of_n", "L1", _l2_row(), "L2", None),
    ("refuses_not_l1", "L0", _l2_row(), "L0", "the L1 reason"),
    ("refuses_no_reading", "L1", None, "L1", "no vacuity reading recorded"),
    ("refuses_field_missing", "L1", _l2_row(V3FULL="-"), "L1", "the vacuity reading was not read"),
    ("refuses_text_md5", "L1", _l2_row(text_md5="x" * 32), "L1", "the reading is not of the recorded text"),
    ("refuses_vacuous", "L1", _l2_row(V3FULL="VACUOUS"), "L1", "VACUOUS"),
    ("refuses_refuted", "L1", _l2_row(V3FULL="REFUTED"), "L1", "REFUTED"),
    ("refuses_inconsistent", "L1", _l2_row(V3FULL="INCONSISTENT"), "L1", "INCONSISTENT"),
    ("refuses_error", "L1", _l2_row(V3FULL="ERROR"), "L1", "ERROR"),
    ("refuses_open_column_f", "L1", _l2_row(open_columns="F=inconclusive(x),V4=PROBE_ONLY,V9=UNDECLARED"), "L1",
     "open column F"),
    ("refuses_open_column_v5", "L1", _l2_row(open_columns="V5=OPEN,V4=PROBE_ONLY"), "L1", "open column V5"),
    ("refuses_examined_k_of_n", "L1", _l2_row(examined_full="1/2"), "L1", "hypotheses examined 1/2"),
    ("refuses_examined_0_of_0", "L1", _l2_row(examined_full="0/0"), "L1", "hypotheses not examined: 0/0"),
    ("refuses_examined_other", "L1", _l2_row(examined_full="some"), "L1", "hypotheses not examined: some"),
]


@pytest.mark.parametrize("case,l1,row,rung,reason", _R8, ids=[c[0] for c in _R8])
def test_R8_the_l2_rule_each_reason(case, l1, row, rung, reason):
    """The rule, each reason alone, by coverage's own step: (rung value, reason). A module not at L1 keeps its L1
    reason; a refused L2 is L1 with the first failing reason; a passing reading is L2 with no reason."""
    cv = coverage()
    got = cv.l2_step(cv.Rung(l1), "the L1 reason" if l1 == "L0" else None, row, "m" * 32)
    assert (got[0].value, got[1]) == (rung, reason)


def test_R8_a_true_twin_without_text_md5_falls_to_l1():
    """bb R-704 g-1, R-705; ADDED AFTER RED (RED ran before the miss was found): a recorded L2 reading whose L1 true
    twin has no text_md5 column refuses by (b'), never a KeyError and never L2. R-3's rows carry no text_md5."""
    cv = coverage()
    rec = _rec(_pair("01", "AEmitter"), {"AEmitter": "telperion.emit_a"}, {"telperion.emit_a": "m" * 32})
    l2 = {"run": "R2", "commit": "C2", "rows": [_l2_row(emitter="AEmitter")]}
    got = cv.rungs(rec, md5_now=lambda m: "m" * 32, l2_record=l2)["telperion.emit_a"]
    assert got == (cv.Rung.L1, "the reading is not of the recorded text"), got


def test_R9_the_ten_and_the_one_by_the_record():
    cv = coverage()
    got = cv.rungs()
    l2 = sorted(m for m, (r, _w) in got.items() if r in (cv.Rung.L2, cv.Rung.L3))   # L3S2: at L2 or above
    assert l2 == ["telperion.emit_cone", "telperion.emit_constrained_sos", "telperion.emit_domination_ratio",
                  "telperion.emit_handelman", "telperion.emit_preordering_multiplier", "telperion.emit_rational_sos",
                  "telperion.emit_sos", "telperion.emit_symmetric_quad_d2", "telperion.emit_telescope",
                  "telperion.emit_zero_free_cosine"], l2
    assert got["telperion.emit_eventual_threshold"] == (cv.Rung.L1, "open column F")


def test_R10_the_l2_sentence():
    import r1c_example_files as X
    from telperion.trust import claims as c
    s = c.RUNG_SENTENCE[c.Rung.L2]
    assert s.isascii() and not FORBIDDEN.search(s), s
    assert X.offenders(s, s, False) == []


# ---------------------------------------------------------------- L3 (staging 2: R-11 to R-15)
L3_VERDICTS = {"L3.43": RECORDS / "L3_L3.43.verdict_52147108973.json",
               "L3.40": RECORDS / "L3_L3.40.verdict_52147108973.json",
               "L3.09": RECORDS / "L3_L3.09.verdict_52147108973.json",
               "L3.11": RECORDS / "L3_L3.11.verdict_52147108973.json"}


@pytest.mark.parametrize("case", ["loads", "wrong_md5", "wrong_header", "verdict_md5", "verdict_row_mismatch"])
def test_R11_load_l3_record(case, tmp_path):
    import shutil
    cv = coverage()
    if case == "loads":
        rec = cv.load_l3_record()
        assert (rec["run"], rec["commit"], len(rec["rows"]), sorted(rec["verdicts"])) == (
            "52147108973", "07c9967fff2faab0ca6499cf532b07eac8bfb90f", 10, ["L3.09", "L3.11", "L3.40", "L3.43"])
        return
    for p in (L3_TSV, *L3_VERDICTS.values()):
        shutil.copyfile(p, tmp_path / p.name)
    if case == "wrong_md5":
        (tmp_path / L3_TSV.name).write_text(L3_TSV.read_text(encoding="utf-8") + "\n", encoding="utf-8")
        with pytest.raises(cv.RecordError):
            cv.load_l3_record(records_dir=tmp_path)
    elif case == "wrong_header":
        t = tmp_path / L3_TSV.name
        t.write_text(t.read_text(encoding="utf-8").replace("cert_md5", "certmd5", 1), encoding="utf-8")
        record = dict(cv.L3_RECORD, tsv_md5=hashlib.md5(t.read_bytes()).hexdigest())
        with pytest.raises(cv.RecordError):
            cv.load_l3_record(record=record, records_dir=tmp_path)
    elif case == "verdict_md5":
        v = tmp_path / L3_VERDICTS["L3.43"].name
        v.write_bytes(v.read_bytes() + b"\n")                    # one byte more; its md5 is NOT recomputed
        with pytest.raises(cv.RecordError,
                           match=r"L3_L3\.43\.verdict_52147108973\.json: md5 is not the recorded one"):
            cv.load_l3_record(records_dir=tmp_path)
    else:
        v = tmp_path / L3_VERDICTS["L3.43"].name
        v.write_text(v.read_text(encoding="utf-8").replace('"row": "14"', '"row": "6"', 1), encoding="utf-8")
        verdicts = dict(cv.L3_RECORD["verdicts"], **{"L3.43": (v.name, hashlib.md5(v.read_bytes()).hexdigest())})
        with pytest.raises(cv.RecordError):
            cv.load_l3_record(record=dict(cv.L3_RECORD, verdicts=verdicts), records_dir=tmp_path)


def _l3_rows(drop=(), **kw) -> list:
    """Hand-made L3 rows for an emitter AEmitter, its forged twin, the SOS true row and the run's plant."""
    body, sbody = "b" * 32, "s" * 32
    base = {"true": {"row": "L3.01", "emitter": "AEmitter", "kind": "true", "twin_md5": "t" * 32,
                     "cert_body_md5": body, "twin_body_md5": body, "status": "KERNEL_CHECKED", "verdict_row": "14",
                     "verdict_emitter": "AEmitter", "attributed": "True",
                     "axioms": "Classical.choice,Quot.sound,propext"},
            "forged": {"row": "L3T.01", "emitter": "AEmitter", "kind": "forged", "twin_md5": "f" * 32,
                       "cert_body_md5": "g" * 32, "twin_body_md5": "g" * 32, "status": "KERNEL_REJECTED",
                       "verdict_row": "5", "verdict_emitter": "AEmitter", "attributed": "None", "axioms": "-"},
            "sos": {"row": "L3.43", "emitter": "SOSEmitter", "kind": "true", "cert_body_md5": sbody},
            "plant": {"row": "L3.PLANT", "emitter": "SOSEmitter", "kind": "plant", "cert_body_md5": sbody,
                      "status": "NOT_TIED", "verdict_row": "6", "verdict_emitter": "SOSEmitter"},
            "csos": {"row": "L3.11", "emitter": "ConstrainedSOSEmitter", "kind": "true", "cert_body_md5": "c" * 32},
            "plant2": {"row": "L3.PLANT2", "emitter": "ConstrainedSOSEmitter", "kind": "plant",
                       "cert_body_md5": "c" * 32, "status": "NOT_TIED", "verdict_row": "6",
                       "verdict_emitter": "ConstrainedSOSEmitter"}}
    for key, fields in kw.items():
        base[key].update(fields)
    return [{k: v for k, v in r.items() if (name, k) not in drop} for name, r in base.items() if name not in drop]


_R12 = [
    ("passes", "L2", {}, (), "L3", None),
    ("not_l2", "L1", {}, (), "L1", "the L2 reason"),
    ("no_row", "L2", {}, ("true",), "L2", "no tie reading recorded"),
    ("twin_md5", "L2", {"true": {"twin_md5": "x" * 32}}, (), "L2", "the tie is not of the recorded text"),
    ("body_md5", "L2", {"true": {"cert_body_md5": "x" * 32}}, (), "L2", "the tie is not of the recorded text"),
    ("not_checked", "L2", {"true": {"status": "NOT_TIED", "verdict_row": "6"}}, (), "L2", "tie NOT_TIED at row 6"),
    ("not_attributed", "L2", {"true": {"attributed": "None"}}, (), "L2", "not attributed"),
    ("wrong_emitter", "L2", {"true": {"verdict_emitter": "DirectPolyaEmitter"}}, (), "L2",
     "tied by DirectPolyaEmitter"),
    ("unclean_axioms", "L2", {"true": {"axioms": "Classical.choice,Quot.sound,propext,sorryAx"}}, (), "L2",
     "axioms outside the clean set: sorryAx"),
    ("no_forged", "L2", {}, ("forged",), "L2", "no forged reading recorded"),
    ("forged_body", "L2", {"forged": {"twin_md5": "x" * 32}}, (), "L2",
     "the forged reading is not of the recorded text"),
    ("forged_checked", "L2", {"forged": {"status": "KERNEL_CHECKED"}}, (), "L2", "forged twin not refused by name"),
    ("forged_no_verdict", "L2", {"forged": {"status": "NO_VERDICT"}}, (), "L2", "forged twin not refused by name"),
    ("plant_not_refused", "L2", {"plant": {"status": "KERNEL_CHECKED", "verdict_row": "14"}}, (), "L2",
     "the run's plant was not refused"),
    ("plant_body", "L2", {"plant": {"cert_body_md5": "x" * 32}}, (), "L2", "the run's plant was not refused"),
    ("missing_column", "L2", {}, (("true", "twin_body_md5"),), "L2", "the tie is not of the recorded text"),
    ("plant2_not_refused", "L2", {"plant2": {"status": "KERNEL_CHECKED", "verdict_row": "14"}}, (), "L2",
     "the run's plant was not refused"),
    ("plant2_body", "L2", {"plant2": {"cert_body_md5": "x" * 32}}, (), "L2", "the run's plant was not refused"),
    ("plant2_wrong_emitter", "L2", {"plant2": {"verdict_emitter": "SOSEmitter"}}, (), "L2",
     "the run's plant was not refused"),
]


@pytest.mark.parametrize("case,l2,kw,drop,rung,reason", _R12, ids=[c[0] for c in _R12])
def test_R12_the_l3_rule_each_reason(case, l2, kw, drop, rung, reason):
    """The rule (a) to (e), each reason alone, by coverage's own step. The axioms set is exactly s-3's."""
    cv = coverage()
    got = cv.l3_step(cv.Rung(l2), "the L2 reason" if l2 != "L2" else None, _l3_rows(drop, **kw), "AEmitter",
                     "t" * 32, "f" * 32)
    assert (got[0].value, got[1]) == (rung, reason)
    if l2 == "L2":                                              # the test-side reader agrees, reason for reason
        assert _l3_reason(_l3_rows(drop, **kw), "AEmitter", "t" * 32, "f" * 32) == reason


def test_R13_the_four_and_the_six_by_the_record():
    cv = coverage()
    got = cv.rungs()
    l3 = sorted(m for m, (r, _w) in got.items() if r is cv.Rung.L3)
    assert l3 == ["telperion.emit_cone", "telperion.emit_constrained_sos", "telperion.emit_rational_sos",
                  "telperion.emit_sos"], l3
    for m in ("telperion.emit_domination_ratio", "telperion.emit_handelman", "telperion.emit_preordering_multiplier",
              "telperion.emit_symmetric_quad_d2", "telperion.emit_telescope", "telperion.emit_zero_free_cosine"):
        assert got[m] == (cv.Rung.L2, "no tie reading recorded"), (m, got[m])


def test_R14_the_l3_sentence():
    import r1c_example_files as X
    from test_ek2_workflow import NAME
    from telperion.trust import claims as c
    from telperion.trust import trust_doc
    s = c.RUNG_SENTENCE[c.Rung.L3]
    word = NAME.removeprefix("telperion-")                      # z-4, e-2: the workflow word, from X14's name: line
    assert s.isascii() and not FORBIDDEN.search(s), s
    assert X.offenders(s, s, False) == []
    assert f"the {word} workflow" in s, s
    assert "orthant" in s and "not tied" in s
    for text in trust_doc.COVERAGE_NOT_SHOWN:
        assert not FORBIDDEN.search(text), text


def test_R15_the_vacuity_cells_from_the_record():
    cv = coverage()
    from telperion.trust import trust_doc
    rec = cv.load_l3_record()
    cells = {k: cv.l3_vacuity_cell(v) for k, v in rec["verdicts"].items()}
    assert cells == {
        "L3.43": "V3 PROBE_ONLY, UNEXAMINED(0 of 1); V4 WITNESSED; "
                 "V6 FLAG(conclusion provable without hypotheses: positivity)",
        "L3.40": "V3 PROBE_ONLY, UNEXAMINED(0 of 2); V4 WITNESSED; V6 -",
        "L3.09": "V3 PROBE_ONLY, UNEXAMINED(0 of 1); V4 WITNESSED; "
                 "V6 FLAG(conclusion provable without hypotheses: positivity)",
        "L3.11": "V3 PROBE_ONLY, UNEXAMINED(0 of 2); V4 WITNESSED; V6 -"}, cells
    text = (ROOT / "docs" / "TRUST.md").read_text(encoding="utf-8")
    section = text[text.index(trust_doc.COVERAGE_HEADING):]
    assert all(c in section for c in cells.values()) and "verified" not in section



def test_R16_the_users_l3_words():
    """L3B2 item 2 (bb r-7, f-B): the user's words held in the tables themselves, not only through TRUST.md."""
    from telperion.trust import claims as c
    from telperion.trust import trust_doc
    s = c.RUNG_SENTENCE[c.Rung.L3]
    assert "the run's planted unequal statements not tied" in s, s
    assert "is over more of the reals than the orthant" in s, s
    bullets = " ".join(trust_doc.COVERAGE_NOT_SHOWN)
    assert "the run's planted unequal statements not tied." in bullets, bullets
    assert "over more of the reals than the orthant, was tied" in bullets, bullets
