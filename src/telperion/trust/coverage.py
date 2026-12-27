"""Which emitter modules are at which rung, read from ONE recorded emitter-kernel run (amendment A-2 item 3; bb R-423,
R-431, R-443; stdlib only, KERNEL_BRIDGE_ARCH v0.3 L0). No git, no Lean, no import of an emitter module.

The record (records/, each file byte for byte, each named by md5 in RECORD):
- census_twins_<run>.tsv: the run's census table, from its CI artifact. Its first line names the commit, the run,
  the toolchain, the environment's content digest and the Lean commit. One row per built text: true and forged
  twins of each negative-control adapter, with outcome, claim (rule C), axioms and refused tokens.
- census_map_<run>.json: made from that commit by a named read-only script. It holds every emitter module
  discover_emitters() reaches with the md5 of its file, and each census adapter's emitter class with its __module__.

A module is L1 iff every census adapter of it, in that run, has:
- its true twin BUILT, with axioms within CLEAN_AXIOMS_ORDERED and no refused token;
- its forged twin NOT BUILT, AT its claim;
and the module's file at HEAD has the recorded md5 (an edit lapses it: "changed since run <run>").
Otherwise the module is L0, with its reason. A twin that is not a control makes the module "sample only".
tests/test_l1_record_texts.py holds the record's texts equal to what the tool makes at HEAD; that covers what the
file key cannot see (skeletons, helpers in other files, the adapters themselves).

A new run replaces the record only by a reviewed commit that adds that run's files, their md5s in RECORD, and the
regenerated docs/TRUST.md; old records stay.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Callable

from .claims import SAMPLE_ONLY, Rung
from .policy import CLEAN_AXIOMS_ORDERED

RECORDS = Path(__file__).resolve().parent / "records"
PACKAGE = Path(__file__).resolve().parents[1]                 # the telperion package folder
#: the pinned environment (C-7's env step pins the same two; tests/test_c7_emitter_kernel_workflow.py holds them equal)
PINNED_ENV_DIGEST = "8da859f4c664e45eccf5b386e375a315"
PINNED_LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
RECORD = {
    "run": "51522136285",
    "commit": "052b5689d91ecf873dd35ccc0bc0e32dd9dd0860",
    "tsv": "census_twins_51522136285.tsv",
    "tsv_md5": "b5ce2997c73e586ccbc4d8527758ccbf",
    "map": "census_map_51522136285.json",
    "map_md5": "99f58c9b96c3bc0fdf8875a081df038b",
}
#: Backlog row 89 (bb R-567 w-4, R-602): the top-level emit_*.py modules that define no emitter class (none that
#: discover_emitters() reaches), so the record's map and the coverage table do not list them. Recorded here, as plain
#: names; tests/test_r1c_classless_emitters.py holds this tuple equal to its rule at HEAD.
CLASSLESS = (
    "telperion.emit_borel_caratheodory", "telperion.emit_dirichlet_repr", "telperion.emit_domain_to_orthant",
    "telperion.emit_dominated_integrability", "telperion.emit_mt_cosine", "telperion.emit_nonneg_orthant",
    "telperion.emit_order_residue", "telperion.emit_preconnected_cover", "telperion.emit_primality",
    "telperion.emit_reexport", "telperion.emit_spectral_factorization", "telperion.emit_turan_box",
    "telperion.emit_zero_free_region",
)
#: L2 staging 2 (bb R-703): the record of check-built's vacuity readings, a byte copy of run 51704066332's
#: l2_readings.tsv (its census head line names the commit).
L2_RECORD = {
    "run": "51704066332",
    "commit": "ee5470ab749d67d60ba0f04b484458286fd53b6e",
    "tsv": "l2_readings_51704066332.tsv",
    "tsv_md5": "b36d109eb8d9f34fa169fc0d23f497f2",
}
L2_COLUMNS = ("row", "emitter", "module", "text_md5", "exit", "wall_s", "V3FULL", "open_columns",
              "examined_full", "note")
#: The rule's (c): a V3FULL that refuses L2 (R-636).
L2_REFUSING = ("VACUOUS", "REFUTED", "INCONSISTENT", "ERROR")
#: The rule's (d): the only columns that may stay open (R-636 k-3; R-703 Q-1 (i): an open F refuses).
L2_OPEN_ALLOWED = ("V4", "V9")
#: L3 staging 2 (bb 6bca4511, s-1 MET 0ce641f4); L3 batch 2 item 2: the record of the tie readings, byte copies of
#: emitter-kernel-2 run 52147108973's l3_readings.tsv and of its four true rows' verdict files. The TSV has no run
#: line (o9 C52), so the run and commit are written here from the CI read. Run 51867376104's record files are kept.
L3_RECORD = {
    "run": "52147108973",
    "commit": "07c9967fff2faab0ca6499cf532b07eac8bfb90f",
    "tsv": "l3_readings_52147108973.tsv",
    "tsv_md5": "0823f5d95e354ba7313f78b32363aad4",
    "verdicts": {"L3.43": ("L3_L3.43.verdict_52147108973.json", "f715dae65cbc4de3f060477b4f69bcc8"),
                 "L3.40": ("L3_L3.40.verdict_52147108973.json", "dc8fcf59ec677702be331ca510eeef19"),
                 "L3.09": ("L3_L3.09.verdict_52147108973.json", "1e025cfe9ee8c63daa75e0dd1bd4adb1"),
                 "L3.11": ("L3_L3.11.verdict_52147108973.json", "cf7109af43993bff04f9d7d3d14d6e20")},
}
L3_COLUMNS = ("row", "emitter", "module", "kind", "twin_md5", "cert_md5", "stmt_md5", "cert_body_md5",
              "twin_body_md5", "status", "verdict_row", "verdict_emitter", "attributed", "axioms", "wall_s", "note")
#: The rule's (c): the true row's axioms lie within exactly these (bb s-3).
L3_CLEAN = CLEAN_AXIOMS_ORDERED
#: The rule's (d): the only statuses that are the tie path refusing the forged twin by name (v-1).
L3_REFUSALS = ("KERNEL_REJECTED", "NOT_TIED")
COLUMNS = ("row", "emitter_or_example", "kind", "text_md5", "bytes", "outcome", "class", "first_error", "claim",
           "masked_output_md5", "wall_s", "note", "axioms", "axioms_query_md5", "refusals")


class RecordError(ValueError):
    """The record is not the one RECORD names, or not from CI, or not of the pinned environment."""


def load_record(tsv: Path | None = None, mapping: Path | None = None, record: dict | None = None) -> dict:
    """The record, checked: {run, commit, head, rows (dicts by COLUMNS), map}. Refuses (RecordError) a file whose md5
    is not RECORD's, a run id "-", or an ENV digest or Lean commit not the pinned one."""
    record = record or RECORD
    tsv = tsv or RECORDS / record["tsv"]
    mapping = mapping or RECORDS / record["map"]
    data, mdata = tsv.read_bytes(), mapping.read_bytes()
    if hashlib.md5(data).hexdigest() != record["tsv_md5"]:
        raise RecordError(f"{tsv.name}: md5 is not the recorded one")
    if hashlib.md5(mdata).hexdigest() != record["map_md5"]:
        raise RecordError(f"{mapping.name}: md5 is not the recorded one")
    lines = data.decode("utf-8").splitlines()
    head = lines[0]
    want = (f"commit {record['commit']} run {record['run']};", f"content digest {PINNED_ENV_DIGEST}",
            f"lean commit {PINNED_LEAN_COMMIT}")
    if record["run"] in ("", "-") or " run -;" in head or any(w not in head for w in want):
        raise RecordError(f"{tsv.name}: the head line is not of run {record['run']} in the pinned environment")
    if tuple(lines[1].split("\t")) != COLUMNS:
        raise RecordError(f"{tsv.name}: the columns are not the census's")
    rows = [dict(zip(COLUMNS, ln.split("\t"))) for ln in lines[2:] if ln.strip()]
    m = json.loads(mdata.decode("utf-8"))
    if (m.get("commit"), m.get("run"), m.get("tsv_md5")) != (record["commit"], record["run"], record["tsv_md5"]):
        raise RecordError(f"{mapping.name}: it is not of this record")
    return {"run": record["run"], "commit": record["commit"], "head": head, "rows": rows, "map": m}


def module_md5(module: str) -> str | None:
    """The md5 of a module's file at HEAD, under the package folder (None if it is gone)."""
    parts = module.split(".")
    if parts[0] != "telperion":
        return None
    p = PACKAGE.joinpath(*parts[1:]).with_suffix(".py")
    return hashlib.md5(p.read_bytes()).hexdigest() if p.is_file() else None


def _adapter_reason(rows: list[dict], emitter: str) -> str | None:
    t = next((r for r in rows if r["kind"] == "true" and r["emitter_or_example"] == emitter), None)
    f = next((r for r in rows if r["kind"] == "forged" and r["emitter_or_example"] == emitter), None)
    if t is None or f is None:
        return f"{emitter}: a twin row is missing from the record"
    if t["outcome"] != "BUILT":
        return f"{emitter}: its true twin does not build"
    axioms = set(t["axioms"].split(",")) if t["axioms"] not in ("none", "") else set()
    if t["axioms"] in ("-", "?") or not axioms <= set(CLEAN_AXIOMS_ORDERED):
        return f"{emitter}: axioms {t['axioms']} are not within the clean set"
    if t["refusals"] != "none":
        return f"{emitter}: refused token {t['refusals']}"
    if f["outcome"] == "BUILT":
        return f"{emitter}: " + SAMPLE_ONLY.format(why="its forged twin built")
    if not f["claim"].startswith("AT its claim"):
        return f"{emitter}: " + SAMPLE_ONLY.format(why="its forged twin fails off its claim")
    return None


def load_l2_record(tsv: Path | None = None, record: dict | None = None) -> dict:
    """The L2 record, checked: {run, commit, rows (dicts by L2_COLUMNS)}. Refuses (RecordError) a file whose md5 is
    not the record's, or whose header is not L2_COLUMNS."""
    record = record or L2_RECORD
    tsv = tsv or RECORDS / record["tsv"]
    data = tsv.read_bytes()
    if hashlib.md5(data).hexdigest() != record["tsv_md5"]:
        raise RecordError(f"{tsv.name}: md5 is not the recorded one")
    lines = data.decode("utf-8").splitlines()
    if tuple(lines[0].split("\t")) != L2_COLUMNS:
        raise RecordError(f"{tsv.name}: the columns are not the L2 readings'")
    rows = [dict(zip(L2_COLUMNS, ln.split("\t"))) for ln in lines[1:] if ln.strip()]
    return {"run": record["run"], "commit": record["commit"], "rows": rows}


def l2_reason(row: dict | None, l1_text_md5: str) -> str | None:
    """The L2 rule on one recorded reading (bb R-636 k-2, k-3; R-703): None when it
    passes, else the first reason, in the order (b), (b'), (c), (d), (e). Fields only, never the label's text."""
    if row is None:
        return "no vacuity reading recorded"
    if row["V3FULL"] == "-" or row["examined_full"] == "-":
        return "the vacuity reading was not read"
    if row["text_md5"] != l1_text_md5:
        return "the reading is not of the recorded text"
    if row["V3FULL"] in L2_REFUSING:
        return row["V3FULL"]
    for entry in (row["open_columns"].split(",") if row["open_columns"] else []):
        name = entry.split("=", 1)[0]
        if name not in L2_OPEN_ALLOWED:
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


def l2_step(l1: Rung, l1_reason: str | None, row: dict | None, l1_text_md5: str) -> tuple:
    """(Rung, reason or None) from a module's L1 result and its L2 reading: not at L1 keeps L1's result; a
    refused reading is L1 with its reason; a passing one is L2."""
    if l1 is not Rung.L1:
        return l1, l1_reason
    why = l2_reason(row, l1_text_md5)
    return (Rung.L2, None) if why is None else (Rung.L1, why)


def load_l3_record(tsv: Path | None = None, record: dict | None = None, records_dir: Path | None = None) -> dict:
    """The L3 record, checked: {run, commit, rows (dicts by L3_COLUMNS), verdicts ({row: the verdict file's JSON})}.
    Refuses (RecordError) a file whose md5 is not the record's, a TSV whose header is not L3_COLUMNS, or a verdict
    file whose row or status is not its TSV row's."""
    record = record or L3_RECORD
    base = records_dir or RECORDS
    tsv = tsv or base / record["tsv"]
    data = tsv.read_bytes()
    if hashlib.md5(data).hexdigest() != record["tsv_md5"]:
        raise RecordError(f"{tsv.name}: md5 is not the recorded one")
    lines = data.decode("utf-8").splitlines()
    if tuple(lines[0].split("\t")) != L3_COLUMNS:
        raise RecordError(f"{tsv.name}: the columns are not the L3 readings'")
    rows = [dict(zip(L3_COLUMNS, ln.split("\t"))) for ln in lines[1:] if ln.strip()]
    verdicts = {}
    for rid, (name, md5) in record["verdicts"].items():
        raw = (base / name).read_bytes()
        if hashlib.md5(raw).hexdigest() != md5:
            raise RecordError(f"{name}: md5 is not the recorded one")
        v = json.loads(raw.decode("utf-8"))
        row = next((r for r in rows if r.get("row") == rid), None)
        if row is None or (v.get("row"), v.get("status")) != (row.get("verdict_row"), row.get("status")):
            raise RecordError(f"{name}: its row or status is not its TSV row's")
        verdicts[rid] = v
    return {"run": record["run"], "commit": record["commit"], "rows": rows, "verdicts": verdicts}


def l3_vacuity_cell(verdict: dict) -> str:
    """The vacuity reading of the TIED statement, from a true row's verdict file: columns only, never the label's
    text (bb Q-2: shown, not blocking)."""
    v = verdict.get("vacuity") or {}
    return (f"V3 {v.get('V3FULL', '-')}, {v.get('examined', '-')}; V4 {v.get('V4', '-')}; "
            f"V6 {v.get('V6FULL', '-')}")


def _l3_one(rows: list, kind: str, emitter: str):
    return next((r for r in rows if r.get("kind") == kind and r.get("emitter") == emitter), None)


def _l3_same_text(row: dict, l1_md5: str) -> bool:
    return row.get("twin_md5") == l1_md5 and row.get("cert_body_md5") is not None \
        and row.get("cert_body_md5") == row.get("twin_body_md5")


def l3_reason(rows: list, emitter: str, l1_true_md5: str, l1_forged_md5: str) -> str | None:
    """The L3 rule on the recorded tie readings (L3S2 sheet v0.1 section 4; bb 6bca4511, s-3; v-1): None when it
    passes, else the first reason, in the order (b), (c), (d), (e). Fields only; a missing field refuses."""
    t = _l3_one(rows, "true", emitter)
    if t is None:
        return "no tie reading recorded"
    if not _l3_same_text(t, l1_true_md5):
        return "the tie is not of the recorded text"
    if t.get("status") != "KERNEL_CHECKED":
        return f"tie {t.get('status')} at row {t.get('verdict_row')}"
    if t.get("attributed") != "True":
        return "not attributed"
    if t.get("verdict_emitter") != emitter:
        return f"tied by {t.get('verdict_emitter')}"
    outside = sorted(set(filter(None, (t.get("axioms") or "").split(","))) - set(L3_CLEAN))
    if outside:
        return "axioms outside the clean set: " + ",".join(outside)
    f = _l3_one(rows, "forged", emitter)
    if f is None:
        return "no forged reading recorded"
    if not _l3_same_text(f, l1_forged_md5):
        return "the forged reading is not of the recorded text"
    if f.get("status") not in L3_REFUSALS:
        return "forged twin not refused by name"
    p, sos = _l3_one(rows, "plant", "SOSEmitter"), _l3_one(rows, "true", "SOSEmitter")
    if p is None or sos is None or (p.get("status"), p.get("verdict_row"), p.get("verdict_emitter")) != \
            ("NOT_TIED", "6", "SOSEmitter") or p.get("cert_body_md5") != sos.get("cert_body_md5"):
        return "the run's plant was not refused"
    for q in (r for r in rows if r.get("kind") == "plant" and r.get("emitter") != "SOSEmitter"):
        own = _l3_one(rows, "true", q.get("emitter"))
        if own is None or (q.get("status"), q.get("verdict_row"), q.get("verdict_emitter")) != \
                ("NOT_TIED", "6", q.get("emitter")) or q.get("cert_body_md5") != own.get("cert_body_md5"):
            return "the run's plant was not refused"
    return None


def l3_step(l2: Rung, l2_reason: str | None, rows: list, emitter: str, l1_true_md5: str,
            l1_forged_md5: str) -> tuple:
    """(Rung, reason or None) from a module's L2 result and the L3 readings: not at L2 keeps its result; a refused
    reading is L2 with its reason; a passing one is L3."""
    if l2 is not Rung.L2:
        return l2, l2_reason
    why = l3_reason(rows, emitter, l1_true_md5, l1_forged_md5)
    return (Rung.L3, None) if why is None else (Rung.L2, why)


def rungs(record: dict | None = None, md5_now: Callable[[str], str | None] = module_md5,
          l2_record: dict | None = None, l3_record: dict | None = None) -> dict:
    """{module: (Rung, reason or None)} for every module of the record's map: L1 by the L1 record, then L2 by
    the L2 record, then L3 by the L3 record (each module's highest rung)."""
    record = record or load_record()
    l3_rows = (l3_record or load_l3_record())["rows"]
    l2_rows = {r["emitter"]: r for r in (l2_record or load_l2_record())["rows"] if r["row"] != "L2.PLANT"}
    adapters, modules = record["map"]["adapters"], record["map"]["modules"]
    out = {}
    for mod in sorted(modules):
        ems = sorted(e for e, m in adapters.items() if m == mod)
        if md5_now(mod) != modules[mod]:
            out[mod] = (Rung.L0, f"changed since run {record['run']}")
        elif not ems:
            out[mod] = (Rung.L0, "no sample with a must-fail twin")
        else:
            why = next((w for w in (_adapter_reason(record["rows"], e) for e in ems) if w), None)
            out[mod] = (Rung.L1, None) if why is None else (Rung.L0, why)
            if why is None:                                        # L2 rests on L1 (bb R-703)
                for e in ems:
                    row = l2_rows.get(e)                          # the reading first: none, and no md5 is read
                    t = next(r for r in record["rows"] if r["kind"] == "true" and r["emitter_or_example"] == e)
                    step = l2_step(Rung.L1, None, row, t.get("text_md5") if row is not None else None)
                    if step[0] is not Rung.L2:
                        out[mod] = step
                        break
                else:
                    out[mod] = (Rung.L2, None)
                    for e in ems:                                  # L3 rests on L2 (L3S2, bb 6bca4511)
                        t, f = (next(r for r in record["rows"] if r["kind"] == k and r["emitter_or_example"] == e)
                                for k in ("true", "forged"))
                        step = l3_step(Rung.L2, None, l3_rows, e, t.get("text_md5"), f.get("text_md5"))
                        if step[0] is not Rung.L3:
                            out[mod] = step
                            break
                    else:
                        out[mod] = (Rung.L3, None)
    return out


def rung_of(module: str, record: dict | None = None, md5_now: Callable[[str], str | None] = module_md5):
    """(Rung, reason or None) of one module; a module the record does not hold is L0, not in the record."""
    return rungs(record, md5_now).get(module, (Rung.L0, "not in the record"))
