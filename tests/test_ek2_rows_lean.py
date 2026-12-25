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


# ---------------------------------------------------------------- C-14 S-1 (C14_S1_NOTE v0.3; RED v0.1 + u-1, u-2)
#: The C-14 rows' own session clock: their budget, H.C14_BUDGET_S, starts at their first call (bb c-2: not L2's).
_C14 = {"t0": None}


def _c14_check(build, row: str, module: str, theorem: str, text: str, workdir: Path, runner=None) -> dict:
    """check-built --json on `module` (its olean in `workdir/build`, its source `workdir/src`) for `theorem`, within
    the C-14 budget; raw outputs to build.out/raw/C14_<row>.*, one line to build.out/<H.C14_TSV>. F-6: C.l2_run reads
    with l2_reading's default theorem, so a called row is read again here for its own theorem."""
    import shutil
    import subprocess
    import tempfile
    import time
    runner = runner or subprocess.run
    tsv = build.out / H.C14_TSV
    if not tsv.exists():
        tsv.write_text(H.C14_TSV_HEAD + "\n", encoding="utf-8")
    if _C14["t0"] is None:
        _C14["t0"] = time.monotonic()
    proj = Path(tempfile.mkdtemp(prefix=f"c14_{row}_"))
    lib = proj / ".lake" / "build" / "lib" / "lean"
    lib.mkdir(parents=True)
    for f in (workdir / "build").glob(f"{module}.*"):
        shutil.copy2(f, lib / f.name)
    src = workdir / "src" / f"{module}.lean"
    argv = ["telperion", "check-built", "--project", str(proj), "--import", module, "--theorem", theorem,
            "--file", str(src), "--json"]
    seen = {}

    def call(_payload, timeout):
        t = time.time()
        try:
            r = runner(argv, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"timeout": True, "wall": round(time.time() - t, 1)}
        (build.out / "raw").mkdir(parents=True, exist_ok=True)
        (build.out / "raw" / f"C14_{row}.stdout.json").write_text(r.stdout, encoding="utf-8")
        (build.out / "raw" / f"C14_{row}.stderr.txt").write_text(r.stderr, encoding="utf-8")
        seen["stdout"] = r.stdout
        return {"exit": r.returncode, "stdout": r.stdout, "wall": round(time.time() - t, 1)}

    left = H.C14_BUDGET_S - (time.monotonic() - _C14["t0"])
    out = C.l2_run([(row, None)], call, budget_s=left, per_call_s=C.L2_PER_CALL_S)[0]
    if "stdout" in seen:                                    # F-6: the row's own theorem, not negctrl_true_twin
        out.update(C.l2_reading(seen["stdout"], theorem=theorem))
    with open(tsv, "a", encoding="utf-8") as fh:
        fh.write("\t".join(str(x) for x in (row, module, _md5(text), out["exit"], out["wall_s"], out["V3FULL"],
                                              out["open_columns"], out["examined_full"], out["note"])) + "\n")
    return out


def test_N12_the_c14_fixture_texts():
    assert set(H.C14_TEXTS) == set(H.C14_THEOREMS) == {"TWIN", "INST", "DEF", "SRCH"}
    for row, text in H.C14_TEXTS.items():
        theorem = H.C14_THEOREMS[row]
        assert text.isascii(), row
        assert C.head_import(text), row
        assert C.qualified_name(text, theorem) == theorem, row
        assert "(1 : Nat) = 2" in text, row
    assert f"theorem {H.C14_THEOREMS['TWIN']} : (5 : Nat) < 3 -> (1 : Nat) = 2" in H.C14_TEXTS["TWIN"]


def test_N13_the_c14_table_budget_and_theorem(tmp_path, monkeypatch):
    import types
    assert H.C14_TSV == "s1_readings.tsv"
    assert H.C14_TSV_HEAD.split("\t") == ["row", "module", "text_md5", "exit", "wall_s", "V3FULL", "open_columns",
                                         "examined_full", "note"]
    assert H.C14_BUDGET_S >= 4 * C.L2_PER_CALL_S                                         # u-1
    wd = tmp_path / "wd"
    (wd / "build").mkdir(parents=True)
    (wd / "src").mkdir()
    (wd / "build" / "C14_TWIN.olean").write_bytes(b"o")
    (wd / "src" / "C14_TWIN.lean").write_text(H.C14_TEXTS["TWIN"], encoding="utf-8")
    out = tmp_path / "out"
    out.mkdir()
    build = types.SimpleNamespace(out=out, wds={"C14_TWIN": wd})
    stdout = H.c14_obj(H.C14_THEOREMS["TWIN"], V3FULL="VACUOUS", examined_full="1/1", open_columns=None)

    def runner(argv, **kw):
        assert argv[argv.index("--theorem") + 1] == H.C14_THEOREMS["TWIN"], argv
        return types.SimpleNamespace(returncode=13, stdout=stdout, stderr="")
    monkeypatch.setitem(_C14, "t0", None)
    got = _c14_check(build, "TWIN", "C14_TWIN", H.C14_THEOREMS["TWIN"], H.C14_TEXTS["TWIN"], wd, runner=runner)
    assert (got["V3FULL"], got["examined_full"], got["note"]) == ("VACUOUS", "1/1", "-"), got      # F-6
    assert sorted(p.name for p in out.iterdir()) == ["raw", "s1_readings.tsv"]
    assert sorted(p.name for p in (out / "raw").iterdir()) == ["C14_TWIN.stderr.txt", "C14_TWIN.stdout.json"]
    lines = (out / "s1_readings.tsv").read_text(encoding="utf-8").splitlines()
    assert lines[0] == H.C14_TSV_HEAD and lines[1].split("\t")[0:2] == ["TWIN", "C14_TWIN"], lines
    seen = []

    def l2_run(items, call, *, budget_s, per_call_s, clock=None):
        seen.append((budget_s, per_call_s))
        return [{"row": "TWIN", "exit": "-", "wall_s": "-", "V3FULL": "-", "open_columns": "-",
                 "examined_full": "-", "note": "TIMEOUT (budget)"}]
    monkeypatch.setattr(C, "l2_run", l2_run)
    monkeypatch.setitem(_C14, "t0", None)
    _c14_check(build, "TWIN", "C14_TWIN", H.C14_THEOREMS["TWIN"], H.C14_TEXTS["TWIN"], wd, runner=runner)
    (budget, per_call), = seen
    assert H.C14_BUDGET_S - 5 <= budget <= H.C14_BUDGET_S and per_call == C.L2_PER_CALL_S, seen     # c-2


def test_N14_the_c14_verdict_rule():
    def judge(row, **entry):
        return H.c14_judge(row, C.l2_reading(H.c14_obj(H.C14_THEOREMS[row], **entry), theorem=H.C14_THEOREMS[row]))
    assert judge("TWIN", V3FULL="VACUOUS", examined_full="1/1") == "PASS"
    assert judge("TWIN", V3FULL="PROBE_ONLY") == "VOID"
    assert judge("TWIN", V3FULL="VACUOUS", examined_full="0/1") == "VOID"
    assert judge("TWIN", V3FULL=None) == "VOID"                                    # not read: fails closed
    assert judge("INST", V3FULL="PROBE_ONLY") == "PASS"
    assert judge("INST", V3FULL="VACUOUS") == "STOP"
    assert judge("INST", V3FULL=None) == "STOP"
    for row in ("DEF", "SRCH"):
        for v in ("VACUOUS", "PROBE_ONLY", None):
            assert judge(row, V3FULL=v) == "RECORDED", (row, v)
        r = C.l2_reading("not json at all", theorem=H.C14_THEOREMS[row])
        assert r["note"] == "not read" and H.c14_judge(row, r) == "RECORDED", (row, r)


@pytest.fixture(scope="module")
def c14_build():
    from lean_env import session_trusted_manifest
    session_trusted_manifest(LEAN_ENV)
    return H.pinned_builder(LEAN_ENV, H.ek2_out())


def _c14_row(build, row: str) -> dict:
    theorem, text, module = H.C14_THEOREMS[row], H.C14_TEXTS[row], f"C14_{row}"
    outcome, fe, _raw, wall = build(text, module)
    print(f"C-14 BUILD {_md5(text)} | {row} {outcome} {wall}s", flush=True)
    assert outcome == "BUILT", f"{row} did not build (first error {fe}): fix the proof, never the statement"
    out = _c14_check(build, row, module, theorem, text, build.wds[module])
    print(f"C-14 TEXT {_md5(text)} | {row} {out['exit']} {out['V3FULL']} {out['examined_full']} {out['note']}",
          flush=True)
    assert out["exit"] in (0, 13), out
    return out


@pytest.mark.lean
@needs_env
def test_C14_twin_the_control_reads_vacuous(c14_build):
    out = _c14_row(c14_build, "TWIN")
    assert H.c14_judge("TWIN", out) == "PASS", f"VOID: the control did not read VACUOUS 1/1: {out}"


@pytest.mark.lean
@needs_env
def test_C14_inst_a_module_instance_is_not_read_through(c14_build):
    out = _c14_row(c14_build, "INST")
    assert H.c14_judge("INST", out) == "PASS", \
        f"STOP: the S-1 sentence is false as stated; reword it, do not edit this test: {out}"


@pytest.mark.lean
@needs_env
def test_C14_def_recorded(c14_build):
    assert H.c14_judge("DEF", _c14_row(c14_build, "DEF")) == "RECORDED"


@pytest.mark.lean
@needs_env
def test_C14_srch_recorded(c14_build):
    assert H.c14_judge("SRCH", _c14_row(c14_build, "SRCH")) == "RECORDED"
