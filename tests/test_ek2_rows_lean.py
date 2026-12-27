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


# ---------------------------------------------------------------- L3 staging 1 (L3_INC1_SHEET v0.2;
# L3S1_RED_EXPECTED v0.1 + addendum 1): the first L3 rows, SOS and RationalSOS through the tie path on R2's orthant
# statement. No Lean: the NL3 rows.
L3_PARAMS = ("SOSEmitter", "RationalSOSEmitter", "ConeFarkasEmitter", "ConstrainedSOSEmitter")   # + L3 batch 2
L3_NAMES = {"SOSEmitter": ("x",), "RationalSOSEmitter": ("x", "y"), "ConeFarkasEmitter": ("x",),
            "ConstrainedSOSEmitter": ("x", "y")}
L3_ROWS = {"SOSEmitter": "43", "RationalSOSEmitter": "40", "ConeFarkasEmitter": "09", "ConstrainedSOSEmitter": "11"}
L3_KINDS = [(c, k) for c in L3_PARAMS for k in ("true", "forged")]
L3_IDS = [f"{c}-{k}" for c, k in L3_KINDS]


def _record_text_md5(row: str) -> str:
    assert hashlib.md5(RECORD.read_bytes()).hexdigest() == RECORD_MD5
    for ln in RECORD.read_text(encoding="utf-8").splitlines()[2:]:
        f = ln.split("\t")
        if f and f[0] == row:
            return f[3]
    raise AssertionError(f"no record row {row}")


def _adapter_poly(cls: str):
    if cls == "SOSEmitter":
        from telperion.negctrl_adapters import adapter_s_o_s as A
        return A._TARGET(None)
    if cls == "ConeFarkasEmitter":
        from telperion.negctrl_adapters import adapter_cone_farkas as A
        return A.make_true_cert().as_expr()
    if cls == "ConstrainedSOSEmitter":
        from telperion.negctrl_adapters import adapter_constrained_s_o_s as A
        return A._P
    from telperion.negctrl_adapters import adapter_rational_s_o_s as A
    return A.make_true_cert()[0]


@pytest.mark.parametrize("cls", L3_PARAMS)
def test_NL3_F2_the_unit_is_the_adapters_polynomial_on_the_orthant(cls):
    import sympy as sp
    from telperion.kernel.render_ref import RenderRefused, render_stmt
    unit = H.l3_unit(cls, "true")
    r = render_stmt(unit.expr, unit.symbols)
    assert r.symbols == L3_NAMES[cls], r.symbols
    target = H.L3_TARGET[cls]()
    nonneg = {s: sp.Symbol(s.name, nonnegative=True) for s in target.free_symbols}
    assert sp.expand(unit.expr - target.xreplace(nonneg)) == 0
    assert sp.expand(target - _adapter_poly(cls)) == 0                       # z-2: the adapter's own, at test time
    if cls == "SOSEmitter":
        from telperion.negctrl_adapters import adapter_s_o_s as A
        assert sp.expand(target - A.make_true_cert().as_expr()) == 0
    plain = tuple(sp.Symbol(n) for n in L3_NAMES[cls])
    with pytest.raises(RenderRefused):
        render_stmt(target, plain)


@pytest.mark.parametrize("cls,kind", L3_KINDS, ids=L3_IDS)
def test_NL3_F4a_the_cert_body_is_the_census_twins_body(cls, kind):
    twin = H.l3_twin_text(cls, kind)
    assert H.cert_body_md5(H.l3_cert(cls, kind)) == H.twin_body_md5(twin)
    row = ("S1." if kind == "true" else "S1T.") + L3_ROWS[cls]
    assert hashlib.md5(twin.encode("utf-8")).hexdigest() == _record_text_md5(row), row   # z-3: by record


@pytest.mark.parametrize("cls,kind", L3_KINDS, ids=L3_IDS)
def test_NL3_F4b_the_cert_passes_the_fence(cls, kind):
    from telperion.kernel.validate import require_cert_theorem, validate_module
    ns = f"TelperionK.{H.l3_name(cls, kind)}"
    cert = H.l3_cert(cls, kind)
    full = f"{ns}.{C.NAMES[kind]}"
    assert full in validate_module(cert, "cert", rand="0" * 16, namespace=ns)
    require_cert_theorem(cert, full, namespace=ns)


def test_NL3_d2_the_plant_differs_from_the_true_row_in_one_term_only():
    from telperion.kernel.render_ref import render_stmt
    plant, true = H.l3_plant_unit(), H.l3_unit("SOSEmitter", "true")
    pe = next(iter(plant.rungs((f"TelperionK.{plant.name}",))))
    te = next(iter(true.rungs((f"TelperionK.{true.name}",))))
    assert H.cert_body_md5(pe.lean) == H.cert_body_md5(te.lean) and pe.emitter == te.emitter == "SOSEmitter"
    assert pe.lean.replace(plant.name, true.name) == te.lean                 # the true Cert, byte for byte
    a, b = render_stmt(true.expr, true.symbols).prop.split(), render_stmt(plant.expr, plant.symbols).prop.split()
    assert len(a) == len(b) and sum(x != y for x, y in zip(a, b)) == 1, (a, b)


def test_NL3_d2b_the_second_plant_differs_from_its_true_row_in_one_term_only():
    """L3 batch 2 (bb f-4): the second plant is L3.11's Cert byte for byte (up to its namespace name), against a
    statement whose expression differs from the true row's by the one monomial y (R2's token counts differ there, so
    the sympy difference is the test)."""
    import sympy as sp
    plant, true = H.l3_plant2_unit(), H.l3_unit("ConstrainedSOSEmitter", "true")
    pe = next(iter(plant.rungs((f"TelperionK.{plant.name}",))))
    te = next(iter(true.rungs((f"TelperionK.{true.name}",))))
    assert H.cert_body_md5(pe.lean) == H.cert_body_md5(te.lean)
    assert pe.emitter == te.emitter == "ConstrainedSOSEmitter"
    assert pe.lean.replace(plant.name, true.name) == te.lean                 # the true Cert, byte for byte
    y = sp.Symbol("y", nonnegative=True)
    assert sp.expand(plant.expr - true.expr) == y, (plant.expr, true.expr)


def test_NL3_a_forged_row_passes_only_by_a_named_refusal():
    assert H.l3_forged_refused({"status": "KERNEL_REJECTED"}) is True
    assert H.l3_forged_refused({"status": "NOT_TIED"}) is True
    for s in ("KERNEL_CHECKED", "NO_VERDICT", "INFRA"):
        assert H.l3_forged_refused({"status": s}) is False, s


def test_NL3_the_run_order_on_a_fake_prove(tmp_path):
    from types import SimpleNamespace
    seen = []

    def fake(unit):
        seen.append(unit.name)
        return SimpleNamespace(final=None)
    rows = H.l3_run(fake, tmp_path)
    assert seen == ["L3SosPlant", "L3ConstrainedSosPlant", "L3Sos", "L3RationalSos", "L3Cone", "L3ConstrainedSos",
                    "L3SosForged", "L3RationalSosForged", "L3ConeForged", "L3ConstrainedSosForged"], seen
    assert [r["row"] for r in rows] == ["L3.PLANT", "L3.PLANT2", "L3.43", "L3.40", "L3.09", "L3.11",
                                        "L3T.43", "L3T.40", "L3T.09", "L3T.11"]
    assert all(r["status"] == "NO_VERDICT" for r in rows)


def test_NL3_the_table_writer_and_its_columns(tmp_path):
    assert H.L3_HEAD.split("\t") == ["row", "emitter", "module", "kind", "twin_md5", "cert_md5", "stmt_md5",
                                     "cert_body_md5", "twin_body_md5", "status", "verdict_row", "verdict_emitter",
                                     "attributed", "axioms", "wall_s", "note"]
    row = {c: f"v{i}" for i, c in enumerate(H.L3_HEAD.split("\t"))}
    p = H.write_l3(tmp_path, [row])
    assert p == tmp_path / "l3_readings.tsv"
    want = [H.L3_HEAD, "\t".join(row[c] for c in H.L3_HEAD.split("\t"))]
    assert p.read_text(encoding="utf-8").splitlines() == want


def test_NL3_a_verdict_is_read_into_its_row_on_fakes():
    from types import SimpleNamespace
    from telperion.trust.claims import Status
    meta = {"row": "L3.43", "emitter": "SOSEmitter", "module": "telperion.emit_sos", "kind": "true"}
    ok = H.l3_row(meta, SimpleNamespace(status=Status.KERNEL_CHECKED, row="0", emitter="SOSEmitter", attributed=True,
                                        axioms=("propext", "Classical.choice")), 1.5)
    assert (ok["status"], ok["verdict_row"], ok["verdict_emitter"], ok["attributed"], ok["axioms"], ok["wall_s"]) == \
        ("KERNEL_CHECKED", "0", "SOSEmitter", "True", "Classical.choice,propext", "1.5")
    nt = H.l3_row(meta, SimpleNamespace(status=Status.NOT_TIED, row="6", emitter="SOSEmitter", attributed=None,
                                        axioms=None), 2.0)
    assert (nt["status"], nt["verdict_row"]) == ("NOT_TIED", "6")
    assert H.l3_row(meta, None, 0.0)["status"] == "NO_VERDICT"



def test_NL3_a_gate_error_verdict_is_written_with_its_detail(tmp_path):
    """D-1 (bb 0baefcc2): each row keeps its whole verdict in raw/L3_<row>.verdict.json, and the note holds the stage
    and the detail's first 200 characters."""
    import json
    from types import SimpleNamespace
    from telperion.trust.claims import Status
    detail = "checked, but the re-assembly cannot be shown: ValueError: " + "d" * 300
    fake = SimpleNamespace(status=Status.GATE_ERROR, row="14r", stage="reassemble", detail=detail,
                           emitter="SOSEmitter", attributed=None, axioms=None, vacuity_label=None)
    rows = H.l3_run(lambda unit: SimpleNamespace(final=fake), tmp_path)
    assert len(rows) == 10
    for r in rows:
        v = json.loads((tmp_path / "raw" / f"L3_{r['row']}.verdict.json").read_text(encoding="utf-8"))
        assert (v["status"], v["row"], v["stage"], v["detail"]) == ("GATE_ERROR", "14r", "reassemble", detail), v
        assert r["note"] == "reassemble: " + detail[:200], r["note"]


def test_NL3_the_cert_passes_the_reassemblys_reader():
    """The re-assembly reads the Cert after validate's import header (kernel/validate.cert_import_end, B-1); the L3
    Certs carry a /- header in the form of Door A's (bb 32c3c3d7)."""
    from telperion.kernel.assemble import _cert_body
    for cls, kind in L3_KINDS:
        name = H.l3_name(cls, kind)
        body = _cert_body(H.l3_cert(cls, kind))
        lines = [ln for ln in body.splitlines() if ln.strip()]
        assert lines[0] == f"namespace TelperionK.{name}" and lines[-1] == f"end TelperionK.{name}", (cls, kind)


# ---------------------------------------------------------------- L3: the Lean rows (one session, the plant first)
@pytest.fixture(scope="module")
def l3():
    """H.l3_run once, through the E-1 harness (vacuity ON, bb Q-1): the ledger in a temp folder, the build cache off,
    the table and raw outputs under ek2_out() (v-2: nothing under the checkout)."""
    import tempfile
    from lean_env import session_trusted_manifest
    from telperion.kernel.pipeline import KernelPipeline
    from telperion.kernel_vacuity import vacuity_outcome
    session_trusted_manifest(LEAN_ENV)
    with pytest.MonkeyPatch.context() as mp:
        mp.setenv("TELPERION_HOME", tempfile.mkdtemp(prefix="l3-home-"))
        mp.delenv("TELPERION_KERNEL_CACHE", raising=False)
        rows = H.l3_run(lambda u: KernelPipeline.prove(u, vacuity=vacuity_outcome, strict_vacuity=False), H.ek2_out())
    for r in rows:
        print(f"L3 ROW {r['row']} {r['kind']} {r['emitter']} | {r['status']} {r['verdict_row']} | "
              f"cert {r['cert_md5']}", flush=True)
    return {r["row"]: r for r in rows}


@pytest.mark.lean
@needs_env
def test_L3_plant_is_not_tied(l3):
    r = l3["L3.PLANT"]
    assert (r["status"], r["verdict_row"], r["verdict_emitter"]) == ("NOT_TIED", "6", "SOSEmitter"), r
    assert r["cert_body_md5"] == l3["L3.43"]["cert_body_md5"], r


@pytest.mark.lean
@needs_env
def test_L3_plant2_is_not_tied(l3):
    """L3 batch 2 (bb f-4): the tie build's row 6 (verdict.py _BUILD_FAIL["tie"]), never 3t: the class has a key."""
    r = l3["L3.PLANT2"]
    assert (r["status"], r["verdict_row"], r["verdict_emitter"]) == ("NOT_TIED", "6", "ConstrainedSOSEmitter"), \
        f"STOP and read, not a retry: {r}"
    assert r["cert_body_md5"] == l3["L3.11"]["cert_body_md5"], r


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("cls", L3_PARAMS)
def test_L3_true_row(l3, cls):
    r = l3["L3." + L3_ROWS[cls]]
    assert (r["status"], r["attributed"], r["verdict_emitter"]) == ("KERNEL_CHECKED", "True", cls), \
        f"STOP and read, not a retry: {r}"
    assert set(filter(None, r["axioms"].split(","))) <= {"propext", "Classical.choice", "Quot.sound"}, r
    assert r["cert_body_md5"] == r["twin_body_md5"], r


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("cls", L3_PARAMS)
def test_L3_forged_row(l3, cls):
    r = l3["L3T." + L3_ROWS[cls]]
    assert H.l3_forged_refused(r), f"STOP and read: not a named refusal: {r}"
    assert r["cert_body_md5"] == r["twin_body_md5"], r
