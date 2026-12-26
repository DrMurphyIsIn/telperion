"""Round One C-7, amendment A-2.1 item 2 (bb R-301 c-2, R-307 k-2 and k-3): CI builds the census's TRUE and FORGED twins
and the committed frozen example files in the pinned env, and records every built text's md5 beside its outcome.

The workflow .github/workflows/emitter-kernel.yml runs this file with --lean-block in the env it builds; the run's
TSV and every raw Lean output go to $C7_OUT (an artifact bb reads, R-301 c-3). Rules (tests/c7_census.py):
- every text holds an `import` before its first declaration (Block 2b's head check), or the test STOPS;
- per adapter, the PAIR rule:
  - the true twin BUILT, unless registered TRUE_NOT_BUILT (as measured in Blocks 1 and 2);
  - the forged twin NOT BUILT, AT its claim (bb R-309, rule C: c-a where, c-b what).
  A forged twin that builds is VOID. A forged twin failing elsewhere is VOID too, as a FRAME fault of the control
  (R-285 (3)), unless it is registered NOT_A_CONTROL (k-3 option (i), "sample only"). A registered one that now
  fails AT its claim fails the row too: the register is stale.
- the frozen files: bernoulli and padic_valuation BUILT (Block 2's S-E); the other nine recorded, not asserted.
L1 (A-2.1 item 3) reads a module as "built by the judge, not tied" only from this TSV: its true twin BUILT and its
forged twin NOT BUILT AT its claim, in the same run. The class column is a label; no row compares class words.

Without TELPERION_LEAN_ENV the lean rows skip (and tests/conftest.py's no-lake guard holds); the N rows run anywhere.
"""
from __future__ import annotations

import hashlib
import os
import re
import time
from pathlib import Path

import pytest

import c7_census as C

ROOT = Path(__file__).resolve().parents[1]
LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
needs_env = pytest.mark.skipif(not LEAN_ENV, reason="TELPERION_LEAN_ENV not set (built Mathlib project)")
PER_CAP_S = 900
FROZEN_NAMES = ("bernoulli", "handelman", "padic_valuation", "polya_zeros", "putinar", "rational_identity",
                "rational_sos", "real_nullstellensatz", "sos_refutation", "sturm_positive", "wz")
TSV_HEAD = ("row\temitter_or_example\tkind\ttext_md5\tbytes\toutcome\tclass\tfirst_error\tclaim\t"
            "masked_output_md5\twall_s\tnote\taxioms\taxioms_query_md5\trefusals")   # L1 (f-2): three at the end
_CENSUS: list = []


def census() -> list[dict]:
    if not _CENSUS:
        _CENSUS.extend(C.census_texts())
    return _CENSUS


# ---------------------------------------------------------------- N: no Lean
def test_N1_the_census_has_58_pairs_each_text_with_its_import():
    rows = census()
    assert len(rows) == C.ADAPTERS, len(rows)
    missing = [f"{r['nn']}.{k}" for r in rows for k in ("true", "forged") if r[k] is None]
    nohead = [f"{r['nn']}.{k}" for r in rows for k in ("true", "forged")
              if r[k] is not None and not C.head_import(r[k])]
    assert missing == [] and nohead == [], (missing, nohead)


def test_N2_the_frozen_files_are_the_eleven_each_with_its_import():
    files = C.frozen_examples()
    assert tuple(p.parent.parent.name for p in files) == FROZEN_NAMES
    assert [p for p in files if not C.head_import(p.read_text(encoding="utf-8"))] == []
    assert C.FROZEN_MEASURED_BUILT <= set(FROZEN_NAMES)


def test_N3_the_registers_name_registered_adapters():
    names = {r["emitter"] for r in census()}
    assert len(C.NOT_A_CONTROL) == 2 and C.NOT_A_CONTROL <= names, sorted(C.NOT_A_CONTROL - names)
    assert C.TRUE_NOT_BUILT <= names


_HEAD = "import Mathlib\n\ndef c : Nat := {c}\n\ntheorem pre : True := trivial\n\n"
_T = _HEAD.format(c=3) + "theorem negctrl_true_twin : c = 3 := by decide\n"
_F_CLAIM = _HEAD.format(c=3) + "theorem negctrl_forged_false : c = 4 := by decide\n"
_F_DEF = _HEAD.format(c=4) + "theorem negctrl_forged_false : c = 3 := by decide\n"
_DECIDED_FALSE = "error: Tactic `decide` proved that the proposition\n  c = 4\nis false"
_F_LONG = _HEAD.format(c=3) + "theorem negctrl_forged_false : c = 4 := by\n  decide\n  decide\n"   # lines 7-9


def test_N4_the_claim_rule_on_fixed_texts():
    """bb R-309, rule C: AT iff (c-a) the first error's line is inside a declaration that differs between the twins, or
    one that names such a declaration, AND (c-b) it is a proof failure, not an elaboration failure. bb's three plants:
    an unrelated declaration -> NOT; an elaboration error in the changed theorem -> NOT; a proof failure in an
    unchanged theorem that names a changed def -> AT."""
    assert C.claim_rule(_T, _F_CLAIM, f"/x/F.lean:7:56: {_DECIDED_FALSE}")[1] is True             # in the changed one
    assert C.claim_rule(_T, _F_CLAIM, "/x/F.lean:5:22: error: linarith failed")[1] is False          # unrelated decl
    assert C.claim_rule(_T, _F_CLAIM, "/x/F.lean:7:40: error: unknown identifier 'foo'")[1] is False  # elaboration
    assert C.claim_rule(_T, _F_CLAIM, "/x/F.lean:7:40: error: type mismatch\n  h\nhas type")[1] is False
    assert C.claim_rule(_T, _F_DEF, f"/x/F.lean:7:56: {_DECIDED_FALSE}")[1] is True   # names the changed def
    assert C.claim_rule(_T, _F_CLAIM, "no positioned error") == (None, None, "-")
    # row 80 (bb R-396): "no goals to be solved" is a script-shape error, not a proof failure; the NEXT error in the
    # same declaration is read under c-b; with none after it, the twin is not a control
    shape = "/x/F.lean:8:2: error: No goals to be solved"
    assert C.claim_rule(_T, _F_LONG, shape + "\n/x/F.lean:9:2: error: linarith failed")[1] is True
    assert C.claim_rule(_T, _F_LONG, shape)[1] is False
    assert C.claim_rule(_T, _F_LONG, "/x/F.lean:8:2: error: simp made no progress")[1] is False
    assert not C.proof_failure("No goals to be solved")        # the row holds _PROOF's word list itself (plant PA)
    assert not C.proof_failure("simp made no progress")


def test_N5_the_head_rule_and_the_mask():
    assert C.head_import("/- header -/\n-- a line\nimport Mathlib\n")
    assert not C.head_import("/-- a docstring first -/\ntheorem t : True := trivial\n")
    assert not C.head_import("/-! module doc -/\nimport Mathlib\n")
    assert C.mask("/tmp/a/b/X.lean:3:4: error: e\n/other/X.lean:9:1: warning: w") == \
        "<f>:3:4: error: e\n<f>:9:1: warning: w"


def test_N7_the_axioms_query_refusals_and_head_line_helpers():
    """L1 staging 1 (bb R-423 f-2, R-385): AXQ, one rule. The true twin's recorded text is built as it is; a second
    file imports its module and asks `#print axioms` of its fully qualified negctrl_true_twin; the answer is parsed
    across Lean's line wraps; the refused-token scan reads the same recorded text; the TSV's head line carries the
    ENV digest and the Lean commit."""
    ns = "import Mathlib\n\nnamespace Foo\n\ntheorem negctrl_true_twin : True := trivial\n\nend Foo\n"
    flat = "import Mathlib\n\ntheorem negctrl_true_twin : True := trivial\n"
    assert C.qualified_name(ns, "negctrl_true_twin") == "Foo.negctrl_true_twin"
    assert C.qualified_name(flat, "negctrl_true_twin") == "negctrl_true_twin"
    q = C.axioms_query(ns, "Census_T07")
    assert q == "import Census_T07\n\n#print axioms Foo.negctrl_true_twin\n"
    assert C.query_binds(ns, "Census_T07", q)
    assert not C.query_binds(flat, "Census_T07", q)               # f-2's guard: a query of another text
    assert not C.query_binds(ns, "Census_T08", q)
    wrapped = "'Foo.negctrl_true_twin' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
    assert C.parse_axioms(wrapped) == ["Classical.choice", "Quot.sound", "propext"]
    assert C.parse_axioms("'Foo.x' does not depend on any axioms\n") == []
    assert C.parse_axioms("no answer here") is None
    assert C.refusal_list(flat) == "none"
    assert C.refusal_list("import Mathlib\n\ntheorem t : True := by\n  sorry\n").startswith("sorry@")
    assert C.head_line("abc", "123", "leanprover/lean4:v4.35.0", "d" * 32, "e" * 40) == (
        "# C-7 census twins: commit abc run 123; leanprover/lean4:v4.35.0 | content digest " + "d" * 32
        + " | lean commit " + "e" * 40)


def test_N6_the_env_digest_rule_and_the_version_check_on_fakes(tmp_path):
    """R-301 c-1, R-307 k-1, R-312 (2), on a synthetic env and a FAKE lean (a shell script that prints one line; no
    Lean): the digest is path-free (the same env at another absolute path gives the same digest; one recorded hash
    changed gives another), and the version check accepts the pinned commit and refuses another."""
    import json
    import subprocess
    import sys
    pin = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"

    def env(name, h, commit):
        e, t = tmp_path / name / "env", tmp_path / name / "tc"
        (e / ".lake" / "packages" / "mathlib").mkdir(parents=True)
        (t / "bin").mkdir(parents=True)
        (e / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib", "rev": "abc"}]}\n')
        (e / ".lake" / "packages" / "mathlib" / "M.olean").write_text("x")
        lean = t / "bin" / "lean"
        lean.write_text(f"#!/bin/sh\necho 'Lean (version 4.35.0, fake-platform, commit {commit}, Release)'\n")
        lean.chmod(0o755)
        m = tmp_path / name / "manifest.json"
        m.write_text(json.dumps({"version": 1, "toolchain": "leanprover/lean4:v4.35.0", "lean": str(lean),
                                 "prefixes": [str(e / ".lake/packages/mathlib")],
                                 "files": {str(e / ".lake/packages/mathlib/M.olean"): h, str(lean): "tc"}}))
        return e, m

    def run(e, m, *extra):
        p = subprocess.run([sys.executable, str(ROOT / "tests" / "c7_env_digest.py"), str(e), str(m), *extra],
                           capture_output=True, text=True, timeout=60)
        return p.returncode, p.stdout

    a, b, c = env("a", "h1", pin), env("b", "h1", pin), env("c", "h2", pin)
    da, db, dc = (re.search(r"content digest ([0-9a-f]{32})", run(*x)[1]).group(1) for x in (a, b, c))
    assert da == db != dc
    assert run(*a, da, pin)[0] == 0
    assert run(*a, da, "0" * 40)[0] == 1
    other = env("d", "h1", "1" * 40)
    rc, out = run(*other, da, pin)
    assert rc == 1 and "C-7 LEAN Lean (version 4.35.0, fake-platform, commit " + "1" * 40 in out, out


# ---------------------------------------------------------------- N: L2 staging 1 (no Lean)
#: The probe v2's two raw check-built stdouts (run 51645070306, bb R-632), kept as fixtures.
L2_FIXTURES = ROOT / "tests" / "fixtures"


def test_N8_the_l2_wave1_register():
    """L2 staging 1 (bb R-638 s-3): exactly 11 classes, each a registered adapter, each at L1 in the record."""
    import telperion.negctrl_adapters  # noqa: F401
    from telperion.negative_control_harness import registered_adapters
    from telperion.trust import coverage
    assert len(C.L2_WAVE1) == 11
    by_class = {a.emitter_name: a for a in registered_adapters().values()}
    assert sorted(C.L2_WAVE1 - set(by_class)) == [], "not a registered adapter"
    rec = coverage.load_record()
    rungs = coverage.rungs(rec)
    adapters = rec["map"]["adapters"]
    not_l1 = sorted(c for c in C.L2_WAVE1                     # L1 or above (L2 staging 2, bb R-703 r-5)
                    if rungs[adapters[c]][0] not in (coverage.Rung.L1, coverage.Rung.L2, coverage.Rung.L3))
    assert not_l1 == [], "not at L1 in the record"


@pytest.mark.parametrize("name,want", [
    ("sos", {"V3FULL": "PROBE_ONLY", "open_columns": "V4=PROBE_ONLY,V9=UNDECLARED",
             "examined_full": "N/A(no hypotheses)", "note": "-"}),
    ("plant", {"V3FULL": "VACUOUS", "open_columns": "", "examined_full": "2/2", "note": "-"}),
], ids=["sos", "plant"])
def test_N9_l2_reading_on_the_probe_objects(name, want):
    text = (L2_FIXTURES / f"l2_probe_{name}.stdout.json").read_text(encoding="utf-8")
    assert C.l2_reading(text) == want


def _obj(**entry) -> str:
    import json
    base = {"V3FULL": "PROBE_ONLY", "open_columns": ["V4=PROBE_ONLY"], "examined_full": "1/1"}
    base.update(entry)
    return json.dumps({"schema": "telperion.check/2", "theorems": {"negctrl_true_twin": base}})


@pytest.mark.parametrize("text,field,want,note", [
    (_obj(V3FULL=None), "V3FULL", "-", "not read"),
    (_obj(open_columns=["V4"]), "open_columns", "-", "not read"),
    (_obj(open_columns=[]), "open_columns", "", "-"),
    ("not json at all", "V3FULL", "-", "not read"),
], ids=["missing_v3full", "entry_without_eq", "empty_list", "not_json"])
def test_N10_l2_reading_refuses(text, field, want, note):
    got = C.l2_reading(text)
    assert got[field] == want and got["note"] == note, got


def test_N11_a_failed_plant_does_not_stop_the_readings():
    """bb R-642: the plant runs first; its failure fails its own row, and the 11 readings are still taken."""
    sos = (L2_FIXTURES / "l2_probe_sos.stdout.json").read_text(encoding="utf-8")
    calls = []

    def fake(payload, timeout):
        calls.append(payload)
        if payload == "PLANT":
            return {"exit": 11, "stdout": "", "wall": 1.0}
        return {"exit": 13, "stdout": sos, "wall": 1.0}

    items = [("L2.PLANT", "PLANT")] + [(f"S1.{i:02d}", f"T{i}") for i in range(1, 12)]
    rows = C.l2_run(items, fake, budget_s=1500, per_call_s=180, clock=lambda: 0.0)
    assert calls[0] == "PLANT" and len(calls) == 12
    assert [r["row"] for r in rows] == [r for r, _p in items]
    assert rows[0]["exit"] == 11 and all(r["exit"] == 13 and r["V3FULL"] == "PROBE_ONLY" for r in rows[1:])


# ---------------------------------------------------------------- the Lean rows
@pytest.fixture(scope="module")
def built():
    """build(text, module) -> (outcome, class, first error, raw output), in the pinned env, one Lean process each."""
    from lean_env import session_trusted_manifest
    man = Path(session_trusted_manifest(LEAN_ENV))
    from telperion.checks import lean_replay
    from telperion.checks.build import build_module
    pinned = lean_replay.pinned_env(LEAN_ENV)
    import tempfile
    out = Path(os.environ.get("C7_OUT") or tempfile.mkdtemp(prefix="c7-out-"))   # never inside the checkout
    (out / "raw").mkdir(parents=True, exist_ok=True)
    tsv = out / "census_twins.tsv"
    if not tsv.exists():                       # R-385: the ENV digest and the Lean commit in the table's first line
        import c7_env_digest as D
        m = re.search(r"commit ([0-9a-f]{40})", D.lean_version(man))
        lean_commit = m.group(1) if m else "-"
        head = C.head_line(os.environ.get("GITHUB_SHA", "-"), os.environ.get("GITHUB_RUN_ID", "-"), pinned.toolchain,
                           D.digest(Path(LEAN_ENV), man)["digest"], lean_commit)
        tsv.write_text(f"{head}\n{TSV_HEAD}\n", encoding="utf-8")
    wds: dict = {}

    def build(text: str, module: str, against: str | None = None):
        """`against`: the module whose own build folder this one imports (AXQ's query of a true twin)."""
        wd = Path(tempfile.mkdtemp(prefix=f"c7_{module}_"))
        wds[module] = wd
        t0 = time.time()
        search = list(pinned.entries) + ([str(wds[against] / "build")] if against else [])
        res = build_module(text, module, workdir=wd, search=search, prefix=lean_replay.default_wrapper(),
                           lean=pinned.lean, timeout=PER_CAP_S)
        raw = res.output or ""
        (out / "raw" / f"{module}.out").write_text(f"exit {res.rc}\n{raw}", encoding="utf-8")
        fe = C.first_error(raw)
        outcome = "BUILT" if res.ok and not fe else "NOT BUILT"
        return outcome, fe, raw, round(time.time() - t0, 2)

    def record(row, who, kind, text, outcome, fe, claim, raw, wall, note="-", axq=("-", "-", "-")):
        data = text.encode("utf-8")
        cls = "-" if outcome == "BUILT" else _label(raw)
        with open(tsv, "a", encoding="utf-8") as fh:
            fh.write("\t".join([row, who, kind, hashlib.md5(data).hexdigest(), str(len(data)), outcome, cls,
                                f"{fe[0]}:{fe[1]}" if fe else "-", claim,
                                hashlib.md5(C.mask(raw).encode("utf-8")).hexdigest(), str(wall), note, *axq]) + "\n")
        print(f"C-7 ROW {row} {kind} {who} | text md5 {hashlib.md5(data).hexdigest()} | {outcome}"
              f"{'' if cls == '-' else ' ' + cls}{' at ' + str(fe[0]) + ':' + str(fe[1]) if fe else ''} | {claim}",
              flush=True)
    build.wds = wds                            # L2 staging 1 (bb R-638 s-1): the census's work folders, for the L2 rows
    build.out = out
    return build, record


def _label(raw: str) -> str:
    """A class LABEL only (never compared): Block 2's table, R9."""
    low = " ".join((raw or "").split()).lower()
    for name, pat in (("IMPORT", r"unknown module prefix|unknown package|object file .* does not exist"),
                      ("UNKNOWN_NAME", r"unknown identifier|unknown constant|unknown namespace"),
                      ("REFUTED", r"proved that the proposition|is false|ring failed, ring expressions not equal"),
                      ("TACTIC", r"linarith failed|norm_num failed|unsolved goals|decide failed|omega could not|"
                                 r"positivity failed|nlinarith failed|simp made no progress|failed to prove|"
                                 r"no goals to be solved|made no progress"),
                      ("TYPE", r"type mismatch|failed to synthesize"), ("SYNTAX", r"unexpected token"),
                      ("RESOURCE", r"deterministic\) timeout|maximum number of heartbeats|out of memory")):
        if re.search(pat, low):
            return name
    return "OTHER"


def _pair_ids():
    return [f"{r['nn']}-{r['emitter']}" for r in census()]


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("i", range(C.ADAPTERS), ids=lambda i: f"pair{i + 1:02d}")
def test_T_each_census_pair(built, i):
    build, record = built
    r = census()[i]
    who = r["emitter"]
    t_out, t_fe, t_raw, t_w = build(r["true"], f"Census_T{r['nn']}")
    axq, answered = ("-", "-", "-"), True
    if t_out == "BUILT":                       # f-2, AXQ: a second file asks the recorded text's axioms
        q = C.axioms_query(r["true"], f"Census_T{r['nn']}")
        _q_out, _q_fe, q_raw, _q_w = build(q, f"Census_A{r['nn']}", against=f"Census_T{r['nn']}")
        ax = C.parse_axioms(q_raw)
        answered = ax is not None
        axq = (",".join(ax) if ax else ("none" if ax == [] else "?"), hashlib.md5(q.encode("utf-8")).hexdigest(),
               C.refusal_list(r["true"]))
    record(f"S1.{r['nn']}", who, "true", r["true"], t_out, t_fe, "-", t_raw, t_w, axq=axq)
    f_out, f_fe, f_raw, f_w = build(r["forged"], f"Census_F{r['nn']}")
    line, at, host = C.claim_rule(r["true"], r["forged"], f_raw) if f_out != "BUILT" else (None, None, "-")
    claim = "-" if f_out == "BUILT" else ("AT its claim" if at else f"NOT at its claim ({host})")
    record(f"S1T.{r['nn']}", who, "forged", r["forged"], f_out, f_fe, claim, f_raw, f_w,
           "NOT A CONTROL (sample only)" if who in C.NOT_A_CONTROL else "-")
    problems = [] if answered else ["the axioms query did not answer (AXQ)"]
    if (t_out == "BUILT") == (who in C.TRUE_NOT_BUILT):
        problems.append(f"the true twin {t_out} (registered {'NOT BUILT' if who in C.TRUE_NOT_BUILT else 'BUILT'})")
    if f_out == "BUILT":
        problems.append("VOID: the forged twin BUILT")
    elif who in C.NOT_A_CONTROL and at:
        problems.append("the register is stale: a NOT_A_CONTROL twin now fails AT its claim")
    elif who not in C.NOT_A_CONTROL and not at:
        problems.append(f"VOID: the forged twin fails NOT at its claim ({host}): a FRAME fault of the control")
    assert problems == [], (f"S1.{r['nn']}/S1T.{r['nn']} {who}", problems, C.mask(f_raw)[:800])


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("name", FROZEN_NAMES)
def test_X_each_frozen_example_file(built, name):
    build, record = built
    path = next(p for p in C.frozen_examples() if p.parent.parent.name == name)
    text = path.read_text(encoding="utf-8")
    out, fe, raw, w = build(text, f"Frozen_{name}")
    asserted = name in C.FROZEN_MEASURED_BUILT
    record(f"X.{name}", name, "example", text, out, fe, "-", raw, w, "asserted BUILT" if asserted else "recorded")
    if asserted:
        assert out == "BUILT", (name, C.mask(raw)[:800])


# ---------------------------------------------------------------- L2 staging 1: the vacuity readings (bb R-638..R-642)
#: The L2 rows read, they do not judge: each records check-built's three fields for one true twin, in l2_readings.tsv,
#: and fails only when the reader did not run (an exit outside {0, 13}, or a timeout). The plant runs FIRST and must
#: read VACUOUS 2/2. Each row is its own test id, after the census tests, so a reader fault never moves a census id;
#: and no reading depends on the plant's outcome (bb R-642). One session budget: L2_BUDGET_S, from the first L2 call.
_L2 = {"t0": None}


def _l2_rows() -> list:
    """(census row id, adapter name) for the L2_WAVE1 adapters, in census order (sorted adapter names, from 01)."""
    import telperion.negctrl_adapters  # noqa: F401
    from telperion.negative_control_harness import registered_adapters
    ads = registered_adapters()
    return [(f"S1.{i:02d}", n) for i, n in enumerate(sorted(ads), 1) if ads[n].emitter_name in C.L2_WAVE1]


def _l2_check(build, row: str, emitter: str, module: str, text: str, workdir: Path):
    """check-built --json on `module` (its olean in `workdir/build`, its source `workdir/src`), as probe v2 did, within
    the session budget; one row appended to l2_readings.tsv. Returns the row dict."""
    import shutil
    import subprocess
    import tempfile
    tsv = build.out / "l2_readings.tsv"
    if not tsv.exists():
        tsv.write_text(C.L2_TSV_HEAD + "\n", encoding="utf-8")
    if _L2["t0"] is None:
        _L2["t0"] = time.monotonic()
    proj = Path(tempfile.mkdtemp(prefix=f"l2_{row}_"))
    lib = proj / ".lake" / "build" / "lib" / "lean"
    lib.mkdir(parents=True)
    for f in (workdir / "build").glob(f"{module}.*"):
        shutil.copy2(f, lib / f.name)
    src = workdir / "src" / f"{module}.lean"
    argv = ["telperion", "check-built", "--project", str(proj), "--import", module, "--theorem", "negctrl_true_twin",
            "--file", str(src), "--json"]

    def call(_payload, timeout):
        t = time.time()
        try:
            r = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"timeout": True, "wall": round(time.time() - t, 1)}
        (build.out / "raw" / f"L2_{row}.stdout.json").write_text(r.stdout, encoding="utf-8")
        (build.out / "raw" / f"L2_{row}.stderr.txt").write_text(r.stderr, encoding="utf-8")
        return {"exit": r.returncode, "stdout": r.stdout, "wall": round(time.time() - t, 1)}

    left = C.L2_BUDGET_S - (time.monotonic() - _L2["t0"])
    out = C.l2_run([(row, None)], call, budget_s=left, per_call_s=C.L2_PER_CALL_S)[0]
    md5 = hashlib.md5(text.encode("utf-8")).hexdigest()
    with open(tsv, "a", encoding="utf-8") as fh:
        fh.write("\t".join(str(x) for x in (row, emitter, module, md5, out["exit"], out["wall_s"], out["V3FULL"],
                                              out["open_columns"], out["examined_full"], out["note"])) + "\n")
    return out


@pytest.mark.lean
@needs_env
def test_L2_plant(built):
    """The CI control, run first: the probe's vacuous twin must read VACUOUS with both hypotheses examined."""
    build, _record = built
    module = "Census_L2PLANT"
    out, fe, raw, _w = build(C.L2_PLANT_TEXT, module)
    assert out == "BUILT", ("the plant does not build", C.mask(raw)[:800])
    r = _l2_check(build, "L2.PLANT", "plant", module, C.L2_PLANT_TEXT, build.wds[module])
    assert r["exit"] in (0, 13) and r["V3FULL"] == "VACUOUS" and r["examined_full"] == "2/2", r


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("row,adapter", _l2_rows(), ids=[r for r, _a in _l2_rows()])
def test_L2_reading(built, row, adapter):
    """One true twin's reading, recorded (staging 2 judges it). The census's own olean and source are used; the
    source's md5 must equal the census row's text."""
    build, _record = built
    nn = row.split(".")[1]
    r = next(x for x in census() if x["nn"] == nn)
    module = f"Census_T{nn}"
    assert module in build.wds, f"{row}: the census did not build {module} in this session"
    src = (build.wds[module] / "src" / f"{module}.lean").read_text(encoding="utf-8")
    assert hashlib.md5(src.encode("utf-8")).hexdigest() == hashlib.md5(r["true"].encode("utf-8")).hexdigest(), row
    out = _l2_check(build, row, r["emitter"], module, r["true"], build.wds[module])
    assert out["exit"] in (0, 13), (row, out)
