"""R1C C-2 (O6): routing.py, one table of routes, replaces prove._DEFAULT_RUNGS and tactic._OVER_ALL_REALS_EMITTERS.

The note: arch/r2/r1c/C2_O6_NOTE_v0.1_scratch.md (007bedc3). bb's FIT: REVIEW_R1C_C2_NOTE_v0.1_bb.md (400221f2), with
Q-1, Q-3 and Q-4 accepted, Q-2 as c2-1, and c2-2 to c2-4. The source: KERNEL_BRIDGE_ARCH v0.3 lines 30, 58 and 127.
Base: main ee7b0873. No Lean: the kernel rows run on k4_world's BatchWorld.

The rows:
- O6-1 the API: Route's six fields, ROUTES, the rung callables, over_all_reals, and Route's docstring (Q-4: this
  `applies` is not a pure shape test).
- O6-2 the two tables replaced: no literal ladder in prove.py, no literal emitter set in tactic.py; the old names are
  aliases derived from ROUTES.
- O6-3 the tie keys: ROUTES' tie_tactics keys equal kernel/tie_tactics' TIE_TACTICS keys, both ways (Q-1).
- O6-4, O6-5, O6-6 the byte-identity (f-4): the corpus of tests/r1c_o6_corpus.py, BEFORE against AFTER, row by row.
  - BEFORE (c2-1): ONE fresh subprocess (tests/r1c_o6_before_leg.py) whose meta-path finder maps telperion.prove and
    telperion.tactic to the md5-pinned copies of main's files, before `import telperion`. Nothing in this process is
    swapped.
  - AFTER: this process, with the code under test.
  - O6-4: 93 API rows (prove_goal's ProofResult and kernel_rungs' full event list); O6-5: 24 CLI rows
    (`prove --json`, no --kernel and no TELPERION_LEAN_ENV in either leg; after C-11 no env still means no kernel); O6-6:
    3 kernel rows, one per route, through KernelPipeline.prove with the real kernel_rungs on the fake world, plus the
    row that the Tie module holds the route's tie tactic.
- O6-7 the layer rows: routing's module-level imports exactly (c2-4), its lazy imports only side modules (no certify,
  so C-2b starts from no certify<->routing edge), no kernel module imports routing, prove and tactic import it, and a
  planted import is caught.
- O6-8 the pre-move copies are md5-pinned.
- O6-9 coverage (c2-2), over the AFTER leg: every route proves; each "does not apply" arm and each refusal arm
  (ValueError included) occurs; each of the five verdicts occurs; and routing's `applies` agrees with the events.
  c2-7: where cvxpy does not import, the rows whose meaning needs the SDP finder SKIP, by name (both legs would agree
  with neither SOS route reached); CI's unit job (ci.yml `test`, all four matrix entries) installs cvxpy and runs them.
- RED v2 (bb's R-21, c2-5 to c2-7; NOTE R1C-A7): C2-5 the GATE rows (a raising route per stage, planted the same way in
  both legs); E-5 (CERTIFIABLE through `emitters=[]`, c2-6), E-6 (a second emitter) and D-1 (discharge v1 with sympy
  objects) join the corpus; O6-5b compares D-1.
- C2-1 the BEFORE leg's controls: the subprocess ran the pinned copies (file and md5); a planted one-character change
  in a scratch copy makes the identity rows' comparison fail; this process's telperion.prove and .tactic are the real
  modules afterwards.
- n-2 the two legs' cost, printed for the RED console.
- x-1 to x-4 (bb's ruling after the branch's first CI run, where one CLI row failed on a clock): the CLI rows compare
  stdout and the exit code exactly and stderr through mask_clock, which replaces only the elapsed-time tokens of the
  tool's own progress lines, each form named from the source (CLOCK_FORMS); controls that a different word, a
  different count, stdout or the exit code still fail; the M-A golden holds no text the mask changes. x-6: after the
  mask, no tool line of any recorded CLI row, either leg, holds a time token, so a new timed form is named at once.
- Q-A (bb, WORD R1C-A9): the M-A 65 rows' BEFORE leg is a golden recorded at ee7b0873 (tests/fixtures/r1c_o6_premove/
  make_ma_golden.py), keyed by Python minor and sympy version, md5-pinned. O6-4m compares the live AFTER leg with it
  where this run's key has one; elsewhere the 65 rows SKIP by name, showing the key. A planted change in the golden
  fails a row (QA control). The other 30 API goals keep both legs in every job.
- Q-C (bb): CERTIFIABLE is unreachable on the default ladder (the reading is in tests/r1c_o6_corpus.py's docstring,
  with the code lines); E-5 (emitters=[]) pins the override path that reaches it. O6-9 names the verdicts the default
  ladder covers: PROVED, FALSE, NOT_POLYA_IN_THIS_FORM and GATE_ERROR (E-3, finding F-C2-1).

LIFETIME (bb's c2-1): the identity rows hold the MOVE at C-2's commit. A later item that changes prove's or tactic's
output on purpose (r2-1a's merge-in of main, C-11) re-bases the pre-move copies or retires these rows in its own
commit, by name. C2-3 pinned src/telperion/__init__.py's md5 at ee7b0873 until C-4; it was retired at the train's
merge-in of C-4, as subsumed (bb's ruling). Its claim, that C-2 moves no package export, is now held by
tests/test_o8_lazy_init.py: R8 (the export table holds every pinned name with the same module and attribute, and its
other names are exactly ADDED_SINCE_PIN) and R1a and R1b (each pinned name is the same object)."""
from __future__ import annotations

import ast
import dataclasses
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

import pytest

import r1c_o6_corpus as C

ROOT = C.ROOT
SRC = ROOT / "src" / "telperion"
RUNNER = ROOT / "tests" / "r1c_o6_before_leg.py"

FIELDS = ("kind", "applies", "build_family", "emitter_cls", "domain", "tie_tactics")
KINDS = ("direct_polya", "sos", "rational_sos")
CLASSES = ("DirectPolyaEmitter", "SOSEmitter", "RationalSOSEmitter")
EMITTER_CLS = (("telperion.emit", "DirectPolyaEmitter"), ("telperion.emit_sos", "SOSEmitter"),
               ("telperion.emit_rational_sos", "RationalSOSEmitter"))
DOMAINS = ("nonneg", "reals", "reals")
OLD_RUNG_NAMES = ("_direct_polya_rung", "_sos_rung", "_rational_sos_rung")
DEFAULT_LADDER_VERDICTS = ("PROVED", "FALSE", "NOT_POLYA_IN_THIS_FORM", "GATE_ERROR")    # Q-C
MA_IDS = [r[0] for r in C.ma_rows()]
MA_GOLDEN_MD5 = "ee6740e138bd076516b9ab94a4e33e4b"              # bb's Q-A: recorded by make_ma_golden.py at ee7b0873
MA_GOLDEN_KEYS = {"python3.14-sympy1.14.0"}                     # the suite's own environment (the console says so)
PLANT_MA = "ma:05"
try:
    import cvxpy  # noqa: F401
    HAS_CVXPY = True
except Exception:  # noqa: BLE001 - any failure to import is "does not import"
    HAS_CVXPY = False
NEEDS_CVXPY = pytest.mark.skipif(not HAS_CVXPY, reason=(
    "c2-7: cvxpy does not import here, so the SOS and RationalSOS routes are reached in neither leg and this row would "
    "pass empty; CI's unit job (ci.yml `test`) installs cvxpy and runs it"))

# c2-4: routing's module-level imports, exactly; its telperion imports at any depth, all lazy, only these
ROUTING_TOP_LEVEL = {"__future__", "dataclasses", "importlib", "typing"}
ROUTING_LAZY_ALLOWED = {"telperion.family", "telperion.emit", "telperion.emit_sos", "telperion.emit_rational_sos"}
ROUTING_BANNED = ("telperion.checks", "telperion.kernel", "telperion.prove", "telperion.tactic", "telperion.cli",
                  "telperion.mcp_server", "telperion.missions", "telperion.islands", "telperion.closure_audit",
                  "telperion.vacuity_probes", "telperion.vacuity_battery", "telperion.certify")

PLANT_IDS = ("k0a:polya_rational", "k0a:sos_square")
PLANT_FROM = 'detail=f"certified and emitted via {rname}",'
PLANT_TO = 'detail=f"certified and emitted via {rname}.",'         # one character added


# ---------------------------------------------------------------- x-1 the clock mask (bb's ruling after CI)
#: The elapsed-time tokens of the tool's own progress lines, each form named from the source that prints it (bb's
#: x-1). Only the time becomes <t>; the counts, the words and every other line stay. A whole line must match.
CLOCK_FORMS = {
    # workflow.py:234  _phase(f"input hash done ({time.time() - t_hash:.1f}s); rendering...")
    "phase_hash_done": (re.compile(r"^(\[telperion\] emit [^\n]*: input hash done \()\d+\.\ds(\); rendering\.\.\.)$",
                                   re.M), r"\1<t>s\2"),
    # workflow.py:293-294  _phase(f"rendered {n_theorems} theorems in {len(files)} file(s) ({...:.1f}s); linting...")
    "phase_rendered": (re.compile(r"^(\[telperion\] emit [^\n]*: rendered \d+ theorems in \d+ file\(s\) \()"
                                  r"\d+\.\ds(\); linting\.\.\.)$", re.M), r"\1<t>s\2"),
    # provenance.py:37-38  heartbeat: f"[telperion] {phase}: {done}/{total} ({dt:.0f}s, eta {eta:.0f}s)"; eta is
    # float("inf") when the rate is 0, printed "inf" (provenance.py:36)
    "heartbeat": (re.compile(r"^(\[telperion\] [^\n]*: \d+/\d+ \()\d+s, eta (?:\d+|inf)s(\))$", re.M),
                  r"\1<t>s, eta <t>s\2"),
}


def mask_clock(text: str) -> str:
    for rx, repl in CLOCK_FORMS.values():
        text = rx.sub(repl, text)
    return text


#: x-6 (bb): a time token on a tool line: digits, an optional decimal part, then "s" before ")" or ",".
TOOL_PREFIX = "[telperion] "
TIME_TOKEN = re.compile(r"\d+(?:\.\d+)?s(?=[),])")


def unmasked_time_lines(legs: dict) -> list:
    """x-6: (leg, row id, line) for each stderr line of each CLI row that begins with the tool's prefix and still
    holds a time token AFTER the mask: a timed progress line of no named form (a new one in the source) is named
    here, on the first run after it appears, whatever the clock says."""
    return [(leg, rid, line) for leg, rows in legs.items() for rid, rec in rows.items()
            for line in mask_clock(rec["stderr"]).splitlines()
            if line.startswith(TOOL_PREFIX) and TIME_TOKEN.search(line)]


def cli_row(rec: dict) -> dict:
    """A CLI row as the identity rows compare it: stdout and the exit code exactly; stderr with the elapsed-time
    tokens of the tool's own progress lines masked (x-1)."""
    return {"stdout": rec["stdout"], "stderr": mask_clock(rec["stderr"]), "exit": rec["exit"]}


# ---------------------------------------------------------------- the two legs (module fixtures)
def _subprocess_leg(tmp: Path, prove_copy: Path, tactic_copy: Path, only=()) -> dict:
    out = tmp / "leg.json"
    env = {k: v for k, v in os.environ.items() if k != C.NO_ENV}
    env.update(TELPERION_HOME=str(tmp / "home"), TELPERION_KERNEL_LEDGER="off")
    t0 = time.perf_counter()
    r = subprocess.run([sys.executable, "-I", "-B", str(RUNNER), str(out), str(prove_copy), str(tactic_copy), *only],
                       cwd=str(ROOT), env=env, capture_output=True, text=True, timeout=1800)
    wall = round(time.perf_counter() - t0, 2)
    assert r.returncode == 0, (r.returncode, r.stderr[-3000:])
    res = json.loads(out.read_text(encoding="utf-8"))
    res["wall"] = wall
    return res


@pytest.fixture(scope="module")
def before(tmp_path_factory):
    return _subprocess_leg(tmp_path_factory.mktemp("r1c_o6_before"), C.PREMOVE["telperion.prove"],
                           C.PREMOVE["telperion.tactic"])


@pytest.fixture(scope="module")
def after():
    with pytest.MonkeyPatch.context() as mp:
        mp.delenv(C.NO_ENV, raising=False)
        mp.setenv("TELPERION_KERNEL_LEDGER", "off")
        t0 = time.perf_counter()
        res = C.run_all()
    res["wall"] = round(time.perf_counter() - t0, 2)
    return res


@pytest.fixture(scope="module")
def after_gate():
    return C.run_all(parts=("gate",), leg="after")


@pytest.fixture(scope="module")
def planted(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("r1c_o6_plant")
    text = C.PREMOVE["telperion.prove"].read_text(encoding="utf-8")
    assert text.count(PLANT_FROM) == 1
    copy = tmp / "prove_planted.py"
    copy.write_text(text.replace(PLANT_FROM, PLANT_TO), encoding="utf-8")
    return _subprocess_leg(tmp, copy, C.PREMOVE["telperion.tactic"], PLANT_IDS)


def _routing():
    from telperion import routing
    return routing


# ---------------------------------------------------------------- O6-1 the API
def test_O6_1_route_has_the_archs_six_fields_frozen():
    R = _routing().Route
    assert tuple(f.name for f in dataclasses.fields(R)) == FIELDS
    assert R.__dataclass_params__.frozen


def test_O6_1_the_routes_in_order():
    routes = _routing().ROUTES
    assert tuple(r.kind for r in routes) == KINDS
    assert tuple(r.domain for r in routes) == DOMAINS
    assert tuple(tuple(r.emitter_cls) for r in routes) == EMITTER_CLS
    assert tuple(r.tie_tactics for r in routes) == CLASSES


def test_O6_1_each_rung_is_named_and_labelled_as_before():
    routing = _routing()
    rungs = [routing.rung(r) for r in routing.ROUTES]
    assert [f.__name__ for f in rungs] == list(OLD_RUNG_NAMES)          # Q-3: test_k2_9b r-2 unchanged
    assert [f.label for f in rungs] == list(CLASSES)                    # K4-5f's label
    assert [f.route for f in rungs] == list(routing.ROUTES)


@pytest.mark.parametrize("name,want", [("DirectPolyaEmitter", False), ("SOSEmitter", True),
                                       ("RationalSOSEmitter", True), (None, False), ("BilinearBoxEmitter", False),
                                       ("", False)])
def test_O6_1_over_all_reals_by_the_routes_domain(name, want):
    assert _routing().over_all_reals(name) is want


def test_O6_1_route_docstring_says_this_applies_is_not_a_pure_shape_test():
    """Q-4 (bb): rational_sos' applies is `(not syms) or is_polynomial`, so the no-symbols ValueError stays first."""
    doc = " ".join((_routing().Route.__doc__ or "").split())
    assert "not a pure shape test" in doc and "no symbols" in doc, doc


# ---------------------------------------------------------------- O6-2 the two tables replaced
def _assign(tree: ast.Module, name: str):
    return [n for n in tree.body if isinstance(n, (ast.Assign, ast.AnnAssign))
            and any(isinstance(t, ast.Name) and t.id == name
                    for t in (n.targets if isinstance(n, ast.Assign) else [n.target]))]


def test_O6_2_prove_holds_no_literal_ladder_and_no_rung_bodies():
    tree = ast.parse((SRC / "prove.py").read_text(encoding="utf-8"))
    for a in _assign(tree, "_DEFAULT_RUNGS"):
        assert not isinstance(a.value, (ast.Tuple, ast.List)), ast.unparse(a)
    assert {n.name for n in tree.body if isinstance(n, ast.FunctionDef)} & set(OLD_RUNG_NAMES) == set()


def test_O6_2_the_default_rungs_are_the_routes_rungs():
    from telperion import prove
    routing = _routing()
    assert [r.route for r in prove._DEFAULT_RUNGS] == list(routing.ROUTES)
    assert [r.__name__ for r in prove._DEFAULT_RUNGS] == list(OLD_RUNG_NAMES)
    assert (prove._direct_polya_rung, prove._sos_rung, prove._rational_sos_rung) == tuple(prove._DEFAULT_RUNGS)


def test_O6_2_tactic_holds_no_literal_emitter_set():
    tree = ast.parse((SRC / "tactic.py").read_text(encoding="utf-8"))
    for a in _assign(tree, "_OVER_ALL_REALS_EMITTERS"):
        assert not isinstance(a.value, (ast.Set, ast.Tuple, ast.List)), ast.unparse(a)
    lits = {n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, str)}
    assert lits & set(CLASSES) == set()


def test_O6_2_the_all_reals_alias_is_derived_from_the_routes():
    from telperion import tactic
    routing = _routing()
    want = {r.emitter_cls[1] for r in routing.ROUTES if r.domain == "reals"}
    assert type(tactic._OVER_ALL_REALS_EMITTERS) is set and tactic._OVER_ALL_REALS_EMITTERS == want


# ---------------------------------------------------------------- O6-3 the tie keys, both ways (Q-1)
def test_O6_3_route_tie_keys_equal_the_kernels_table_keys():
    from telperion.kernel.tie_tactics import TIE_TACTICS
    keys = [r.tie_tactics for r in _routing().ROUTES]
    assert set(keys) == set(TIE_TACTICS) and len(keys) == len(set(keys))


# ---------------------------------------------------------------- O6-4 / O6-5 / O6-6 the byte-identity
@pytest.mark.parametrize("rid", [r for r in C.api_ids() if not r.startswith("ma:")])
def test_O6_4_api_row_is_byte_identical(before, after, rid):
    b, a = before["api"][rid], after["api"][rid]
    assert b["result"] == a["result"]
    assert b["events"] == a["events"]


def _ma_doc() -> dict:
    return json.loads(C.MA_GOLDEN.read_text(encoding="utf-8"))


def check_ma_row(doc: dict, after: dict, rid: str, key: str) -> None:
    """One M-A row: the golden's BEFORE output for `key` against the live AFTER leg, byte for byte."""
    want, got = doc["keys"][key]["rows"][rid], after["api"][rid]
    assert want["result"] == got["result"]
    assert want["events"] == got["events"]


def _ma_key_or_skip(doc: dict) -> str:
    key = C.env_key()
    if key not in doc["keys"]:
        pytest.skip(f"bb's Q-A: no M-A golden has this run's key {key} (the golden holds {sorted(doc['keys'])}); the "
                    "65 M-A rows compare only where a golden was recorded for the same Python minor and sympy version")
    return key


@pytest.mark.parametrize("rid", MA_IDS)
def test_O6_4m_ma_row_equals_the_recorded_golden(after, rid):
    doc = _ma_doc()
    check_ma_row(doc, after, rid, _ma_key_or_skip(doc))


def test_QA_the_ma_golden_is_pinned_and_names_its_keys():
    assert hashlib.md5(C.MA_GOLDEN.read_bytes()).hexdigest() == MA_GOLDEN_MD5
    doc = _ma_doc()
    assert doc["made_at"] == "ee7b087379f4b947e3ffb350ad7dc32652c7becf" and set(doc["keys"]) == MA_GOLDEN_KEYS
    assert all(set(v["rows"]) == set(MA_IDS) for v in doc["keys"].values())


def test_QA_control_a_planted_change_in_the_golden_fails_a_row(after):
    doc = _ma_doc()
    key = _ma_key_or_skip(doc)
    check_ma_row(doc, after, PLANT_MA, key)                         # the recorded golden passes
    planted = json.loads(json.dumps(doc))
    r = planted["keys"][key]["rows"][PLANT_MA]["result"]
    planted["keys"][key]["rows"][PLANT_MA]["result"] = r[:-1] + ("X" if r[-1] != "X" else "Y")   # one character
    with pytest.raises(AssertionError):
        check_ma_row(planted, after, PLANT_MA, key)


@pytest.mark.parametrize("rid", C.cli_ids())
def test_O6_5_cli_prove_json_row_is_byte_identical(before, after, rid):
    assert cli_row(before["cli"][rid]) == cli_row(after["cli"][rid])


# x-1, x-2, x-4: the mask's own rows. RED: the CI job's two stderr texts (telperion-ci 49960025024,
# test (3.11, sympy), row a4:g12), which differ only in a time.
_CI_STDERR = ("[telperion] emit Goal: input hash over 1 cells...\n"
              "[telperion] family_hash Goal: 1/1 (0s, eta 0s)\n"
              "[telperion] emit Goal: input hash done (0.0s); rendering...\n"
              "[telperion] emit Goal: rendered 1 theorems in 1 file(s) ({}s); linting...\n")
_CI_ROW = {"stdout": '{"proved": true}\n', "stderr": _CI_STDERR.format("0.0"), "exit": 0}


def _with(**kw) -> dict:
    return {**_CI_ROW, **kw}


def test_x1_red_two_cli_rows_differing_only_in_a_time_compare_equal():
    assert cli_row(_CI_ROW) == cli_row(_with(stderr=_CI_STDERR.format("0.1")))


MASK_SAMPLES = {   # form: (a line as the source prints it, the masked line)
    "phase_hash_done": ("[telperion] emit Goal: input hash done (12.3s); rendering...",
                        "[telperion] emit Goal: input hash done (<t>s); rendering..."),
    "phase_rendered": ("[telperion] emit Goal: rendered 1 theorems in 1 file(s) (0.1s); linting...",
                       "[telperion] emit Goal: rendered 1 theorems in 1 file(s) (<t>s); linting..."),
    "heartbeat": ("[telperion] family_hash Goal: 1/1 (0s, eta 0s)",
                  "[telperion] family_hash Goal: 1/1 (<t>s, eta <t>s)"),
    "heartbeat_eta_inf": ("[telperion] render Goal [direct_polya]: 200/400 (0s, eta infs)",
                          "[telperion] render Goal [direct_polya]: 200/400 (<t>s, eta <t>s)"),
}


@pytest.mark.parametrize("form", sorted(MASK_SAMPLES))
def test_x1_the_mask_on_each_named_form(form):
    line, want = MASK_SAMPLES[form]
    assert cli_row(_with(stderr=line + "\n"))["stderr"] == want + "\n"


def test_x1_a_line_with_no_time_is_untouched():
    for line in ("[telperion] emit Goal: input hash over 1 cells...", "PROVED via DirectPolyaEmitter",
                 "rendered 1 theorems in 1 file(s) (0.1s); linting...",          # not the tool's own line: no prefix
                 "[telperion] emit Goal: something else (0.1s)"):               # the tool's prefix, not a named form
        assert cli_row(_with(stderr=line + "\n"))["stderr"] == line + "\n"


def test_x2_control_a_different_word_in_stderr_still_fails():
    other = _CI_STDERR.format("0.1").replace("rendering...", "printing...")
    assert cli_row(_CI_ROW) != cli_row(_with(stderr=other))


@pytest.mark.parametrize("old,new", [("rendered 1 theorems", "rendered 2 theorems"), ("1/1 (0s", "2/2 (0s")],
                         ids=["rendered", "heartbeat"])
def test_x2_control_a_different_count_on_a_masked_line_still_fails(old, new):
    other = _CI_STDERR.format("0.1").replace(old, new)
    assert other != _CI_STDERR.format("0.1")
    assert cli_row(_CI_ROW) != cli_row(_with(stderr=other))


def test_x2_control_stdout_and_exit_are_compared_exactly():
    assert cli_row(_CI_ROW) != cli_row(_with(stdout='{"proved": true} \n'))
    assert cli_row(_CI_ROW) != cli_row(_with(exit=1))


def test_x6_no_tool_line_holds_a_time_after_the_mask(before, after):
    assert unmasked_time_lines({"before": before["cli"], "after": after["cli"]}) == []


def test_x6_control_a_fourth_timed_form_is_reported():
    planted = "[telperion] emit Goal: proof search done (0.3s); writing..."      # a timed line of no named form
    legs = {"before": {"a4:g12": _CI_ROW},
            "after": {"a4:g12": _with(stderr=_CI_STDERR.format("0.1") + planted + "\n"), "a4:g01": _CI_ROW}}
    assert unmasked_time_lines({"before": {"a4:g12": _CI_ROW}, "after": {"a4:g12": _CI_ROW}}) == []
    assert unmasked_time_lines(legs) == [("after", "a4:g12", planted)]


def test_x4_the_golden_holds_nothing_the_mask_changes():
    """x-4: the M-A golden records API rows only (result and events, which check_ma_row compares, and the coverage
    facts): no stderr; none of its texts holds a masked form."""
    doc = _ma_doc()
    for key in doc["keys"]:
        for rid, row in doc["keys"][key]["rows"].items():
            assert set(row) == {"result", "events", "facts"}, (key, rid)
            for text in (row["result"], row["events"], json.dumps(row["facts"])):
                assert cli_row(_with(stderr=text))["stderr"] == text, (key, rid)


@pytest.mark.parametrize("rid", C.DISCHARGE_IDS)
def test_O6_5b_discharge_v1_with_sympy_objects_is_byte_identical(before, after, rid):
    assert before["discharge"][rid] == after["discharge"][rid]


@pytest.mark.parametrize("gid", C.GATE_IDS)
def test_C2_5_a_raising_route_gives_the_same_gate_error(before, after_gate, gid):
    """c2-5: the ProofResult, its gate_errors and the triage verdict, equal between the legs; GATE_ERROR in both."""
    b, a = before["gate"][gid], after_gate["gate"][gid]
    assert b["verdict"] == "GATE_ERROR" == a["verdict"]
    assert b["gate_errors"] == a["gate_errors"]
    assert b["result"] == a["result"] and b["events"] == a["events"]


@pytest.mark.parametrize("rid", C.kernel_ids())
def test_O6_6_kernel_row_is_identical_on_the_fake_world(before, after, rid):
    assert before["kernel"][rid] == after["kernel"][rid]


@pytest.mark.parametrize("rid,kind", [(r[0], k) for r, k in zip(C.KERNEL_ROWS, KINDS)])
def test_O6_6_the_tie_module_holds_the_routes_tie_tactic(after, rid, kind):
    from telperion.kernel.tie_tactics import tie_tactic
    route = {r.kind: r for r in _routing().ROUTES}[kind]
    row = after["kernel"][rid]
    full = f"TelperionK.{row['name']}.{row['name'].lower()}"
    ties = [t for k, t in row["validated"] if k == "tie"]
    # kernel/assemble.py:80 writes each tactic line under `:= by`, indented by two spaces; the same here
    want = "\n".join("  " + ln for ln in tie_tactic(route.tie_tactics, full).split("\n"))
    assert ties and any(want in t for t in ties), ties[:1]


# ---------------------------------------------------------------- O6-7 the layer rows (c2-4)
def _module_name(f: Path, root: Path) -> str:
    parts = list(f.relative_to(root.parent).with_suffix("").parts)
    return ".".join(parts[:-1] if parts[-1] == "__init__" else parts)


def _imports(f: Path, root: Path, top_level_only: bool = False):
    """(imported module, line) for each import in `f` (top-level statements only, or at any depth), relative resolved."""
    mod = _module_name(f, root)
    pkg = mod if f.name == "__init__.py" else mod.rsplit(".", 1)[0]
    tree = ast.parse(f.read_text(encoding="utf-8"))
    nodes = tree.body if top_level_only else list(ast.walk(tree))
    for node in nodes:
        if isinstance(node, ast.ImportFrom):
            if node.level:
                base = pkg.split(".")[: len(pkg.split(".")) - (node.level - 1)]
                full = ".".join(base + ([node.module] if node.module else []))
            else:
                full = node.module or ""
            if node.module is None:
                for a in node.names:
                    yield f"{full}.{a.name}", node.lineno
            else:
                yield full, node.lineno
        elif isinstance(node, ast.Import):
            for a in node.names:
                yield a.name, node.lineno


def _under(name: str, prefix: str) -> bool:
    return name == prefix or name.startswith(prefix + ".")


def routing_problems(root: Path = SRC) -> list[str]:
    f = root / "routing.py"
    top = {m.split(".")[0] if not m.startswith(root.name) else m for m, _ in _imports(f, root, top_level_only=True)}
    out = []
    if top != ROUTING_TOP_LEVEL:
        out.append(f"module-level imports {sorted(top)} != {sorted(ROUTING_TOP_LEVEL)}")
    for m, line in _imports(f, root):
        if _under(m, root.name):
            if any(_under(m, b) for b in ROUTING_BANNED):
                out.append(f"routing.py:{line} imports {m} (banned)")
            elif m not in ROUTING_LAZY_ALLOWED:
                out.append(f"routing.py:{line} imports {m} (not in the allowed side modules)")
    return out


def test_O6_7_routing_imports_exactly_what_c2_4_records():
    assert routing_problems() == []


def test_O6_7_no_kernel_module_imports_routing():
    """A pin today (kernel/ imports no side module at main) that stays: Q-1 keeps the tie texts in the kernel."""
    hits = [(_module_name(f, SRC), m) for f in sorted((SRC / "kernel").rglob("*.py")) for m, _ in _imports(f, SRC)
            if _under(m, "telperion.routing")]
    assert hits == []


def test_O6_7_prove_and_tactic_import_routing():
    for name in ("prove.py", "tactic.py"):
        assert any(_under(m, "telperion.routing") for m, _ in _imports(SRC / name, SRC)), name


@pytest.mark.parametrize("line,want", [("from .kernel import tie_tactics\n", "banned"),
                                       ("from .certify import certify\n", "banned"),
                                       ("import sympy\n", "module-level"),
                                       ("def f():\n    from .expr import rat_lean\n", "not in the allowed")],
                         ids=["kernel", "certify", "sympy-at-top", "expr-lazily"])
def test_O6_7_control_a_planted_import_is_caught(tmp_path, line, want):
    pkg = tmp_path / "telperion"
    pkg.mkdir()
    (pkg / "__init__.py").write_text("")
    (pkg / "routing.py").write_text("from __future__ import annotations\nimport importlib\n"
                                    "from dataclasses import dataclass\nfrom typing import Callable\n" + line)
    probs = routing_problems(pkg)
    assert any(want in p for p in probs), probs


# ---------------------------------------------------------------- O6-8 the pre-move copies
@pytest.mark.parametrize("mod", sorted(C.PREMOVE))
def test_O6_8_the_premove_copy_is_pinned(mod):
    assert hashlib.md5(C.PREMOVE[mod].read_bytes()).hexdigest() == C.PREMOVE_MD5[mod]


# ---------------------------------------------------------------- O6-9 coverage (c2-2), over the AFTER leg
def _facts(after):
    return {rid: v["facts"] for rid, v in after["api"].items()}


def _events(f, cls):
    return [e for e in f["events"] if e[0] == cls]


@pytest.mark.parametrize("cls", ["DirectPolyaEmitter", pytest.param("SOSEmitter", marks=NEEDS_CVXPY),
                                 pytest.param("RationalSOSEmitter", marks=NEEDS_CVXPY)])
def test_O6_9_the_route_proves_at_least_once(after, cls):
    got = [rid for rid, f in _facts(after).items() if not f["override"] and f["verdict"] == "PROVED"
           and f["emitter"] == cls]
    print(cls, "proves", len(got), "rows, e.g.", got[:3])
    assert got


def _arm_rows(after, arm):
    facts = {rid: f for rid, f in _facts(after).items() if not f["override"]}
    test = {
        "direct_polya refuses": lambda f: ["DirectPolyaEmitter", "refused"] in [e[:2] for e in f["events"]],
        "sos does not apply (not polynomial)": lambda f: not _events(f, "SOSEmitter") and f["polynomial"] is False,
        "sos refuses in certify (CertificationError)":
            lambda f: ["SOSEmitter", "refused", "CertificationError"] in f["events"],
        "sos refuses: no symbols (ValueError)": lambda f: ["SOSEmitter", "refused", "ValueError"] in f["events"],
        "rational_sos does not apply (not polynomial)":
            lambda f: f["nsyms"] and not _events(f, "RationalSOSEmitter") and f["polynomial"] is False,
        "rational_sos does not apply (the finder finds none)":
            lambda f: f["nsyms"] and not _events(f, "RationalSOSEmitter") and f["polynomial"] is True,
        "rational_sos refuses: no symbols, first (ValueError)":
            lambda f: ["RationalSOSEmitter", "refused", "ValueError"] in f["events"],
    }[arm]
    return [rid for rid, f in facts.items() if test(f)]


ARMS = ["direct_polya refuses", "sos does not apply (not polynomial)",
        pytest.param("sos refuses in certify (CertificationError)", marks=NEEDS_CVXPY),
        "sos refuses: no symbols (ValueError)", "rational_sos does not apply (not polynomial)",
        pytest.param("rational_sos does not apply (the finder finds none)", marks=NEEDS_CVXPY),
        "rational_sos refuses: no symbols, first (ValueError)"]


@pytest.mark.parametrize("arm", ARMS, ids=["dp-refuses", "sos-not-poly", "sos-certify-refuses", "sos-no-symbols",
                                          "rsos-not-poly", "rsos-finder-none", "rsos-no-symbols-first"])
def test_O6_9_each_not_applies_and_each_refusal_arm_occurs(after, arm):
    rows = _arm_rows(after, arm)
    print(arm, len(rows), "rows, e.g.", rows[:3])
    assert rows
    if arm.startswith("rational_sos refuses"):
        assert "E-3" in rows                                         # Q-4: the no-symbols raise before the poly test


@pytest.mark.parametrize("verdict", DEFAULT_LADDER_VERDICTS)
def test_O6_9_each_default_ladder_verdict_occurs(after, verdict):
    rows = [rid for rid, f in _facts(after).items() if not f["override"] and f["verdict"] == verdict]
    print(verdict, len(rows), "rows, e.g.", rows[:4])
    assert rows


def test_O6_9_certifiable_only_through_the_emitters_override(after):
    """Q-C: CERTIFIABLE is unreachable on the default ladder (r1c_o6_corpus's docstring has the reading); E-5,
    emitters=[], is the row that reaches it, pinning the override path C-2 leaves unchanged."""
    rows = [rid for rid, f in _facts(after).items() if f["verdict"] == "CERTIFIABLE"]
    assert rows == ["E-5"] and _facts(after)["E-5"]["override"], rows


def test_O6_9_routing_applies_agrees_with_the_events(after):
    """For every API row and route: a route that does not apply has no event, and a route with an event applies."""
    routing = _routing()
    bad = []
    for rid, expr, syms, emitters in C._api_goals():
        if emitters is not None:
            continue
        f = after["api"][rid]["facts"]
        for route, cls in zip(routing.ROUTES, CLASSES):
            has = bool(_events(f, cls))
            applies = route.applies(expr, syms)
            if has and not applies:
                bad.append((rid, route.kind))
    assert bad == []


# ---------------------------------------------------------------- C2-1 the BEFORE leg's controls
def test_C2_1_the_before_leg_ran_the_pinned_copies(before):
    for mod, p in C.PREMOVE.items():
        assert before["modules"][mod] == {"file": str(p), "md5": C.PREMOVE_MD5[mod]}
    assert Path(before["telperion_file"]) == SRC / "__init__.py"


def test_C2_1_control_a_planted_character_fails_the_identity_rows(planted, after):
    assert planted["modules"]["telperion.prove"]["md5"] != C.PREMOVE_MD5["telperion.prove"]
    for rid in PLANT_IDS:
        assert planted["api"][rid]["result"] != after["api"][rid]["result"], rid
        assert cli_row(planted["cli"][rid]) != cli_row(after["cli"][rid]), rid


def test_C2_1_this_process_runs_the_real_modules_afterwards(before, after):
    import telperion
    from telperion import prove, tactic
    assert Path(sys.modules["telperion.prove"].__file__) == SRC / "prove.py" and telperion.prove is prove
    assert Path(sys.modules["telperion.tactic"].__file__) == SRC / "tactic.py" and telperion.tactic is tactic
    assert tactic.prove_goal is prove.prove_goal


# ---------------------------------------------------------------- n-2 the cost
def test_n2_the_two_legs_cost_is_measured(before, after):
    print(f"COST before leg (subprocess wall) {before['wall']} s, parts {before['timings']}; "
          f"after leg {after['wall']} s, parts {after['timings']}; "
          f"sum {round(before['wall'] + after['wall'], 2)} s (bb's line: about 240 s in a CI job)")
    assert before["wall"] > 0 and after["wall"] > 0
