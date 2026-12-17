"""R1C C-2 (O6): the golden corpus and its runner, shared by both legs of tests/test_r1c_o6_routing.py.

Not a test file: nothing here is collected. The note is arch/r2/r1c/C2_O6_NOTE_v0.1_scratch.md (007bedc3), section 3;
bb's FIT is REVIEW_R1C_C2_NOTE_v0.1_bb.md (400221f2), c2-1 and c2-2.

The corpus (named before RED; RED v2 adds c2-5 to c2-7 of bb's R-21: 95 API rows, 24 CLI rows, 1 discharge row with
sympy objects, 3 kernel rows, 3 GATE rows):
- tests/fixtures/k0a_prove_golden.json: 7 text goals (API, CLI);
- tests/fixtures/k4_a4_goals.json: the 17 A-4 goals of K-2 (API, CLI);
- tests/fixtures/k0b_c9_ma_corpus.json: 65 goals in sympy srepr, rebuilt as test_ma_corpus_changes_no_verdict
  rebuilds them (API only);
- E-1 to E-4, API only: `2` and `-1` with no symbols, `u/(u + 1)` with the symbols () (an undeclared free symbol),
  and `1 + u` with `emitters=[DirectPolyaEmitter()]` (the override, a ladder of its own and not a route);
- E-5 and E-6 (RED v2): `1 + u` with `emitters=[]`, the one door to CERTIFIABLE by reading (c2-6: on the default ladder
  DirectPolya's certify of the base family IS polya_certify with no pin or dual-engine check, certify.py:1390-1394 and
  family.py:171-179, so when triage runs diagnose's polya_certify (diagnose.py:162-167) has already refused); and
  `1 + u` with `emitters=[SOSEmitter(), DirectPolyaEmitter()]`, a second emitter (a gate at emit, then PROVED);
- D-1 (RED v2): `discharge` v1 with sympy objects, `(u - 1)**2` and `(u,)` (tactic.py's non-wire branch);
- G-applies, G-build_family, G-emit (RED v2, c2-5): `1 + u` on a ladder of ONE planted raising route, planted the same
  way in both legs: in the BEFORE leg as a rung in prove._DEFAULT_RUNGS (main's shape); in the AFTER leg as a Route
  passed through routing.rung into prove._DEFAULT_RUNGS, so routing.rung's wrapping of `applies` is under test;
- the kernel rows, one goal per route, through KernelPipeline.prove with the REAL kernel_rungs on k4_world's
  BatchWorld (no Lean).

`run_all()` imports telperion lazily, so the same code serves the BEFORE leg (a fresh subprocess whose meta-path finder
maps telperion.prove and telperion.tactic to the pre-move copies; r1c_o6_before_leg.py) and the AFTER leg (the pytest
process). Every output is a string, compared byte for byte."""
from __future__ import annotations

import contextlib
import io
import json
import os
import re
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"
FIXTURES = TESTS / "fixtures"
PREMOVE_DIR = FIXTURES / "r1c_o6_premove"
#: the pre-move copies: `git show ee7b0873:src/telperion/<name>.py`, byte for byte (main ee7b087379f4 at RED)
PREMOVE = {"telperion.prove": PREMOVE_DIR / "prove_at_ee7b0873.py",
           "telperion.tactic": PREMOVE_DIR / "tactic_at_ee7b0873.py"}
PREMOVE_MD5 = {"telperion.prove": "186aeeb311e3f378f2436fa7923d82e2",
               "telperion.tactic": "99990ad1f963ce764e61a5578393fb0a"}
NO_ENV = "TELPERION_LEAN_ENV"           # unset in both legs: no --kernel, no env (f-4; after C-11 still no kernel)
#: bb's Q-A (WORD R1C-A9): the M-A 65 rows' BEFORE leg is a golden recorded at ee7b0873 by make_ma_golden.py (beside
#: it), keyed by Python minor and sympy version; the AFTER leg runs live and is compared where this run's key has one.
MA_GOLDEN = PREMOVE_DIR / "ma_golden_at_ee7b0873.json"


def env_key() -> str:
    """The golden's key for this interpreter: Python major.minor and sympy's version, e.g. python3.14-sympy1.14.0."""
    import sys

    import sympy
    return f"python{sys.version_info.major}.{sys.version_info.minor}-sympy{sympy.__version__}"


def _load(name: str):
    return json.loads((FIXTURES / name).read_text(encoding="utf-8"))


def text_rows() -> list[tuple[str, str, str]]:
    """(row id, expression, symbols) for the 24 text goals: K-0a's 7, then A-4's 17."""
    rows = [(f"k0a:{g['id']}", g["expression"], g["symbols"]) for g in _load("k0a_prove_golden.json")["goals"]]
    rows += [(f"a4:g{i:02d}", e, s) for i, (e, s) in enumerate(_load("k4_a4_goals.json")["goals"], 1)]
    return rows


def ma_rows() -> list[tuple[str, str, list]]:
    """(row id, goal srepr, symbol sreprs) for the M-A corpus's 65 goals."""
    return [(f"ma:{i:02d}", r["goal"], r["symbols"]) for i, r in enumerate(_load("k0b_c9_ma_corpus.json")["rows"], 1)]


EDGE_IDS = ("E-1", "E-2", "E-3", "E-4", "E-5", "E-6")
DISCHARGE_IDS = ("D-1",)
GATE_IDS = ("G-applies", "G-build_family", "G-emit")
_PLANTED = None


def __getattr__(name):
    """PEP 562: `PlantedEmitter`, made on first use (so importing this module imports no telperion module). A
    DirectPolyaEmitter whose emit_body raises: the GATE rows' emit-stage plant, named by its class in both legs."""
    global _PLANTED
    if name != "PlantedEmitter":
        raise AttributeError(name)
    if _PLANTED is None:
        from telperion.emit import DirectPolyaEmitter

        class PlantedEmitter(DirectPolyaEmitter):
            def emit_body(self, fam, profile):
                raise RuntimeError("planted: emit")
        _PLANTED = PlantedEmitter
    return _PLANTED


def _raiser(msg):
    def f(*a, **k):
        raise RuntimeError(msg)
    return f
KERNEL_ROWS = (("K-direct_polya", "kpolya", "1 + u", "u"),           # DirectPolya proves first
               ("K-sos", "ksos", "(u - 1)**2", "u"),                  # DirectPolya refuses; SOS proves
               ("K-rational_sos", "krsos", "x**4*y**2 + x**2*y**4 - 3*x**2*y**2 + 1", "x,y"))   # Motzkin


def api_ids() -> list[str]:
    return [r[0] for r in text_rows()] + [r[0] for r in ma_rows()] + list(EDGE_IDS)


def cli_ids() -> list[str]:
    return [r[0] for r in text_rows()]


def kernel_ids() -> list[str]:
    return [r[0] for r in KERNEL_ROWS]


def _api_goals():
    """(row id, expr, syms, emitters) for every API row; the parse is parse_goal's (the CLI's own)."""
    import sympy as sp

    from telperion.emit import DirectPolyaEmitter
    from telperion.parsing import parse_goal
    out = []
    for rid, e, s in text_rows():
        expr, syms = parse_goal(e, s)
        out.append((rid, expr, tuple(syms), None))
    for rid, g, ss in ma_rows():
        out.append((rid, sp.sympify(g), tuple(sp.sympify(x) for x in ss), None))
    from telperion.emit_sos import SOSEmitter
    u = sp.Symbol("u", nonnegative=True)
    # E-3 (finding F-C2-1, not C-2's to fix): a plain API input that reaches GATE_ERROR (DirectPolya's emit raises
    # TypeError on the undeclared symbol). Its identity row pins TODAY's behaviour and is re-based, by name, when the
    # door is fixed.
    out += [("E-1", sp.Integer(2), (), None), ("E-2", sp.Integer(-1), (), None), ("E-3", u / (u + 1), (), None),
            ("E-4", 1 + u, (u,), [DirectPolyaEmitter()]), ("E-5", 1 + u, (u,), []),
            ("E-6", 1 + u, (u,), [SOSEmitter(), DirectPolyaEmitter()])]
    return out


def _api(only=None, ma: bool = True) -> dict:
    """Per API row: repr(ProofResult), each field, and the FULL list of kernel_rungs events (every rung, forced
    namespace), plus the facts the coverage row reads (emitter, verdict, refusals, event kinds, polynomial or not)."""
    from telperion import prove
    out = {}
    for rid, expr, syms, emitters in _api_goals():
        if (only is not None and rid not in only) or (not ma and rid.startswith("ma:")):
            continue
        r = prove.prove_goal(expr, syms, name="Goal", namespace=None, emitters=emitters)
        src = prove.kernel_rungs(expr, syms, name="goal", emitters=emitters)
        events = list(src(("TelperionK.goal",)))
        try:
            poly = bool(expr.is_polynomial(*syms)) if syms else bool(expr.is_polynomial())
        except Exception as exc:  # noqa: BLE001 - a fact for the coverage row, recorded as text
            poly = f"raised {type(exc).__name__}"
        out[rid] = {
            "result": repr(r),
            "events": repr(events),
            "facts": {"emitter": r.emitter, "verdict": r.verdict, "refusals": [list(x) for x in r.refusals],
                      "gate_errors": [list(x) for x in r.gate_errors], "nsyms": len(syms), "polynomial": poly,
                      "events": [[e.emitter, "emitted" if e.lean is not None else "refused" if e.refused else
                                  "stage_error" if e.stage_error else "other", e.refused] for e in events],
                      "override": emitters is not None},
        }
    return out


def _cli(only=None) -> dict:
    """Per text row: `prove <expr> --symbols <s> --json`: stdout, stderr and the exit code, with no env."""
    from telperion.cli import main
    out = {}
    saved = os.environ.pop(NO_ENV, None)
    try:
        for rid, e, s in text_rows():
            if only is not None and rid not in only:
                continue
            o, er = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er):
                rc = main(["prove", e, "--symbols", s, "--json"])
            out[rid] = {"stdout": o.getvalue(), "stderr": er.getvalue(), "exit": rc}
    finally:
        if saved is not None:
            os.environ[NO_ENV] = saved
    return out


_RAND = re.compile(r"[0-9a-f]{16}")


def _kernel(tmp: Path, only=None) -> dict:
    """Per kernel row: the pipeline's outcome on BatchWorld with the real kernel_rungs, rand replaced by <rand>. Each
    row has its own MonkeyPatch context, undone before the next, so no world's patches stack on another's."""
    import pytest

    from k4_world import BatchWorld
    from telperion import prove
    from telperion.kernel.pipeline import KernelPipeline, ProveUnit
    from telperion.kernel_vacuity import vacuity_outcome
    from telperion.parsing import parse_goal
    out = {}
    for rid, name, e, s in KERNEL_ROWS:
        if only is not None and rid not in only:
            continue
        d = tmp / rid
        d.mkdir(parents=True, exist_ok=True)
        with pytest.MonkeyPatch.context() as monkeypatch:
            monkeypatch.setenv("TELPERION_HOME", str(d / "home"))
            monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
            monkeypatch.delenv(NO_ENV, raising=False)
            w = BatchWorld(monkeypatch, d)
            expr, syms = parse_goal(e, s)
            o = KernelPipeline.prove(ProveUnit(name=name, expression=e, expr=expr, symbols=tuple(syms),
                                               namespace=None, rungs=prove.kernel_rungs(expr, tuple(syms), name=name)),
                                     trusted_env="/env", vacuity=vacuity_outcome)
        rands = set(w.goal_of)

        def norm(t, rands=rands):
            return _RAND.sub(lambda m: "<rand>" if m.group(0) in rands else m.group(0), str(t))
        f = o.final
        out[rid] = {
            "final": norm(None if f is None else [f.status.value, f.row, f.exit_code, f.emitter, f.stage, f.detail]),
            "attempts": norm([[a.status.value, a.row, a.emitter, a.stage] for a in o.attempts]),
            "refusals": norm([list(r) for r in o.refusals]),
            "validated": [[k, norm(t)] for k, t in w.validated],
            "name": name,
        }
    return out


def _discharge(only=None) -> dict:
    """D-1: discharge v1 with sympy objects (not the wire form), its response as `prove --json` would print it."""
    import sympy as sp

    from telperion import tactic
    u = sp.Symbol("u", nonnegative=True)
    out = {}
    for rid, expr, syms in (("D-1", (u - 1) ** 2, (u,)),):
        if only is not None and rid not in only:
            continue
        out[rid] = {"json": json.dumps(tactic.discharge(expr, syms))}
    return out


def _gate(leg: str, only=None) -> dict:
    """c2-5: `1 + u` on a ladder of one planted raising route, per stage; the ProofResult, its gate_errors, the
    triage verdict and kernel_rungs' events. BEFORE: a rung of main's shape; AFTER: a Route through routing.rung."""
    import pytest

    from telperion import prove
    from telperion.parsing import parse_goal
    expr, syms = parse_goal("1 + u", "u")
    syms = tuple(syms)
    planted_cls = ("r1c_o6_corpus", "PlantedEmitter")
    out = {}
    for gid in GATE_IDS:
        if only is not None and gid not in only:
            continue
        if leg == "before":
            if gid == "G-emit":
                def rung(t, s, n):
                    return prove._base_family(t, s, n), __getattr__("PlantedEmitter")()
            else:
                rung = _raiser("planted: applies" if gid == "G-applies" else "planted: build_family")
            rung.label = "PlantedEmitter"
        else:
            from telperion import routing
            base = routing.ROUTES[0].build_family
            route = routing.Route(
                kind="planted",
                applies=_raiser("planted: applies") if gid == "G-applies" else (lambda t, s: True),
                build_family=_raiser("planted: build_family") if gid == "G-build_family" else base,
                emitter_cls=planted_cls, domain="nonneg", tie_tactics="DirectPolyaEmitter")
            rung = routing.rung(route)
        with pytest.MonkeyPatch.context() as mp:
            mp.setattr(prove, "_DEFAULT_RUNGS", (rung,))
            r = prove.prove_goal(expr, syms, name="Goal", namespace=None)
            events = list(prove.kernel_rungs(expr, syms, name="goal")(("TelperionK.goal",)))
        out[gid] = {"result": repr(r), "gate_errors": repr(r.gate_errors), "verdict": r.verdict,
                    "events": repr(events)}
    return out


def run_all(parts=("api", "cli", "kernel", "discharge"), only=None, leg: str = "after", ma: bool = True) -> dict:
    """Every row of `parts` (optionally only the ids in `only`), timed in seconds of wall time. `leg` matters only to
    the "gate" part (how the raising route is planted)."""
    res: dict = {"timings": {}}
    for part in parts:
        t0 = time.perf_counter()
        if part == "discharge":
            res["discharge"] = _discharge(only)
        elif part == "gate":
            res["gate"] = _gate(leg, only)
        elif part == "api":
            res["api"] = _api(only, ma)
        elif part == "cli":
            res["cli"] = _cli(only)
        elif part == "kernel":
            res["kernel"] = _kernel(Path(tempfile.mkdtemp(prefix="r1c_o6_k_")), only)   # kept, as tmp_path is
        res["timings"][part] = round(time.perf_counter() - t0, 2)
    return res
