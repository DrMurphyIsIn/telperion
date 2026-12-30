"""K-4 K4-5: tactic contract version 2, `discharge(..., kernel=True)` (K4_5_NOTE v0.1 789b8622; bb's review 1eb17426:
Q-1 to Q-5, r-1 to r-4, t-1 to t-3, m-1 to m-5). On fakes (k4_world's BatchWorld), with no Lean and no mcp or anyio
import. The version-2 response is compared field by field with `cli.kernel_prove_json` of the same input (the
telperion.prove/4 object of `prove --kernel --json`), normalized for each run's own values as in K4-4b's m-1 test."""
from __future__ import annotations

import ast
import inspect
import json
import re
import signal
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest
import sympy as sp

from telperion import cli
from telperion import prove as prove_mod
from telperion import tactic
from telperion.kernel.pipeline import KernelPipeline, RungEvent

from k4_world import BatchWorld, gev
from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)

ROOT = Path(__file__).resolve().parents[1]
GOLDEN = json.loads((ROOT / "tests" / "fixtures" / "k0a_prove_golden.json").read_text(encoding="utf-8"))
V1_KEYS = ("proved", "verdict", "aux_lemma", "emitter", "over_all_reals", "counterexample", "hints", "detail",
           "certificate_emitted", "kernel_checked", "kernel_stage", "label", "refusals", "gate_errors")
V2_KEYS = V1_KEYS + ("version", "lean_block", "theorem", "kernel")


@pytest.fixture(autouse=True)
def _env(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    for v in ("TELPERION_KERNEL_LOCK_WAIT", "TELPERION_LEAN_PGID_FILE", "TELPERION_KERNEL_CACHE"):
        monkeypatch.delenv(v, raising=False)


@pytest.fixture
def world(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    w.extra = []                                         # rungs placed before the goal's own (the gate_error case)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [*w.extra, gev(name)]))
    return w


def norm(o):
    """Each run's own values aside: timings, the fresh TpK_<rand> names, and the digests of what holds them."""
    o = json.loads(json.dumps(o))
    o["kernel"].pop("timings", None)
    t = re.sub(r"TpK_[0-9a-f]{16}", "TpK_R", json.dumps(o))
    return json.loads(re.sub(r"\b[0-9a-f]{64}\b", "H64", re.sub(r"\b[0-9a-f]{32}\b", "H32", t)))


# ---------------------------------------------------------------- version 1 kept (sheet 5: byte-equal)
GOLD = {g["id"]: g for g in GOLDEN["goals"]}
#: K-0a's golden values that do not carry the goal's name (aux_lemma and detail do; K-0a T3 pins them through the CLI)
GOLD_KEYS = ("proved", "verdict", "emitter", "over_all_reals", "counterexample", "hints")


@pytest.mark.parametrize("gid", ["polya_rational", "false_u_minus_1", "not_polya_rational_tie"])
def test_kernel_false_is_v1_byte_for_byte(gid):
    g = GOLD[gid]
    a = tactic.discharge(g["expression"], g["symbols"])
    b = tactic.discharge(g["expression"], g["symbols"], kernel=False)
    assert json.dumps(a) == json.dumps(b) and tuple(a) == V1_KEYS
    assert {k: a[k] for k in GOLD_KEYS} == {k: g["discharge_v1"][k] for k in GOLD_KEYS}


def test_discharge_json_without_kernel_is_v1():
    req = {"target": "1 + u", "symbols": "u", "aux_name": "a"}
    a = tactic.discharge_json(json.dumps(req))
    assert a == tactic.discharge_json(json.dumps(dict(req, kernel=False))) and tuple(json.loads(a)) == V1_KEYS


@pytest.mark.parametrize("value", ["true", 1, None])
def test_discharge_json_kernel_must_be_a_boolean(value, world):
    with pytest.raises(ValueError):
        tactic.discharge_json(json.dumps({"target": "1 + u", "symbols": "u", "aux_name": "ga", "kernel": value}))
    assert world.builds == []


def test_discharge_json_kernel_true_runs_the_kernel(world):
    """bb t-1: "kernel": true reaches a kernel run."""
    r = json.loads(tactic.discharge_json(json.dumps({"target": "1 + u", "symbols": "u", "aux_name": "ga",
                                                     "kernel": True})))
    assert r["version"] == 3 and r["kernel_checked"] is True and world.builds          # R2-1a a-1: version 3


# ---------------------------------------------------------------- the map from prove/4 (version 3; note 1.2)
def _case(world, monkeypatch, case):
    """(target, the knobs) for one case; the world's knobs set for goal "ga"."""
    expr = "1 + u"
    if case == "not_tied":
        world.knobs["ga"] = {"build_rc": {(0, "tie"): 1}}
    elif case == "rejected":
        world.knobs["ga"] = {"build_rc": {(0, "cert"): 1}}
    elif case == "unclean":
        world.knobs["ga"] = {"closure_axioms": "propext,sorryAx"}
    elif case == "vacuous":
        world.knobs["ga"] = {"tele_false": "PROVED CLEAN"}
    elif case == "infra":
        monkeypatch.setenv("TELPERION_KERNEL_LOCK_WAIT", "abc")
    elif case == "refused":
        expr = "1 + ("
    elif case == "false_triage":
        expr = "u - 1"
        monkeypatch.setattr(prove_mod, "kernel_rungs", lambda e, s, name: world.source(
            name, [RungEvent(emitter="DirectPolyaEmitter", refused="CertificationError")]))
    elif case == "gate_error":                          # bb r-1: one rung fails in Telperion's own emit step
        world.extra = [RungEvent(emitter="SOSEmitter", stage_error=("emit", "LintError", "planted lint failure"))]
    return expr


CASES = {"checked": "KERNEL_CHECKED", "not_tied": "NOT_TIED", "rejected": "KERNEL_REJECTED",
         "unclean": "AXIOMS_UNCLEAN", "vacuous": "VACUOUS", "infra": "INFRA", "refused": "INPUT_REFUSED",
         "false_triage": "FALSE", "gate_error": "KERNEL_CHECKED"}


def _pair(world, monkeypatch, case):
    expr = _case(world, monkeypatch, case)
    from telperion.kernel_lock import cli_lock
    k = cli.kernel_prove_json(expr, "u", "ga", lock=cli_lock)          # the same door and lock policy (bb m-1)
    v = tactic.discharge(expr, "u", aux_name="ga", kernel=True)
    return k, v


@pytest.mark.parametrize("case", list(CASES))
def test_v2_maps_the_kernel_outcome(case, world, monkeypatch):
    k, v = _pair(world, monkeypatch, case)
    assert k["verdict"] == CASES[case]
    assert tuple(v) == V2_KEYS and v["version"] == 3 and "schema" not in v          # R2-1a a-1: version 3 (A-4)
    emitted = k["certificate_emitted"]
    assert v["proved"] is (k["verdict"] == "KERNEL_CHECKED") and v["certificate_emitted"] is emitted
    assert v["verdict"] == k["verdict"]                 # version 3: the status, never "PROVED" for an emitted cert
    assert v["kernel_checked"] is (k["verdict"] == "KERNEL_CHECKED")
    n, m = norm(v), norm(k)
    assert n["aux_lemma"] == (m["lean_block"] if k["verdict"] == "KERNEL_CHECKED" else None)
    assert v["over_all_reals"] is False
    for key in ("emitter", "counterexample", "hints", "detail", "kernel_stage", "label", "refusals", "gate_errors",
                "lean_block", "kernel"):
        assert n[key] == m[key], key
    if case == "gate_error":
        assert v["gate_errors"] and all(set(e) == {"rung", "stage", "detail"} for e in v["gate_errors"])
        assert "LintError" in v["gate_errors"][0]["detail"]
    else:
        assert v["gate_errors"] == []


def test_v2_invariant_over_all_cases(world, monkeypatch, tmp_path):
    """bb t-3: kernel_checked <=> label's status KERNEL_CHECKED <=> aux_lemma not null; aux_lemma, when not null, is
    lean_block."""
    seen = []
    for case in CASES:
        w = BatchWorld(monkeypatch, tmp_path / case)
        w.extra = []
        monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name, w=w: w.source(name, [*w.extra,
                                                                                               gev(name)]))
        monkeypatch.delenv("TELPERION_KERNEL_LOCK_WAIT", raising=False)
        expr = _case(w, monkeypatch, case)
        v = tactic.discharge(expr, "u", aux_name="ga", kernel=True)
        is_kc = v["label"].split(";")[0] == "KERNEL_CHECKED"
        assert v["kernel_checked"] is is_kc is (v["aux_lemma"] is not None), (case, v["label"])
        assert v["aux_lemma"] is None or v["aux_lemma"] == v["lean_block"], case
        assert (v["theorem"] is not None) is v["kernel_checked"], case                # K4-5b (bb t-a)
        seen.append(v["kernel_checked"])
    assert seen.count(True) == 2                        # checked, gate_error


@pytest.mark.parametrize("cache", ["off", "on"])
def test_v2_theorem_is_declared_in_aux_lemma(cache, world, monkeypatch, tmp_path):
    """bb r-2: the theorem the caller applies is named in the response and declared in aux_lemma; K4-5b (bb t-c): also
    with the build cache on, where the Cert module is TpK_<chash>_Cert."""
    if cache == "on":
        d = tmp_path / "cache"
        d.mkdir()
        d.chmod(0o700)
        monkeypatch.setenv("TELPERION_KERNEL_CACHE", str(d))
    v = tactic.discharge("1 + u", "u", aux_name="ga", kernel=True)
    assert v["kernel"]["cache"]["state"] == ("on" if cache == "on" else None)
    ns, last = v["theorem"].rsplit(".", 1)
    assert re.fullmatch(r"TpK_[0-9a-f]{16}", ns) and last == "main"
    assert f"namespace {ns}\ntheorem main : {ns}.stmt := by" in v["aux_lemma"]
    assert f"def stmt : Prop := {v['kernel']['statement_text']}" in v["aux_lemma"]


# ---------------------------------------------------------------- the lock, the parse step, the input form
HOLDER = """
import sys
from telperion import kernel_lock as KL
h = KL.try_take()
print("held" if h else "busy", flush=True)
sys.stdin.read()
"""


def _holder(tmp_path):
    p = tmp_path / "holder.py"
    p.write_text(textwrap.dedent(HOLDER), encoding="utf-8")
    h = subprocess.Popen([sys.executable, str(p)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                         env=child_env())
    assert h.stdout.readline().strip() == "held"
    return h


def test_v2_takes_the_lock_with_the_cli_wait(world, monkeypatch, tmp_path):
    h = _holder(tmp_path)
    monkeypatch.setenv("TELPERION_KERNEL_LOCK_WAIT", "1")
    try:
        v = tactic.discharge("1 + u", "u", aux_name="ga", kernel=True)
    finally:
        h.stdin.close()
        h.wait(timeout=10)
    assert v["verdict"] == "INFRA" and "waited 1 s" in v["detail"] and world.builds == []


def test_v2_refused_input_never_waits(world, monkeypatch, tmp_path):
    h = _holder(tmp_path)
    monkeypatch.setenv("TELPERION_KERNEL_LOCK_WAIT", "30")
    try:
        v = tactic.discharge("1 + (", "u", aux_name="ga", kernel=True)
    finally:
        h.stdin.close()
        h.wait(timeout=10)
    assert v["verdict"] == "INPUT_REFUSED" and world.builds == []


def test_v2_parses_with_parse_goal(world):
    """Rule S (K4-0c) refuses a non-literal exponent over 20 bits: prove's parse step, not safe_parse_expr."""
    big = "0**(u + 2**" + "30)"         # built at run time: test_k4_0c_bounds harvests string constants as controls
    v = tactic.discharge(big, "u", aux_name="ga", kernel=True)
    assert v["verdict"] == "INPUT_REFUSED" and v["proved"] is False and world.builds == []


@pytest.mark.parametrize("name", ["g a", "ga\nb"])
def test_v2_bad_aux_name_is_a_response(name, world):
    """K4-5b (bb t-b): a name the pipeline refuses is an INPUT_REFUSED response under kernel=True: no exception, no
    build."""
    v = tactic.discharge("1 + u", "u", aux_name=name, kernel=True)
    assert (v["verdict"], v["label"].split(";")[0], v["proved"], v["kernel_checked"]) == \
        ("INPUT_REFUSED", "INPUT_REFUSED", False, False) and world.builds == []


def test_v2_needs_the_wire_form(world):
    u = sp.Symbol("u", nonnegative=True)
    with pytest.raises(TypeError, match="wire form"):
        tactic.discharge(1 + u, (u,), aux_name="ga", kernel=True)
    assert world.builds == []


def test_v2_installs_no_signal_handler(world, monkeypatch):
    """bb t-2: a library call does not replace its host's handlers."""
    sigs = (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)
    before = {s: signal.getsignal(s) for s in sigs}
    inside = {}
    real = KernelPipeline.prove

    def spy(*a, **kw):
        inside.update({s: signal.getsignal(s) for s in sigs})
        return real(*a, **kw)
    monkeypatch.setattr(KernelPipeline, "prove", staticmethod(spy))
    v = tactic.discharge("1 + u", "u", aux_name="ga", kernel=True)
    assert v["kernel_checked"] is True and inside == before


def test_discharge_signature():
    p = inspect.signature(tactic.discharge).parameters["kernel"]
    assert p.kind is inspect.Parameter.KEYWORD_ONLY and p.default is False


def test_discharge_goal_static_has_no_kernel():
    """Section 2: the MCP tool discharge_goal does not gain kernel (one MCP door, prove_kernel); no mcp import."""
    tree = ast.parse((ROOT / "src" / "telperion" / "mcp_server.py").read_text(encoding="utf-8"))
    f = next(n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
             and n.name == "discharge_goal")
    assert "kernel" not in [a.arg for a in f.args.args + f.args.kwonlyargs]
    calls = [n for n in ast.walk(f) if isinstance(n, ast.Call) and getattr(n.func, "id", None) == "discharge"]
    assert calls and all("kernel" not in [kw.arg for kw in c.keywords] for c in calls)


V2_SENTENCES = (
    "`kernel_checked` is true if and only if `label`'s status (its text before the first \";\") is KERNEL_CHECKED, if "
    "and only if `aux_lemma` is not null; then `aux_lemma` equals `lean_block`.",
    "`kernel_checked: true` means the Lean kernel accepted this run's three modules (Stmt, Cert and Tie); `aux_lemma` "
    "is then a re-assembly of their text, NOT the checked bytes, which your own build checks again.",
    "Splice `aux_lemma` (after `import Mathlib`) and apply the theorem named by `theorem`, which states "
    "`kernel.statement_text`;",
    "Each gate_errors element is {rung, stage, detail}, as in telperion.prove/4:",          # R2-1a a-1
    "it waits up to TELPERION_KERNEL_LOCK_WAIT seconds (0 means one try), then INFRA.",
    "Limits: discharge installs no signal handler. A SIGTERM or SIGHUP with the host's default action ends the host, "
    "which frees the lock while the running Lean lives on, so a next run can start beside it; a Ctrl-C "
    "(KeyboardInterrupt) that lands inside a run's start window leaves that Lean running; and there is no deadline",
)


def test_tactic_docstring_states_v2():
    doc = " ".join(tactic.__doc__.split())
    for s in V2_SENTENCES:
        assert doc.count(s) == 1, s
    assert doc.count('`proved: true` and `verdict: "PROVED"` both mean that a certificate was emitted as Lean, not '
                     'that the Lean kernel has checked it.') == 1
