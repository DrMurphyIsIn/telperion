"""K-5 K5-4a: islands on check-built, the island table, V1elab, the pinned toolchain, and the split of a long theorem
list into bound composites (K5_4_NOTE v0.2 452c6312; D-K5-3, D-K5-4, D-K5-5; bb 202970ad z-1..z-5, a2a9c87b Z-1, Z-2).
No Lean.

The three-JSON island form is still accepted here (K5-4b refuses it and moves test_islands' tests). D-K5-5 was
decided on 12-09 with the K-5 block's x-1 rows: a theorem with no hypotheses PASSES an island
(tests/test_k5_dk55.py)."""
from __future__ import annotations

import dataclasses
import hashlib
import json
import tomllib
from pathlib import Path

import pytest
import yaml

import telperion.kernel_lock as KL
from telperion import islands
from telperion.checks import lean_replay
from telperion.kernel.check_json import CheckJsonRefused, read_check_json, to_check_json
from telperion.kernel.pipeline import CheckVerdict, KernelPipeline, TheoremVerdict
from telperion.trust import policy

import k3_corpus_v3 as kc
import test_k1_pipeline as T
import test_k5_1_check_built as K1
from test_k5_1_check_built import lock  # noqa: F401  (the kernel-lock stand-in fixture)
from k5_check_fixtures import BERN, FPRINT, REFL, SOSREF, entry, facts, register_readings
from test_islands import CHALLENGE_SHA, THEOREMS, _island, _log

ROOT = Path(__file__).resolve().parents[1]
#: Item (C), bb R-465: the words that identify the below-floor refusal, read by z1 order 1 (it IS that message)
#: and z1 order 2 (the not-pinned refusal is NOT that message), so the two cannot drift apart.
BELOW_FLOOR = "below-floor toolchain"


def PIN():
    """trust.policy.PINNED_TOOLCHAIN, read per test (so each test, not the collection, fails while it is absent)."""
    return policy.PINNED_TOOLCHAIN


# ---------------------------------------------------------------- Z-2: the pinned toolchain and its ties
def test_z2_tie_2_the_constant_is_the_lean_checks_workflows_toolchain_and_not_below_the_floor():
    job = yaml.safe_load((ROOT / ".github" / "workflows" / "lean-checks.yml").read_text(encoding="utf-8"))
    envs = [j.get("env", {}) for j in job["jobs"].values()]
    tcs = {e["LEAN_TOOLCHAIN"] for e in envs if "LEAN_TOOLCHAIN" in e}
    assert tcs == {PIN()} and not policy.below_floor(PIN())


def _pinned(monkeypatch, toolchain):
    env = lean_replay.PinnedEnv(root="/env", toolchain=toolchain, lean="/env/bin/lean", libdir="/env/lib/lean",
                                entries=())
    monkeypatch.setattr(lean_replay, "pinned_env", lambda *a, **k: env)

    def next_step(*a, **k):
        raise ValueError("SENTINEL: the set-up went past the toolchain tie")
    monkeypatch.setattr(lean_replay, "submission_paths", next_step)

    def no_lean(*a, **k):
        raise AssertionError("Lean was run")
    monkeypatch.setattr(lean_replay, "run_lean", no_lean)


def test_z2_tie_1_another_toolchain_is_refused_at_set_up_before_any_lean(monkeypatch):
    _pinned(monkeypatch, "leanprover/lean4:v4.36.0")
    r = lean_replay.run_replay("TpK", "cb", trusted_env=Path("/env"), pinned_toolchain=PIN())
    assert r.status == "ERROR" and r.detail.startswith("cannot set up the replay")
    assert "leanprover/lean4:v4.36.0" in r.detail and PIN() in r.detail and "SENTINEL" not in r.detail


def test_z2_tie_1_the_pinned_toolchain_passes_the_tie(monkeypatch):
    _pinned(monkeypatch, PIN())
    r = lean_replay.run_replay("TpK", "cb", trusted_env=Path("/env"), pinned_toolchain=PIN())
    assert "SENTINEL" in r.detail


def test_z2_tie_1_without_the_argument_run_replay_is_unchanged(monkeypatch):
    """Door B only: prove --kernel and the old commands do not pass it."""
    _pinned(monkeypatch, "leanprover/lean4:v4.36.0")
    assert "SENTINEL" in lean_replay.run_replay("TpK", "cb", trusted_env=Path("/env")).detail


def test_z2_check_built_passes_the_pinned_toolchain_to_every_replay(monkeypatch, lock):
    fake = T.Fake(T._good())
    rc, _out, _err = K1.run(monkeypatch, fake)
    assert rc in (0, 13) and fake.calls and all(kw.get("pinned_toolchain") == PIN() for _t, _c, kw in fake.calls)


# ---------------------------------------------------------------- Z-1: V1elab, recorded, not a gate
def test_z1_the_facts_and_the_json_carry_v1elab(monkeypatch, lock):
    f = facts()
    assert f["V1elab"] == kc.s3_of(BERN).V1elab
    rc, doc, _err = K1._doc(monkeypatch, T.Fake(T._good()))
    assert doc["theorems"]["TpK.t"]["V1elab"] in _V1_VALUES()


def _V1_VALUES():
    from telperion.checks.vacuity_sections import V1_ELAB_VALUES
    return set(V1_ELAB_VALUES.values()) | {"ERROR"}


def test_z1_v1elab_is_error_without_facts():
    from telperion.kernel.check_json import _vacuity_keys
    from telperion.door_b_vacuity import door_b_vacuity
    assert _vacuity_keys(None)["V1elab"] == "ERROR"
    assert door_b_vacuity(theorem="x", s3=None, tele=None)["V1elab"] == "ERROR"


def _doc_with(monkeypatch, **e):
    doc = K1._good_doc(monkeypatch)
    doc["theorems"]["TpK.t"].update(e)
    return doc


@pytest.mark.parametrize("value", ["PASS", "", "maybe"])
def test_z1_an_unregistered_v1elab_is_refused(monkeypatch, value):
    with pytest.raises(CheckJsonRefused):
        read_check_json(_doc_with(monkeypatch, V1elab=value))


def test_z1_every_registered_v1elab_value_is_read(monkeypatch):
    for v in sorted(_V1_VALUES()):
        read_check_json(_doc_with(monkeypatch, V1elab=v))


# ---------------------------------------------------------------- z-3: composites of at most 8, at most 32 (G7-5b)
@pytest.mark.parametrize("n,sizes", [(1, [1]), (4, [4]), (5, [4, 1]), (9, [4, 4, 1]), (32, [4] * 8)])   # G7-5c
def test_z3_composites_of_at_most_12(n, sizes):           # G7-5b: the bound is 8 now; the test keeps its name
    from telperion.kernel import pipeline as P
    names = [f"TpK.t{i}" for i in range(n)]
    chunks = P.composites(names)
    assert [len(c) for c in chunks] == sizes and [t for c in chunks for t in c] == names


def test_z3_more_than_48_is_refused(monkeypatch, lock):    # G7-5b: the run bound is 32 now; the test keeps its name
    with pytest.raises(ValueError, match="32"):
        KernelPipeline.check_built("TpK", [f"TpK.t{i}" for i in range(33)], project=Path("/p"))
    rc, out, err = K1.run(monkeypatch, T.Fake(T._good()), theorems=[f"TpK.t{i}" for i in range(33)])
    assert rc == 10 and out == "" and "32" in err and lock.taken == 0


def _cv(theorems, *, olean=T.OLEAN, closure=T.CLOSURE, env=T.ENV, status="OK", verdict="PROBE_ONLY"):
    return CheckVerdict("TpK", {t: TheoremVerdict(t, verdict, verdict == "WITNESSED", "d") for t in theorems}, status,
                        "detail", ["propext"], olean, closure, env)


def _split(monkeypatch, per_call):
    calls = []

    def composite(module, theorems, **kw):
        calls.append(list(theorems))
        return per_call(len(calls) - 1, theorems)
    monkeypatch.setattr(KernelPipeline, "_check_composite", staticmethod(composite))
    return calls


def test_z3_a_split_run_binds_its_composites(monkeypatch):
    calls = _split(monkeypatch, lambda i, ts: _cv(ts))
    names = [f"TpK.t{i}" for i in range(13)]
    cv = KernelPipeline.check_built("TpK", names, project=Path("/p"))
    assert [len(c) for c in calls] == [4, 4, 4, 1]           # G7-5c: 13 names split 4 + 4 + 4 + 1
    assert list(cv.theorems) == names and all(v.verdict == "PROBE_ONLY" for v in cv.theorems.values())
    assert (cv.olean_sha256, cv.trusted_env_sha256, cv.replay_status) == (T.OLEAN, T.ENV, "OK")


@pytest.mark.parametrize("which", ["olean", "closure", "env"])
def test_z3_one_differing_digest_makes_every_theorem_error_binding(monkeypatch, which):
    other = {"olean": dict(olean="a" * 64), "closure": dict(closure=[["X", "olean", "b" * 64]]),
             "env": dict(env="c" * 64)}[which]
    _split(monkeypatch, lambda i, ts: _cv(ts, **(other if i == 1 else {})))
    cv = KernelPipeline.check_built("TpK", [f"TpK.t{i}" for i in range(13)], project=Path("/p"))
    assert {v.verdict for v in cv.theorems.values()} == {"ERROR(binding)"}
    assert not any(v.passing for v in cv.theorems.values())


def test_z3_the_cli_holds_the_kernel_lock_once_for_a_split_run(monkeypatch, lock):
    _split(monkeypatch, lambda i, ts: _cv(ts))
    rc, _out, err = K1.run(monkeypatch, T.Fake(T._good()), theorems=[f"TpK.t{i}" for i in range(13)])
    assert rc in (11, 13), err
    assert (lock.taken, lock.released) == (1, 1)


# ---------------------------------------------------------------- the island table (D-K5-4, D-K5-5)
ISL_MODULE = "Challenge.Basic"


def _isl_entry(**over):
    """An island theorem: PROBE_ONLY (no witness), its declaration keyed (V1 PASS): open V4=PROBE_ONLY, V9.
    K5-4b (bb m-4): built by the shared helper, tests/k5_check_fixtures.island_entry."""
    from k5_check_fixtures import island_entry
    return island_entry(**over)


def _isl_doc(*, theorems=None, top=None, **over):
    """K5-4b (bb m-4): built by the shared helper, tests/k5_check_fixtures.island_doc."""
    from k5_check_fixtures import island_doc
    doc = island_doc(THEOREMS, module=ISL_MODULE, source_sha256=CHALLENGE_SHA, top=top, **over)
    if theorems is not None:
        doc["theorems"] = theorems
    return doc


def _evaluate(tmp_path, doc, log=None):
    from telperion.missions.judge import comparator_tag  # noqa: F401  (the island's tag rule)
    root = tmp_path / "repo"
    if not (root / "islands" / "demo").exists():
        _island(root, replay=None)
    isl = islands.load_island(root, "demo")
    pinned, _ = islands.pinned_nanoda_rev()
    return islands.evaluate_check_replay(isl, log_text=_log() if log is None else log, check_doc=doc,
                                         nanoda_rev=pinned, comparator_tag="v4.35.0",
                                         config_sha256=islands._config_sha256(root, "demo"))


def test_the_island_table_passes_probe_only_with_v4_and_v9_open(tmp_path):
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-2)
    v = _evaluate(tmp_path, _isl_doc())
    assert v.problems == () and set(v.checks) == set(THEOREMS)
    c = v.checks[THEOREMS[0]]
    assert (c.probe, c.fingerprint, c.examined_full, c.open_columns) == ("PROBE_ONLY", FPRINT, "1/1",
                                                                         ("V4=PROBE_ONLY", "V9=UNDECLARED"))
    assert c.V1elab == kc.s3_of(BERN).V1elab and c.label_v3.startswith("kernel-checked; open: V4=PROBE_ONLY")


def test_d_k5_4_v1_not_run_is_accepted(tmp_path):
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-2)
    vac = facts(decl=None, witnessed=False)
    assert vac["open_columns"] == ["V1=NOT_RUN", "V4=PROBE_ONLY", "V9=UNDECLARED"]
    assert _evaluate(tmp_path, _isl_doc(vac=vac)).problems == ()


def _synthetic(cols):
    lab = "kernel-checked; open: " + ", ".join(cols) + " | UNDECLARED | V2=NOT_APPLICABLE(no certificate)"
    return {**facts(witnessed=False), "label_v3": lab, "label_kind": "OPEN", "open_columns": list(cols)}


@pytest.mark.parametrize("over,needle", [
    (dict(vac=_synthetic(["V3FULL=inconclusive", "V4=PROBE_ONLY", "V9=UNDECLARED"])), "V3FULL=inconclusive"),
    (dict(vac=_synthetic(["V4=PROBE_ONLY", "V5=UNCHECKED[elab](V5 check did not finish: TIMEOUT)",
                          "V9=UNDECLARED"])), "V5=UNCHECKED"),
    (dict(vac=_synthetic(["F=UNSEARCHED", "V4=PROBE_ONLY", "V9=UNDECLARED"])), "F=UNSEARCHED"),
    (dict(vac=_synthetic(["V4=NOT_RUN", "V9=UNDECLARED"])), "V4=NOT_RUN"),
    (dict(vac=facts(SOSREF, witnessed=False)), "open_columns"),
    (dict(examined_full="ERROR(TELE FAILED)"), "examined_full"),
    (dict(vac=facts(decl=REFL, witnessed=False)), "VACUOUS"),
], ids=["V3FULL-inconclusive", "V5-unchecked", "F", "V4-not-run", "null-list", "error-form", "vacuous-label"])
def test_the_island_table_fails(tmp_path, over, needle):
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-2)
    v = _evaluate(tmp_path, _isl_doc(**over))
    assert v.problems and any(needle in p for p in v.problems), v.problems


@pytest.mark.parametrize("over,needle", [
    (dict(verdict="PROBE_ONLY", probe_verdict="WITNESSED"), "probe_verdict"),   # G7-S: no WITNESSED verdict here
    (dict(verdict="VACUOUS", probe_verdict="VACUOUS"), "VACUOUS"),
    (dict(verdict="ERROR(binding)", probe_verdict="WITNESSED"), "ERROR(binding)"),
], ids=["verdict-not-probe", "vacuous", "error-binding"])
def test_the_island_table_takes_only_passing_probes(tmp_path, over, needle):
    v = _evaluate(tmp_path, _isl_doc(**over))
    assert v.problems and any(needle in p for p in v.problems), v.problems


@pytest.mark.parametrize("change,needle", [
    (dict(top=dict(module="Solution.Basic")), "module"),
    (dict(top=dict(source_sha256="ee" * 32)), "source_sha256"),
    (dict(theorems={THEOREMS[0]: None}), THEOREMS[1]),
    (dict(theorems={**{t: None for t in THEOREMS}, "Demo.Challenge.other": None}), "Demo.Challenge.other"),
    (dict(top=dict(isolated=False)), "isolated"),
], ids=["module", "source", "missing-theorem", "extra-theorem", "not-isolated"])
def test_the_check_json_must_be_of_the_island(tmp_path, change, needle):
    if "theorems" in change:
        change = dict(theorems={t: _isl_entry() for t in change["theorems"]})
    v = _evaluate(tmp_path, _isl_doc(**change))
    assert v.problems and any(needle in p for p in v.problems), v.problems


def test_the_comparator_log_rules_still_apply(tmp_path):
    v = _evaluate(tmp_path, _isl_doc(), log=_log(rc=1))
    assert any("exit" in p for p in v.problems), v.problems


# ---------------------------------------------------------------- record-replay --check-json
def _ext(tmp_path, doc, log=None) -> dict:
    ext = tmp_path / "ext"
    ext.mkdir(exist_ok=True)
    (ext / "comparator.out").write_text(_log() if log is None else log)
    (ext / "check.json").write_text(json.dumps(doc) + "\n")
    return {"log": ext / "comparator.out", "check_json": ext / "check.json"}


def _record(tmp_path, doc=None, *, tag="v4.35.0", **island_kw):
    root = tmp_path / "repo"
    if not (root / "islands" / "demo").exists():
        _island(root, replay=None, **island_kw)
    return root, islands.record_replay(root, "demo", date="2026-12-08", comparator_tag=tag,
                                       **_ext(tmp_path, _isl_doc() if doc is None else doc))


def test_record_replay_check_json_pass_archives_and_verifies(tmp_path):
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-1)
    root, res = _record(tmp_path)
    assert res.verdict == "pass", res.problems
    assert islands.island_problems(root, "demo") == [] and islands.status(root, "demo") == "verified"
    rd = root / "islands" / "demo" / "replay"
    raw = (tmp_path / "ext" / "check.json").read_bytes()
    assert sorted(p.name for p in rd.iterdir()) == ["check.json", "comparator.log.xz"]
    assert (rd / "check.json").read_bytes() == raw
    doc = tomllib.loads((root / "islands" / "demo" / "island.toml").read_text())
    rep = doc["replay"]
    assert rep["source"] == "check-built" and rep["check_sha256"] == hashlib.sha256(raw).hexdigest()
    assert "probe_sha256" not in rep and "fingerprint_sha256" not in rep
    c = rep["checks"][THEOREMS[0]]
    assert (c["probe"], c["examined_full"], c["open_columns"]) == ("PROBE_ONLY", "1/1", ["V4=PROBE_ONLY",
                                                                                     "V9=UNDECLARED"])
    assert c["V1elab"] == kc.s3_of(BERN).V1elab and c["label_v3"].startswith("kernel-checked; open:")


def test_record_replay_check_json_fail_writes_no_replay(tmp_path):
    # B-1 (bb F-1): readings registered, so the replay's own failure (the label) is what fails it; with no reading
    # the reading problem alone would refuse the recording instead
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")
    root, res = _record(tmp_path, _isl_doc(vac=_synthetic(["V3FULL=inconclusive", "V4=PROBE_ONLY",
                                                           "V9=UNDECLARED"])))
    assert res.verdict == "fail" and islands.load_island(root, "demo").replay is None
    assert not (root / "islands" / "demo" / "replay").exists()


def test_a_tampered_archived_check_json_is_seen_by_the_check(tmp_path):
    register_readings(_island(tmp_path / "repo", replay=None), {t: islands.INNER_NOTHING for t in THEOREMS},
                      reader="test-reader", name="demo")                      # G7-8f (bb p-1)
    root, res = _record(tmp_path)
    assert res.verdict == "pass"
    p = root / "islands" / "demo" / "replay" / "check.json"
    p.write_bytes(p.read_bytes().replace(b"PROBE_ONLY", b"WITNESSED", 1))
    assert any("check.json" in q for q in islands.island_problems(root, "demo"))


def _nothing_written(root):
    d = root / "islands" / "demo"
    assert islands.load_island(root, "demo").replay is None and not (d / "replay").exists()
    assert not (d / "REPLAY.md").exists() or "2026-12-08" not in (d / "REPLAY.md").read_text()


def test_z1_order_1_a_below_floor_island_is_refused_before_judging(tmp_path):
    """D-K5-3: no new record from a below-floor toolchain; its own message, first."""
    with pytest.raises(islands.IslandError, match=BELOW_FLOOR):
        _record(tmp_path, toolchain="leanprover/lean4:v4.34.0-rc2", tag="v4.34.0-rc2")
    _nothing_written(tmp_path / "repo")


def test_z1_order_2_an_island_not_on_the_pinned_toolchain_is_refused_before_judging(tmp_path):
    with pytest.raises(islands.IslandError) as exc:
        _record(tmp_path, toolchain="leanprover/lean4:v4.36.0", tag="v4.36.0")
    assert "leanprover/lean4:v4.36.0" in str(exc.value) and PIN() in str(exc.value)
    assert BELOW_FLOOR not in str(exc.value)
    _nothing_written(tmp_path / "repo")


def test_the_check_json_with_a_three_json_input_is_refused(tmp_path):
    root = tmp_path / "repo"
    _island(root, replay=None)
    ext = _ext(tmp_path, _isl_doc())
    (tmp_path / "ext" / "p.json").write_text("{}\n")
    with pytest.raises(islands.IslandError, match="--check-json"):
        islands.record_replay(root, "demo", date="2026-12-08", comparator_tag="v4.35.0",
                              probe_jsons=[tmp_path / "ext" / "p.json"], **ext)
    _nothing_written(root)


def test_the_cli_takes_check_json(tmp_path):
    from telperion import cli
    root = tmp_path / "repo"
    _island(root, replay=None)
    register_readings(root, {t: islands.INNER_NOTHING for t in THEOREMS}, reader="test-reader",
                      name="demo")                                            # G7-8f (bb p-1)
    ext = _ext(tmp_path, _isl_doc())
    rc = cli.main(["island", "record-replay", "demo", "--log", str(ext["log"]), "--check-json",
                   str(ext["check_json"]), "--date", "2026-12-08", "--comparator-tag", "v4.35.0", "--root", str(root)])
    assert rc == 0 and islands.status(root, "demo") == "verified"


# ---------------------------------------------------------------- records on disk untouched (c-2's pattern)
def test_an_old_island_record_loads_dumps_byte_for_byte_and_verifies(tmp_path):
    """K5-4b: the old form no longer writes a record, so the old-form [replay] is the fixture's (archived evidence
    included), written once through the writer as record-replay wrote it before K-5."""
    root = tmp_path / "repo"
    _island(root)
    p = root / "islands" / "demo" / "island.toml"
    p.write_text(islands._dumps_island(islands.load_island(root, "demo"), islands.load_island(root, "demo").replay))
    isl = islands.load_island(root, "demo")
    assert isl.replay.source == "" and islands._dumps_island(isl, isl.replay) == p.read_text()
    assert islands.island_problems(root, "demo") == []


def test_the_real_islands_records_are_untouched():
    for name in ("riemann-jensen", "zeta-zeros-v2"):
        isl = islands.load_island(ROOT, name)
        text = (ROOT / "islands" / name / "island.toml").read_text()
        assert isl.replay is not None and isl.replay.source == "" and islands._dumps_island(isl, isl.replay) == text
