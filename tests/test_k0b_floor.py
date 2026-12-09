"""K-0b C7 [BC]: the toolchain floor in pinned_env (the user's choice (a), floor + named exceptions; bb's four M-C
conditions and the --island ruling, RULING_K0B_C7_C9 fdafbe44).

- pinned_env refuses a trusted env whose lean-toolchain is below TOOLCHAIN_FLOOR, unless allow_excepted is set AND
  excepted_for names an entry of the reviewed exceptions file (kernel_policy_exceptions.toml at the project root)
  whose toolchain is the env's lean-toolchain string exactly. The env is then marked: PinnedEnv.excepted.
- The name only SELECTS: an unknown name is refused (also on a floor-compliant env), a toolchain mismatch is
  refused, a compliant env with a valid name is accepted and NOT marked.
- The selector reaches the CLI only as `--island NAME` (project islands/NAME) on probe-negation, fingerprint,
  audit-closure and trusted-manifest: no default, no environment variable, no option for another file. The test
  fixture file goes in through the Python parameter (excepted_for=ExceptedFor(project, exceptions_path)).
- Every result made under an exception carries BELOW_FLOOR(excepted: <project>): the replay result, the probe and
  fingerprint JSON, the closure audit JSON and render, each command's status line, a checks record, and an island
  replay's REPLAY.md entry. Nothing under telperion/kernel/ sets allow_excepted."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from telperion import cli
from telperion.checks import lean_replay
from telperion.checks.lean_replay import ExceptedFor, pinned_env
from telperion.trust.policy import TOOLCHAIN_FLOOR, excepted_label

ROOT = Path(__file__).resolve().parents[1]
RC2 = "leanprover/lean4:v4.34.0-rc2"
V432 = "leanprover/lean4:v4.32.0"
V435 = "leanprover/lean4:v4.35.0"


def _env(tmp_path: Path, toolchain: str, name: str = "env") -> tuple[Path, Path]:
    """(env, elan_home): a fake pinned env at `toolchain`, its toolchain dir installed (a stub `lean`)."""
    elan = tmp_path / "elan"
    tdir = elan / "toolchains" / toolchain.replace("/", "--").replace(":", "---")
    (tdir / "bin").mkdir(parents=True, exist_ok=True)
    (tdir / "bin" / "lean").write_text("#!/bin/sh\n")
    (tdir / "bin" / "lean").chmod(0o755)
    (tdir / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    (tdir / "lib" / "lean" / "Init.olean").write_bytes(b"init")
    env = tmp_path / name
    ml = env / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    ml.mkdir(parents=True)
    (ml / "Mathlib.olean").write_bytes(b"ml")
    (env / "lean-toolchain").write_text(toolchain + "\n")
    return env, elan


def _fixture_file(tmp_path: Path, toolchain: str = V432, project: str = "tests/k0b-fixture-env") -> Path:
    f = tmp_path / "exceptions.toml"
    f.write_text(f'[[exception]]\nproject = "{project}"\ntoolchain = "{toolchain}"\nreason = "test fixture"\n')
    return f


# ---------------------------------------------------------------- pinned_env: the floor and each refusal (bb e)
def test_below_floor_without_the_flag_is_refused(tmp_path):
    env, elan = _env(tmp_path, V432)
    with pytest.raises(ValueError, match=f"trusted env toolchain {V432} below floor {TOOLCHAIN_FLOOR}"):
        pinned_env(env, elan)


def test_at_or_above_floor_is_accepted_unmarked(tmp_path):
    env, elan = _env(tmp_path, V435)
    assert pinned_env(env, elan).excepted is None


def test_excepted_entry_is_accepted_and_marked(tmp_path):
    env, elan = _env(tmp_path, V432)
    sel = ExceptedFor("tests/k0b-fixture-env", _fixture_file(tmp_path))
    p = pinned_env(env, elan, allow_excepted=True, excepted_for=sel)
    assert p.excepted == "tests/k0b-fixture-env" and p.toolchain == V432


def test_unknown_name_is_refused(tmp_path):
    for tc in (V432, V435):                                             # also on a floor-compliant env
        env, elan = _env(tmp_path / tc.rsplit(":", 1)[1], tc)
        with pytest.raises(ValueError, match="no entry for 'tests/nope'"):
            pinned_env(env, elan, allow_excepted=True, excepted_for=ExceptedFor("tests/nope", _fixture_file(tmp_path)))


def test_toolchain_mismatch_is_refused(tmp_path):
    env, elan = _env(tmp_path, RC2)
    sel = ExceptedFor("tests/k0b-fixture-env", _fixture_file(tmp_path, toolchain=V432))
    with pytest.raises(ValueError, match="names toolchain leanprover/lean4:v4.32.0, the env has "
                                         "leanprover/lean4:v4.34.0-rc2"):
        pinned_env(env, elan, allow_excepted=True, excepted_for=sel)


def test_the_flag_on_a_compliant_env_is_accepted_and_not_marked(tmp_path):
    env, elan = _env(tmp_path, V435)
    sel = ExceptedFor("tests/k0b-fixture-env", _fixture_file(tmp_path))
    assert pinned_env(env, elan, allow_excepted=True, excepted_for=sel).excepted is None


def test_a_selector_without_allow_excepted_is_refused(tmp_path):
    env, elan = _env(tmp_path, V432)
    with pytest.raises(ValueError, match="allow_excepted"):
        pinned_env(env, elan, excepted_for=ExceptedFor("tests/k0b-fixture-env", _fixture_file(tmp_path)))


def test_an_unparseable_toolchain_is_refused(tmp_path):
    env, elan = _env(tmp_path, "leanprover/lean4:nightly-2026-01-01")
    with pytest.raises(ValueError, match="cannot parse Lean toolchain"):
        pinned_env(env, elan)


def test_the_default_file_is_the_reviewed_one(tmp_path):
    env, elan = _env(tmp_path, RC2)
    assert lean_replay.EXCEPTIONS_FILE == ROOT / "kernel_policy_exceptions.toml"
    p = pinned_env(env, elan, allow_excepted=True, excepted_for=ExceptedFor("islands/weil"))
    assert p.excepted == "islands/weil"


def test_the_label():
    assert excepted_label("islands/weil") == "BELOW_FLOOR(excepted: islands/weil)"


# ---------------------------------------------------------------- the marked results
def _manifest(tmp_path, env, elan, sel=None):
    kw = {} if sel is None else {"allow_excepted": True, "excepted_for": sel}
    return lean_replay.build_trusted_manifest(env, tmp_path / "manifest.json", elan, **kw)


def test_run_replay_marks_its_result(tmp_path, monkeypatch):
    env, elan = _env(tmp_path, V432)
    sel = ExceptedFor("tests/k0b-fixture-env", _fixture_file(tmp_path))
    m = _manifest(tmp_path, env, elan, sel)
    monkeypatch.setattr(lean_replay, "run_lean", lambda *a, **k: (0, ""))
    r = lean_replay.run_replay(["Foo"], "", trusted_env=env, manifest=m, elan_home=elan, wrapper=[],
                               allow_excepted=True, excepted_for=sel)
    assert r.excepted == "tests/k0b-fixture-env"
    r = lean_replay.run_replay(["Foo"], "", trusted_env=env, manifest=m, elan_home=elan, wrapper=[])
    assert r.status == "ERROR" and "below floor" in r.detail and r.excepted is None


def test_probe_json_and_status_line_carry_the_label(tmp_path, monkeypatch, capsys):
    from telperion.checks import negation_probe
    from telperion.checks.negation_probe import ProbeResult
    seen = {}

    def run_probe(spec, project, **kw):
        seen.update(kw)
        return ProbeResult("PROBE_ONLY", "no counterexample", excepted=kw["excepted_for"].project)
    monkeypatch.setattr(negation_probe, "run_probe", run_probe)
    argv = ["probe-negation", "--project", str(tmp_path), "--module", "M", "--theorem", "M.t", "--island", "weil"]
    assert cli.main([*argv, "--json"]) == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["toolchain_status"] == "BELOW_FLOOR(excepted: islands/weil)"
    assert seen["allow_excepted"] is True and seen["excepted_for"] == ExceptedFor("islands/weil")
    assert cli.main(argv) == 0
    assert "PROBE_ONLY [BELOW_FLOOR(excepted: islands/weil)]" in capsys.readouterr().out


def test_unmarked_probe_json_has_no_key(capsys, monkeypatch, tmp_path):
    from telperion.checks import negation_probe
    from telperion.checks.negation_probe import ProbeResult
    seen = {}

    def run_probe(spec, project, **kw):
        seen.update(kw)
        return ProbeResult("PROBE_ONLY", "x")
    monkeypatch.setattr(negation_probe, "run_probe", run_probe)
    assert cli.main(["probe-negation", "--project", str(tmp_path), "--module", "M", "--theorem", "M.t",
                     "--json"]) == 0
    assert "toolchain_status" not in json.loads(capsys.readouterr().out)
    assert "allow_excepted" not in seen and "excepted_for" not in seen          # no flag: no default selector


def test_fingerprint_json_carries_the_label(tmp_path, monkeypatch, capsys):
    from telperion.checks import fingerprint
    fps = fingerprint.Fingerprints({"M.t": "a" * 64}, "b" * 64, [], [], "type", None, None)
    fps.excepted = "islands/weil"
    monkeypatch.setattr(fingerprint, "run_fingerprint", lambda *a, **kw: fps)
    assert cli.main(["fingerprint", "--project", str(tmp_path), "--import", "M", "--target", "M.t",
                     "--island", "weil", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["toolchain_status"] == "BELOW_FLOOR(excepted: islands/weil)"
    assert cli.main(["fingerprint", "--project", str(tmp_path), "--import", "M", "--target", "M.t",
                     "--island", "weil"]) == 0
    assert "BELOW_FLOOR(excepted: islands/weil)" in capsys.readouterr().out


def test_closure_audit_result_carries_the_label():
    from telperion.closure_audit import AuditResult
    res = AuditResult(verdict="PASS", lean_exit_code=0, excepted="islands/weil")
    assert json.loads(res.to_json())["toolchain_status"] == "BELOW_FLOOR(excepted: islands/weil)"
    assert "BELOW_FLOOR(excepted: islands/weil)" in res.render().splitlines()[0]
    plain = AuditResult(verdict="PASS", lean_exit_code=0)
    assert "toolchain_status" not in json.loads(plain.to_json()) and "BELOW_FLOOR" not in plain.render()


def test_trusted_manifest_cli_takes_the_selector(tmp_path, capsys):
    env, elan = _env(tmp_path, RC2)
    out = tmp_path / "m.json"
    assert cli.main(["trusted-manifest", "build", "--env", str(env), "--out", str(out)]) == 2
    assert "below floor" in capsys.readouterr().out


# ---------------------------------------------------------------- the CLI selector's terms (bb a, b)
@pytest.mark.parametrize("cmd", [["probe-negation"], ["fingerprint"], ["audit-closure"],
                                 ["trusted-manifest", "build"], ["trusted-manifest", "verify"]])
def test_island_flag_is_offered_with_no_exceptions_file_option(cmd, capsys):
    with pytest.raises(SystemExit):
        cli.main([*cmd, "--help"])
    import re
    help_text = " ".join(capsys.readouterr().out.split())
    options = set(re.findall(r"(?<![\w-])--[a-z][\w-]*", help_text))
    assert "--island NAME" in help_text and not [o for o in options if "except" in o]


def test_no_environment_variable_selects_an_exception(tmp_path, monkeypatch):
    for var in ("TELPERION_ISLAND", "TELPERION_EXCEPTED_FOR", "TELPERION_ALLOW_EXCEPTED"):
        monkeypatch.setenv(var, "weil")
    env, elan = _env(tmp_path, RC2)
    with pytest.raises(ValueError, match="below floor"):
        pinned_env(env, elan)
    src = (ROOT / "src/telperion/checks/lean_replay.py").read_text(encoding="utf-8")
    assert "environ" not in src.split("class ExceptedFor")[1].split("def pinned_env")[0]


def test_trust_kwargs_maps_the_flag_only_when_given():
    import argparse
    assert "allow_excepted" not in cli._trust_kwargs(argparse.Namespace(island=None))
    kw = cli._trust_kwargs(argparse.Namespace(island="weil"))
    assert kw["allow_excepted"] is True and kw["excepted_for"] == ExceptedFor("islands/weil")


def test_nothing_under_kernel_sets_allow_excepted():
    hits = [f for f in (ROOT / "src/telperion/kernel").rglob("*.py") if "allow_excepted" in f.read_text()]
    assert hits == []


# ---------------------------------------------------------------- records (bb d)
def test_a_below_floor_check_writes_no_new_record(tmp_path, capsys):
    """K-5 K5-3b (bb 79a5b046): RETIRED test_checks_record_carries_the_label. check-built takes no exceptions selector
    (kernel/pipeline.py: a below-floor env is refused and every theorem is ERROR(INFRA)), and a check JSON whose target
    is ERROR(INFRA) writes no record (Q-a). So no new record carries a below-floor label (D-K5-3 is the user's)."""
    from k5_check_fixtures import check_doc, check_record
    from test_missions_checks import _cli_campaign, _node
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, top=dict(replay_status="ERROR"), verdict="ERROR(INFRA)", passing=False)
    assert check_record(mroot, tmp_path, doc) == 2
    assert "ERROR(INFRA)" in capsys.readouterr().err and _node(mroot).checks is None


def test_a_toolchain_status_key_in_a_check_json_is_refused(tmp_path, capsys):
    """K5-3b (bb 79a5b046): replaces test_checks_record_carries_the_label's label route and
    test_checks_record_refuses_disagreeing_labels (two labels must agree): one JSON has no second label to compare,
    and a `toolchain_status` key is not one of telperion.check/1's keys: refused, no record."""
    from k5_check_fixtures import check_doc, check_record
    from test_missions_checks import _cli_campaign, _node
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, top=dict(toolchain_status="BELOW_FLOOR(excepted: islands/weil)"))
    assert check_record(mroot, tmp_path, doc) == 2
    assert "toolchain_status" in capsys.readouterr().err and _node(mroot).checks is None


def test_unmarked_checks_record_has_no_key(tmp_path):
    """K5-3b: moved as written, onto the check JSON."""
    from k5_check_fixtures import SIGNOFF, check_doc, check_record
    from test_missions_checks import _cli_campaign, _node
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0     # K-5 (C): a check-built record is signed
    assert _node(mroot).checks.toolchain_status == ""
    assert "toolchain_status" not in (mroot / "demo" / "nodes" / "Demo_ck.toml").read_text()


def test_an_old_below_floor_record_loads_saves_and_gates_as_before(tmp_path):
    """K5-3b (bb 79a5b046; D-K5-1 (a): records on disk are untouched): an OLD [checks] record carrying a below-floor
    status loads, saves byte for byte, and the gate reads it as before (it passes, and the node is granted)."""
    import dataclasses
    from telperion.missions.provenance import checks_problem
    from telperion.missions.schema import load_node, save_node
    from test_missions_checks import _art_sha, _grant, _grant_campaign, _rec, _with_checks
    root = _grant_campaign(tmp_path, created="2026-10-29")
    p = root / "nodes" / "Demo_ck.toml"
    old = dataclasses.replace(_rec(_art_sha(root, load_node(p))),
                              toolchain_status="BELOW_FLOOR(excepted: islands/weil)")
    _with_checks(root, old)
    before = p.read_bytes()
    assert 'toolchain_status = "BELOW_FLOOR(excepted: islands/weil)"' in before.decode()
    n = load_node(p)
    assert n.checks == old and n.checks.source == ""
    q = tmp_path / "again.toml"
    save_node(n, q)
    assert q.read_bytes() == before
    assert _grant(root).status == "proved"                         # the gate freezes the campaign first (fixture)
    assert checks_problem(root, load_node(p)) == ""
    assert load_node(p).checks.toolchain_status == "BELOW_FLOOR(excepted: islands/weil)"


def test_island_json_label_must_name_this_island():
    from telperion import islands
    from test_islands import THEOREMS, _fp_doc, _probe_doc
    isl = islands.Island.__new__(islands.Island)
    object.__setattr__(isl, "name", "demo")
    ok = islands._excepted_problems("the probe JSON", {"toolchain_status": "BELOW_FLOOR(excepted: islands/demo)"},
                                    isl)
    bad = islands._excepted_problems("the probe JSON", {"toolchain_status": "BELOW_FLOOR(excepted: islands/weil)"},
                                     isl)
    assert ok == [] and bad and "islands/demo" in bad[0]
    assert islands._excepted_problems("the probe JSON", _probe_doc(THEOREMS[0]), isl) == []
    assert islands._excepted_problems("the fingerprint JSON", _fp_doc(), isl) == []


def test_island_toolchain_status_for_replay_md():
    from telperion import islands
    mark = "BELOW_FLOOR(excepted: islands/weil)"
    assert islands._toolchain_status([{"toolchain_status": mark}, {"toolchain_status": mark}, None]) == mark
    assert islands._toolchain_status([{}, None]) is None


def test_island_replay_passes_the_flag_only_below_the_floor():
    from telperion import islands
    assert islands._island_flag("weil", RC2) == ["--island", "weil"]
    assert islands._island_flag("riemann-jensen", V435) == []


# ---------------------------------------------------------------- the rc2 test envs' exception (bb c, 4)
def test_rc2_tests_take_their_exception_from_the_fixture_not_the_shipped_file(tmp_path):
    from test_rc2_compile import RC2_EXC
    assert RC2_EXC["excepted_for"].exceptions_path == ROOT / "tests" / "fixtures" / "k0b_rc2_exceptions.toml"
    env, elan = _env(tmp_path, RC2)
    assert pinned_env(env, elan, **RC2_EXC).excepted == "tests/rc2-env"
    from telperion.trust.policy import parse_exceptions_text
    shipped = parse_exceptions_text(lean_replay.EXCEPTIONS_FILE.read_text(encoding="utf-8"), "shipped")
    assert "tests/rc2-env" not in shipped
    with pytest.raises(ValueError, match="no entry for 'tests/rc2-env'"):
        pinned_env(env, elan, allow_excepted=True, excepted_for=ExceptedFor("tests/rc2-env"))
