"""Track B, B-2c2 (sheet v0.4a; RED expectation v0.2 with addendum 1): P12, `mission freeze --fingerprints`, routed.

- missions/process.compute_statement_fingerprints takes a required input_kind, read once by kind_of. FOREIGN (the
  CLI's only kind, entry 109): --olean-dir is refused (Q-6); _project_imports_built is skipped (q-b); per node, the
  statement and the whole local closure of its imports are copied into a private dir under a random module name
  (w-1, copy_closure), built by build_foreign, and the declaration ranges read in the door (_foreign_ranges, form 1);
  checks' fingerprint then replays that build, given as data (Prebuilt), with the project's own .lake/build never on
  its path.
- checks/fingerprint.run_statement_fingerprint and run_fingerprint_on_text take a required input_kind: OWN is
  today's path; FOREIGN requires a Prebuilt; OWN with one is refused. run_fingerprint is unchanged (r-2).
- The layer rule holds: checks imports nothing of missions (r-1).

Every row runs on fakes and starts nothing (a spawn seam fails the row). The Linux row is H-5 in
tests/test_tb3_controls.py; the real tie rows are in tests/test_statement_tie_lean.py.
"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import inspect
import json
import os
import re
import subprocess
from pathlib import Path

import pytest

from telperion import confine as C
from telperion.checks import fingerprint as FPM
from telperion.missions import foreign_build as FB
from telperion.missions import process as P
from telperion.missions.registry import load_campaign
from telperion.missions.schema import MissionManifest, Node, save_manifest, save_node
from telperion.missions.statements import statement_path, write_statement

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
PINNED = "leanprover/lean4:v4.35.0"
K = C.InputKind
FP_ENV = "e" * 64
FP = "f" * 64
OLEAN_DIR_SENTENCE = "--olean-dir is refused for a foreign campaign: its modules are built from source"
NEEDS_PREBUILT = "a foreign statement is built in the door; this takes its build only as prebuilt"
OWN_PREBUILT = "prebuilt is for a foreign statement"
F_MAC = "freeze refused: ConfineRefused: F-MAC: " + C.REFUSAL["F-MAC"]


class SpawnReached(BaseException):
    """BaseException, so no `except Exception` in src can swallow it."""


class Stop(BaseException):
    """A fake's way to end a run at the step a row reads."""


def _boom(*a, **k):
    raise SpawnReached(f"a spawn seam was reached: {a[:1]!r}")


@pytest.fixture
def no_spawn(monkeypatch):
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)


class FakeBackend:
    """Records each Plan; `on_run(plan)` may write the run's outputs into its scratch."""

    def __init__(self):
        self.plans = []
        self.on_run = None

    def self_check(self, *, toolchain, elaborate_mb):
        return []

    def run(self, plan):
        self.plans.append(plan)
        if self.on_run is not None:
            self.on_run(plan)
        return C.ConfinedResult(exit=0, stdout="", stderr="", ended_by=None, no_survivor=True)


@pytest.fixture
def linux_fake(monkeypatch):
    fake = FakeBackend()
    monkeypatch.setattr(C.platform, "system", lambda: "Linux")
    monkeypatch.setattr(C, "_backend_for", lambda system: fake)
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)
    return fake


def _tc_dir(elan: Path) -> Path:
    return elan / "toolchains" / PINNED.replace("/", "--").replace(":", "---")


def pin_env(lean_dir: Path, tmp: Path, monkeypatch) -> Path:
    """Make `lean_dir` a pinned env (as tests/test_tb2b_missions.py's): its lean-toolchain, a manifest with no
    package, and a tmp elan holding the toolchain."""
    lean_dir.mkdir(parents=True, exist_ok=True)
    (lean_dir / "lean-toolchain").write_text(PINNED + "\n", encoding="utf-8")
    (lean_dir / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages",
                                                             "packages": []}), encoding="utf-8")
    tc = _tc_dir(tmp / "elan")
    (tc / "bin").mkdir(parents=True, exist_ok=True)
    (tc / "lib" / "lean").mkdir(parents=True, exist_ok=True)
    lean = tc / "bin" / "lean"
    lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    lean.chmod(0o755)
    monkeypatch.setenv("ELAN_HOME", str(tmp / "elan"))
    monkeypatch.delenv("TELPERION_LEAN_ENV", raising=False)
    return lean_dir


def _campaign(root: Path, bodies: dict, monkeypatch, tmp: Path, modules=None) -> Path:
    """A campaign at `root`: one draft node per `bodies` entry (name -> statement text), the project `<root>/lean`
    a pinned env, and `modules` (relative path -> text) written under it."""
    manifest = MissionManifest(name="Demo.goal", title="Demo Campaign", description="synthetic",
                               goal_node=next(iter(bodies)), environment_toolchain=PINNED,
                               environment_mathlib_rev="v4.35.0", sources=())
    (root / "nodes").mkdir(parents=True, exist_ok=True)
    save_manifest(manifest, root / "mission.toml")
    for name, body in bodies.items():
        node = Node(name=name, title=f"title of {name}", kind="lemma", status="draft", depends_on=(),
                    statement_module=f"Statements.{name}")
        save_node(node, root / "nodes" / f"{name}.toml")
        write_statement(root, node, body, manifest)
    for rel, text in (modules or {}).items():
        p = root / "lean" / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    pin_env(root / "lean", tmp, monkeypatch)
    return root


def _targets(root: Path) -> dict:
    """target -> (line, 0), as the statement files declare them."""
    from telperion.missions.judge import _guard_anchors
    out = {}
    for slug, node in load_campaign(root).nodes.items():
        target, _mode, line = P.statement_target_details(_guard_anchors(), statement_path(root, node).read_text(),
                                                         slug)
        out[target] = (line, 0)
    return out


def _honest(target, mode):
    return {"theorem": [target], "propdef": []} if mode == "type" else {"theorem": [], "propdef": [target]}


class Foreign:
    """The FOREIGN harness: build_foreign faked (it records lean_dir's files and writes the module's olean), the door's
    backend faked (the Ranges run writes its ranges), and a fake fingerprint_text that records what it is given."""

    def __init__(self, root: Path, monkeypatch, linux_fake, env_digest=FP_ENV, build=True):
        self.root, self.builds, self.calls, self.scripts = root, [], [], []
        self.env_digest = env_digest
        targets = _targets(root)
        if build:
            def build_foreign(lean_dir, module, *, env_dir, build_dir):
                lean_dir, build_dir = Path(lean_dir), Path(build_dir)
                files = {p.relative_to(lean_dir).as_posix(): p.read_bytes()
                         for p in sorted(lean_dir.rglob("*")) if p.is_file()}
                self.builds.append({"lean_dir": lean_dir, "module": module, "env_dir": Path(env_dir),
                                    "build_dir": build_dir, "files": files})
                build_dir.mkdir(mode=0o700, parents=True)
                (build_dir / (module + ".olean")).write_bytes(b"OLEAN-" + module.encode())
                (build_dir / (module + ".ilean")).write_bytes(b"ILEAN")
                return [module]
            monkeypatch.setattr(FB, "build_foreign", build_foreign)

        def on_run(plan):
            script = Path(plan.argv[-1]).read_text(encoding="utf-8")
            self.scripts.append(script)                       # read during the run: its scratch goes after it
            nonce = re.search(r"FP-RANGES-DONE (\w+)", script).group(1)
            lines = [f"FP-RANGE {nonce} {ln} {col} {t}" for t, (ln, col) in targets.items()]
            Path(plan.stdout_to).write_text("\n".join([*lines, f"FP-RANGES-DONE {nonce}", ""]), encoding="utf-8")
        linux_fake.on_run = on_run
        self.backend = linux_fake

    def fingerprint_text(self, project, text, target, *, mode, **kw):
        self.calls.append({"project": project, "text": text, "target": target, "mode": mode, **kw})
        out = FPM.Fingerprints({target: FP}, mode=mode, trusted_env_sha256=self.env_digest,
                               declared=_honest(target, mode))
        pre = kw.get("prebuilt")
        out.ranges = dict(pre.ranges) if pre is not None else _targets(self.root)
        return out

    def run(self, **kw):
        kw.setdefault("trusted_env", self.root / "lean")
        return P.compute_statement_fingerprints(self.root, input_kind=K.FOREIGN,
                                                fingerprint_text=self.fingerprint_text, **kw)


def _listing(d: Path):
    return sorted((p.relative_to(d).as_posix(), p.read_bytes()) for p in d.rglob("*") if p.is_file())


BODY_RE = re.compile(r"^TelperionFpBody_[0-9a-f]{16}$")


# ------------------------------------------------------------------------------------------------------ K. the kind
def _k1_calls(root: Path):
    fake = Foreign.fingerprint_text.__get__(types_ns(root))
    return {
        "compute_statement_fingerprints": lambda **k: P.compute_statement_fingerprints(root, fingerprint_text=fake,
                                                                                         **k),
        "run_statement_fingerprint": lambda **k: FPM.run_statement_fingerprint(root / "lean",
                                                                               "theorem t : True := trivial\n", "t",
                                                                               mode="type", **k),
        "run_fingerprint_on_text": lambda **k: FPM.run_fingerprint_on_text(root / "lean",
                                                                           "theorem t : True := trivial\n", "t", **k),
    }


def types_ns(root):
    import types
    return types.SimpleNamespace(root=root, calls=[], env_digest=FP_ENV)


@pytest.mark.parametrize("fn", ["compute_statement_fingerprints", "run_statement_fingerprint",
                                "run_fingerprint_on_text"])
def test_K1_input_kind_is_required_and_a_str_is_refused(fn, tmp_path, monkeypatch, no_spawn):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    call = _k1_calls(root)[fn]
    with pytest.raises(TypeError, match="input_kind"):
        call(trusted_env=root / "lean")
    with pytest.raises(TypeError, match="InputKind"):
        call(trusted_env=root / "lean", input_kind="foreign")


def _cli_calls():
    out = []
    for n in ast.walk(ast.parse((SRC / "cli.py").read_text(encoding="utf-8"))):
        if isinstance(n, ast.Call) and getattr(n.func, "id", getattr(n.func, "attr", "")) == \
                "compute_statement_fingerprints":
            out.append(next((ast.unparse(k.value) for k in n.keywords if k.arg == "input_kind"), None))
    return out


def test_K2_the_cli_passes_foreign_and_only_that():
    """One call, in _statement_fingerprints_for, which serves freeze, freeze --add and unfreeze --fingerprints."""
    assert _cli_calls() == ["InputKind.FOREIGN"]


def test_K3_the_kind_reaches_fingerprint_text_with_a_prebuilt_only_under_foreign(tmp_path, monkeypatch,
                                                                                   linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    f = Foreign(root, monkeypatch, linux_fake)
    P.compute_statement_fingerprints(root, input_kind=K.OWN, fingerprint_text=f.fingerprint_text)
    (own,) = f.calls
    assert own["input_kind"] is K.OWN and own.get("prebuilt") is None
    f.calls.clear()
    f.run()
    (foreign,) = f.calls
    assert foreign["input_kind"] is K.FOREIGN and isinstance(foreign["prebuilt"], FPM.Prebuilt)


def test_K4_own_keeps_todays_path(tmp_path, monkeypatch, no_spawn):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    seen = []
    real_built = P._project_imports_built

    def built(*a, **k):
        seen.append("imports_built")
        return real_built(*a, **k)

    def compile_body(body, module, cdir, *a, **k):
        seen.append("compile")
        (Path(cdir) / "build").mkdir(parents=True, exist_ok=True)
        olean = Path(cdir) / "build" / (module + ".olean")
        olean.write_bytes(b"OLEAN")
        return olean

    def ranges(*a, **k):
        seen.append("ranges")
        raise Stop("ranges")

    def never(name):
        def f(*a, **k):
            seen.append(name)
            raise SpawnReached(name)
        return f
    monkeypatch.setattr(P, "_project_imports_built", built)
    monkeypatch.setattr(FPM, "_compile_body", compile_body)
    monkeypatch.setattr(FPM, "_read_decl_ranges", ranges)
    for name in ("copy_closure", "build_foreign"):
        monkeypatch.setattr(FB, name, never(name), raising=False)
    monkeypatch.setattr(C, "run_confined", never("run_confined"))
    with pytest.raises(Stop):
        P.compute_statement_fingerprints(root, input_kind=K.OWN, trusted_env=root / "lean")
    assert seen == ["imports_built", "compile", "ranges"], seen


def test_K5_checks_refuses_foreign_without_prebuilt_and_own_with_it(tmp_path, monkeypatch, no_spawn):
    env = pin_env(tmp_path / "env", tmp_path, monkeypatch)
    text = "theorem t : True := trivial\n"
    with pytest.raises(ValueError, match=re.escape(NEEDS_PREBUILT)):
        FPM.run_statement_fingerprint(env, text, "t", mode="type", input_kind=K.FOREIGN, trusted_env=env)
    pre = FPM.Prebuilt(build_dir=tmp_path / "b", module="TelperionFpBody_" + "0" * 16, ranges={}, olean_sha256="0" * 64,
                       env_root=env)
    with pytest.raises(ValueError, match=re.escape(OWN_PREBUILT)):
        FPM.run_statement_fingerprint(env, text, "t", mode="type", input_kind=K.OWN, prebuilt=pre, trusted_env=env)


# -------------------------------------------------------------------------------------------------- F. FOREIGN
def test_F1_the_whole_local_closure_is_copied_under_the_random_name(tmp_path, monkeypatch, linux_fake):
    """w-1: statement -> A -> B, all under <root>/lean; the private dir holds exactly those three."""
    mods = {"Statements/A.lean": "import Statements.B\ndef a : Nat := 0\n", "Statements/B.lean": "def b : Nat := 0\n"}
    root = _campaign(tmp_path / "demo", {"Node_A": "import Statements.A\n\ntheorem thm_Node_A : 0 = 0"},
                     monkeypatch, tmp_path, modules=mods)
    before = _listing(root)
    f = Foreign(root, monkeypatch, linux_fake)
    f.run()
    (b,) = f.builds
    assert BODY_RE.match(b["module"]), b["module"]
    text = statement_path(root, load_campaign(root).nodes["Node_A"]).read_bytes()
    assert b["files"] == {b["module"] + ".lean": text,
                          "Statements/A.lean": mods["Statements/A.lean"].encode(),
                          "Statements/B.lean": mods["Statements/B.lean"].encode()}
    assert _listing(root) == before


def test_F2_each_node_gets_its_own_random_module_name(tmp_path, monkeypatch, linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0",
                                         "Node_B": "theorem thm_Node_B : 1 = 1"}, monkeypatch, tmp_path)
    f = Foreign(root, monkeypatch, linux_fake)
    f.run()
    names = [b["module"] for b in f.builds]
    assert len(names) == 2 and all(BODY_RE.match(n) for n in names) and names[0] != names[1], names


def _prebuilt_run(tmp_path, monkeypatch, *, env_root=None, with_lake_build=True):
    """checks' run_statement_fingerprint with a Prebuilt, the replay faked to record its keywords and stop."""
    env = pin_env(tmp_path / "env", tmp_path, monkeypatch)
    if with_lake_build:
        (env / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
    build = tmp_path / "cdir" / "build"
    build.mkdir(parents=True)
    module = "TelperionFpBody_" + "ab" * 8
    (build / (module + ".olean")).write_bytes(b"OLEAN")
    pre = FPM.Prebuilt(build_dir=build, module=module, ranges={"t": (1, 0)},
                       olean_sha256=hashlib.sha256(b"OLEAN").hexdigest(),
                       env_root=Path(env_root) if env_root is not None else Path(os.path.realpath(env)))
    seen = {}

    def replay(imports, callback, **kw):
        seen.update(kw, imports=list(imports))
        raise Stop("replay")

    def never(name):
        def f(*a, **k):
            raise SpawnReached(name)
        return f
    monkeypatch.setattr(FPM.lean_replay, "run_replay", replay)
    for name in ("_compile_body", "_read_decl_ranges", "run_lean"):
        monkeypatch.setattr(FPM, name, never(name))
    call = lambda: FPM.run_statement_fingerprint(env, "theorem t : True := trivial\n", "t", mode="type",  # noqa
                                                 input_kind=K.FOREIGN, prebuilt=pre, trusted_env=env)
    return call, seen, pre


def test_F3_with_prebuilt_checks_compiles_nothing(tmp_path, monkeypatch, no_spawn):
    call, seen, _pre = _prebuilt_run(tmp_path, monkeypatch)
    with pytest.raises(Stop):
        call()
    assert seen, "the replay was reached"


def test_F4_the_ranges_are_read_in_the_door_by_form_1(tmp_path, monkeypatch, linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    f = Foreign(root, monkeypatch, linux_fake)
    f.run()
    (plan,) = linux_fake.plans
    (b,) = f.builds
    assert plan.stdout_to is not None and plan.stdout_to.parent == plan.scratch
    assert any(r.path == b["build_dir"].resolve() for r in plan.roots.system), plan.roots
    (script,) = f.scripts
    nonce = re.search(r"FP-RANGES-DONE (\w+)", script).group(1)
    olean = b["build_dir"].resolve() / (b["module"] + ".olean")
    assert script == FPM._RANGES_SCRIPT.replace("__NONCE__", nonce).replace(
        "__OLEAN__", FPM.lean_string_literal(str(olean)))
    (call,) = f.calls
    assert call["prebuilt"].ranges == _targets(root)
    assert call["prebuilt"].olean_sha256 == hashlib.sha256(b"OLEAN-" + b["module"].encode()).hexdigest()


def test_F5_the_replay_sees_the_build_dir_only(tmp_path, monkeypatch, no_spawn):
    call, seen, pre = _prebuilt_run(tmp_path, monkeypatch)
    with pytest.raises(Stop):
        call()
    assert seen["untrusted_paths"] == [os.path.realpath(pre.build_dir)], seen["untrusted_paths"]
    assert seen["imports"] == [pre.module]


def test_F6_a_ranges_sha_that_is_not_the_replayed_oleans_is_refused(tmp_path, monkeypatch, no_spawn):
    import types
    call, _seen, pre = _prebuilt_run(tmp_path, monkeypatch)
    res = types.SimpleNamespace(status="OK", olean_closure=[[pre.module, "olean", "0" * 64]])
    monkeypatch.setattr(FPM.lean_replay, "run_replay", lambda imports, callback, **kw: res)
    monkeypatch.setattr(FPM, "fingerprints_from_replay",
                        lambda r, nonce, targets, mode, **kw: FPM.Fingerprints({"t": FP}, mode=mode))
    with pytest.raises(ValueError, match="is not the one replayed"):
        call()


def test_F7_olean_dir_is_refused_for_foreign_before_any_build(tmp_path, monkeypatch, linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    f = Foreign(root, monkeypatch, linux_fake)
    with pytest.raises(ValueError, match=re.escape(OLEAN_DIR_SENTENCE)):
        f.run(untrusted_paths=[tmp_path / "oleans"])
    assert f.builds == [] and f.calls == []
    P.compute_statement_fingerprints(root, input_kind=K.OWN, fingerprint_text=f.fingerprint_text,
                                     untrusted_paths=[tmp_path / "oleans"])
    assert len(f.calls) == 1 and f.calls[0]["untrusted_paths"] == [tmp_path / "oleans"]


def test_F8_foreign_skips_the_built_imports_check_and_own_keeps_it(tmp_path, monkeypatch, linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "import Statements.Defs\n\ntheorem thm_Node_A : 0 = 0"},
                     monkeypatch, tmp_path, modules={"Statements/Defs.lean": "def d : Nat := 0\n"})
    f = Foreign(root, monkeypatch, linux_fake)
    f.run()
    assert len(f.builds) == 1
    with pytest.raises(ValueError, match="has no built .olean"):
        P.compute_statement_fingerprints(root, input_kind=K.OWN, fingerprint_text=f.fingerprint_text)


def test_F9_an_import_with_no_source_is_refused_as_an_unknown_import(tmp_path, monkeypatch, linux_fake, capsys):
    from telperion.cli import main
    body = "import Statements.Missing\n\ntheorem thm_Node_A : 0 = 0"
    root = _campaign(tmp_path / "missions" / "demo", {"Node_A": body}, monkeypatch, tmp_path)
    Foreign(root, monkeypatch, linux_fake, build=False)              # build_foreign real: its own parse refuses
    rc = main(["mission", "--missions-root", str(root.parent), "freeze", "demo", "--identity", "alice@example.com",
               "--session", "s1", "--fingerprints", "--trusted-env", str(root / "lean")])
    out = capsys.readouterr().out
    assert rc == 1 and "an unknown import" in out and "'Node_A'" in out, out
    assert linux_fake.plans == []


def test_F10_an_unset_trusted_env_is_resolved_once_and_passed_explicitly(tmp_path, monkeypatch, linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    monkeypatch.setenv("TELPERION_LEAN_ENV", str(root / "lean"))
    f = Foreign(root, monkeypatch, linux_fake)
    out = P.compute_statement_fingerprints(root, input_kind=K.FOREIGN, fingerprint_text=f.fingerprint_text)
    (b,) = f.builds
    (call,) = f.calls
    want = Path(os.path.realpath(root / "lean"))
    assert Path(os.path.realpath(b["env_dir"])) == want and Path(os.path.realpath(call["prebuilt"].env_root)) == want
    assert out.trusted_env_sha256 == FP_ENV


def test_F11_a_foreign_run_that_names_no_env_digest_is_still_refused(tmp_path, monkeypatch, linux_fake):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    f = Foreign(root, monkeypatch, linux_fake, env_digest=None)
    with pytest.raises(ValueError, match="names no trusted env digest"):
        f.run()
    assert len(f.builds) == 1 and f.calls[0].get("prebuilt") is not None   # the FOREIGN path was the one taken


def test_F12_a_prebuilt_of_another_env_is_refused_before_the_replay(tmp_path, monkeypatch, no_spawn):
    other = tmp_path / "other"
    other.mkdir()
    call, seen, _pre = _prebuilt_run(tmp_path, monkeypatch, env_root=other)
    with pytest.raises(ValueError, match="another trusted env"):
        call()
    assert seen == {}


# ------------------------------------------------------------------------------------------------------ the rest
def test_R1_run_fingerprint_is_unchanged(tmp_path, monkeypatch, no_spawn):
    """r-2: `telperion fingerprint`'s function takes no kind and hands _fingerprint no body and no prebuilt."""
    assert "input_kind" not in inspect.signature(FPM.run_fingerprint).parameters
    seen = []

    def fake(project, imports, targets, wrapper, timeout, **kw):
        seen.append(kw)
        raise Stop("fingerprint")
    monkeypatch.setattr(FPM, "_fingerprint", fake)
    with pytest.raises(Stop):
        FPM.run_fingerprint(tmp_path, ["M"], ["t"])
    (kw,) = seen
    assert kw.get("body") is None and kw.get("prebuilt") is None, kw


def test_L1_the_layer_rule_holds_with_its_allowlist_unchanged():
    """r-1: loaded as tests/test_b4b_open_rows.py:372 loads it."""
    spec = importlib.util.spec_from_file_location("tb2c2_layers", ROOT / "tests" / "test_layers.py")
    layers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(layers)
    allowed = {(a, b) for a, b, _ in layers.ALLOWLIST}
    assert layers.violations() <= allowed, layers.violations() - allowed
    assert len(layers.ALLOWLIST) == layers.ALLOWLIST_LEN == 2


def test_M1_on_macos_foreign_is_refused_by_the_door(tmp_path, monkeypatch, no_spawn):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    calls = []
    with pytest.raises(C.ConfineRefused) as e:
        P.compute_statement_fingerprints(root, input_kind=K.FOREIGN, trusted_env=root / "lean",
                                         fingerprint_text=lambda *a, **k: calls.append(1))
    assert e.value.code == "F-MAC" and calls == []


def test_M2_on_linux_with_no_bwrap_foreign_is_refused_by_the_door(tmp_path, monkeypatch, no_spawn):
    root = _campaign(tmp_path / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch, tmp_path)
    monkeypatch.setattr(C.platform, "system", lambda: "Linux")
    monkeypatch.setattr(C, "BWRAP", tmp_path / "no_bwrap")
    with pytest.raises(C.ConfineRefused) as e:
        P.compute_statement_fingerprints(root, input_kind=K.FOREIGN, trusted_env=root / "lean",
                                         fingerprint_text=lambda *a, **k: None)
    assert e.value.code == "F-NOBACKEND"


# ---------------------------------------------------------------------------------------------------- C. the CLI
def _freeze(mroot, *extra):
    from telperion.cli import main
    return main(["mission", "--missions-root", str(mroot), "freeze", "demo", "--identity", "alice@example.com",
                 "--session", "s1", "--fingerprints", *extra])


def test_C1_freeze_on_macos_is_one_refused_line_and_rc_2(tmp_path, monkeypatch, capsys, no_spawn):
    root = _campaign(tmp_path / "missions" / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch,
                     tmp_path)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    rc = _freeze(root.parent, "--trusted-env", str(root / "lean"))
    cap = capsys.readouterr()
    assert rc == 2 and cap.out.strip() == F_MAC, cap.out
    assert "Traceback" not in cap.out + cap.err
    assert not (root / "FREEZE.toml").exists()


def test_C2_a_module_that_did_not_build_is_rc_2(tmp_path, monkeypatch, capsys, linux_fake):
    root = _campaign(tmp_path / "missions" / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch,
                     tmp_path)

    def failed(lean_dir, module, **kw):
        raise FB.ForeignBuildFailed(module, "exit 1, ended by None: error")
    monkeypatch.setattr(FB, "build_foreign", failed)
    rc = _freeze(root.parent, "--trusted-env", str(root / "lean"))
    out = capsys.readouterr().out
    assert rc == 2 and out.startswith("freeze refused: ForeignBuildFailed: module TelperionFpBody_"), out
    assert not (root / "FREEZE.toml").exists()


def test_C3_a_fingerprint_value_error_is_rc_1_with_its_node(tmp_path, monkeypatch, capsys, linux_fake):
    root = _campaign(tmp_path / "missions" / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch,
                     tmp_path)
    Foreign(root, monkeypatch, linux_fake)
    kinds = []

    def broken(project, text, target, *, mode, input_kind, **kw):
        kinds.append(input_kind)
        raise ValueError("refused (...): not a statement")
    monkeypatch.setattr(FPM, "run_statement_fingerprint", broken)
    rc = _freeze(root.parent, "--trusted-env", str(root / "lean"))
    out = capsys.readouterr().out
    assert rc == 1 and "node 'Node_A'" in out and "not a statement" in out, out
    assert kinds == [K.FOREIGN]


def test_C4_freeze_add_on_macos_is_one_refused_line_and_rc_2(tmp_path, monkeypatch, capsys, no_spawn):
    from telperion.cli import main
    root = _campaign(tmp_path / "missions" / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch,
                     tmp_path)
    P.freeze(root, identity="alice@example.com", session="s1", date="2026-10-01")
    manifest = load_campaign(root).manifest
    node = Node(name="Node_C", title="title of Node_C", kind="lemma", status="draft", depends_on=(),
                statement_module="Statements.Node_C")
    save_node(node, root / "nodes" / "Node_C.toml")
    write_statement(root, node, "theorem thm_Node_C : 2 = 2", manifest)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    rc = main(["mission", "--missions-root", str(root.parent), "freeze", "demo", "--add", "--fingerprints",
               "--trusted-env", str(root / "lean")])
    out = capsys.readouterr().out
    assert rc == 2 and out.strip() == "freeze --add refused: ConfineRefused: F-MAC: " + C.REFUSAL["F-MAC"], out


def test_C5_olean_dir_with_fingerprints_is_rc_1_and_builds_nothing(tmp_path, monkeypatch, capsys, linux_fake):
    root = _campaign(tmp_path / "missions" / "demo", {"Node_A": "theorem thm_Node_A : 0 = 0"}, monkeypatch,
                     tmp_path)
    f = Foreign(root, monkeypatch, linux_fake)
    (tmp_path / "oleans").mkdir()
    rc = _freeze(root.parent, "--trusted-env", str(root / "lean"), "--olean-dir", str(tmp_path / "oleans"))
    out = capsys.readouterr().out
    assert rc == 1 and OLEAN_DIR_SENTENCE in out, out
    assert f.builds == [] and linux_fake.plans == []
    assert not (root / "FREEZE.toml").exists()
