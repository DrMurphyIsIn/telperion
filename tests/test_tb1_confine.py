"""Track B TB-1 (TB1_SHEET v0.1, FIT by bb with r-1 to r-4): the door, src/telperion/confine.py.

The door has no backend in TB-1, so on every machine it refuses. These rows hold its refusals, the plan it would hand
a backend, and that nothing can turn it off. The fake backend lives here only. It is injected by monkeypatching the
door's backend lookup, records the plan it is handed, and runs nothing. No Lean, lake or process runs in this file.
Each row reads the module inside its body, so a missing name fails its own id.
"""
from __future__ import annotations

import ast
import inspect
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
DOOR = ROOT / "src" / "telperion" / "confine.py"
REFUSAL = {
    "F-MAC": "foreign Lean runs only in the Linux confinement",
    "F-NOBACKEND": "no confinement backend: {what}",
    "F-SELFCHECK": "the confinement backend failed its self-check: {part}",
    "F-ROOT": "root {name} refused: {why}",
    "F-ENV": "variable {name} is not passed into the confinement ({why})",
    "F-OWN": "our own text runs on its own measured path; the door is for foreign input (B-5)",
    "F-CLOSED": "this place is closed for foreign input: {place}",          # B-2a k-3
    "F-OUTPUT": "output {name} refused: {why}",                             # B-2b
}


def _door():
    from telperion import confine
    return confine


class _Fake:
    """Records each plan; returns a scripted result; runs nothing."""

    name = "fake"

    def __init__(self, C, failed=()):
        self.failed, self.plans = list(failed), []
        self.result = C.ConfinedResult(exit=0, stdout="out", stderr="err", ended_by=None, no_survivor=True)

    def self_check(self, toolchain=None, elaborate_mb=None):          # B-3 addendum 10 (k-1), 12 (2)
        self.toolchain, self.elaborate_mb = toolchain, elaborate_mb
        return list(self.failed)

    def run(self, plan):
        self.plans.append(plan)
        return self.result


def _linux(monkeypatch, C, fake=None):
    monkeypatch.setattr(C.platform, "system", lambda: "Linux")
    if fake is not None:
        monkeypatch.setattr(C, "_backend_for", lambda system: fake)


def _call(C, tmp_path, **over):
    base = tmp_path / "roots"
    for d in ("toolchain", "env", "project", "system"):
        (base / d).mkdir(parents=True, exist_ok=True)
    scratch = tmp_path / "scratch"
    scratch.mkdir(exist_ok=True)
    roots = C.Roots(toolchain=C.Root("toolchain", base / "toolchain", base),
                    env=C.Root("env", base / "env", base),
                    project=C.Root("project", base / "project", base),
                    system=(C.Root("system", base / "system", base),))
    kw = dict(roots=roots, scratch=scratch, env_allow={"LEAN_PATH": str(base / "env")}, timeout=10.0,
              limits=C.Limits(memory_mb=1024, processes=64, file_mb=64, scratch_mb=256),
              input_kind=C.InputKind.FOREIGN, stdout_to=None)      # B-2b (1): a required keyword
    kw.update(over)
    return C.run_confined(["lean", "x.lean"], **kw)


def _refused(C, code, fn):
    with pytest.raises(C.ConfineRefused) as e:
        fn()
    assert e.value.code == code, (e.value.code, e.value.reason)
    return e.value.reason


def test_F_OWN_own_text_is_refused(monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    _refused(C, "F-OWN", lambda: _call(C, tmp_path, input_kind=C.InputKind.OWN))
    assert fake.plans == []


def test_F_MAC_foreign_lean_on_macos_is_refused(monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C)
    monkeypatch.setattr(C.platform, "system", lambda: "Darwin")
    monkeypatch.setattr(C, "_backend_for", lambda system: fake)       # even a backend that would pass is not asked
    assert _refused(C, "F-MAC", lambda: _call(C, tmp_path)) == REFUSAL["F-MAC"]
    assert fake.plans == []


def test_F_NOBACKEND_linux_with_no_backend_is_refused(monkeypatch, tmp_path):
    C = _door()
    _linux(monkeypatch, C)                                            # the real lookup: no backend exists in TB-1
    monkeypatch.setattr(C, "BWRAP", tmp_path / "absent-bwrap")
    reason = _refused(C, "F-NOBACKEND", lambda: _call(C, tmp_path))
    assert reason.startswith("no confinement backend: ") and "bubblewrap" in reason, reason


def test_F_SELFCHECK_a_failed_self_check_is_refused(monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C, failed=["network"])
    _linux(monkeypatch, C, fake)
    reason = _refused(C, "F-SELFCHECK", lambda: _call(C, tmp_path))
    assert reason == REFUSAL["F-SELFCHECK"].format(part="network")
    assert fake.plans == []


def _bad_root(C, tmp_path, case):
    base = tmp_path / "roots"
    for d in ("toolchain", "env", "project", "system"):
        (base / d).mkdir(parents=True, exist_ok=True)
    good = dict(toolchain=C.Root("toolchain", base / "toolchain", base), env=C.Root("env", base / "env", base),
                project=C.Root("project", base / "project", base), system=(C.Root("system", base / "system", base),))
    scratch = tmp_path / "scratch"
    scratch.mkdir(exist_ok=True)
    if case == "missing":
        good["toolchain"] = C.Root("toolchain", base / "absent", base)
    elif case == "not_a_directory":
        (base / "afile").write_text("x")
        good["env"] = C.Root("env", base / "afile", base)
    elif case == "symlink_escape":
        outside = tmp_path / "outside"
        outside.mkdir()
        (base / "link").symlink_to(outside, target_is_directory=True)
        good["project"] = C.Root("project", base / "link", base)
    elif case == "scratch_inside_a_root":
        scratch = base / "env" / "scratch"
        scratch.mkdir()
    elif case == "root_inside_the_scratch":                          # B-3 addendum 4 (xi)
        (scratch / "proj").mkdir()
        good["project"] = C.Root("project", scratch / "proj", tmp_path)
    return C.Roots(**good), scratch


def _lean_path(tmp_path, case):
    """bb e-1 and f-1: a LEAN_PATH value with one bad entry; returns (value, the bad entry)."""
    env = tmp_path / "roots" / "env"
    env.mkdir(parents=True, exist_ok=True)
    if case == "lean_path_outside":
        bad = str(tmp_path / "outside_lib")                           # not under any root, lexically
    else:                                                             # lean_path_symlink_out
        out = tmp_path / "outside_target"
        out.mkdir()
        (env / "linkout").symlink_to(out, target_is_directory=True)
        bad = str(env / "linkout")                                    # under the env root lexically, outside resolved
    return f"{env}:{bad}", bad


@pytest.mark.parametrize("case", ["missing", "not_a_directory", "symlink_escape", "scratch_inside_a_root",
                                  "root_inside_the_scratch", "lean_path_outside", "lean_path_symlink_out"])
def test_F_ROOT_refused(case, monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    if case.startswith("lean_path"):
        value, bad = _lean_path(tmp_path, case)
        reason = _refused(C, "F-ROOT", lambda: _call(C, tmp_path, env_allow={"LEAN_PATH": value}))
        assert bad in reason, (bad, reason)                           # the refusal names the entry
    else:
        roots, scratch = _bad_root(C, tmp_path, case)
        reason = _refused(C, "F-ROOT", lambda: _call(C, tmp_path, roots=roots, scratch=scratch))
    assert reason.startswith("root "), reason
    assert fake.plans == []


@pytest.mark.parametrize("name,why", [
    ("PATHX", "outside the allow-list"),
    ("TELPERION_LEAN_ENV", "a TELPERION_ name"),
    ("GITHUB_TOKEN", "a secret-like name"),
    ("api_key", "a secret-like name"),                                # r-3: lower case, by name, case-insensitive
    ("My_Secret", "a secret-like name"),
], ids=["outside_the_list", "telperion_name", "token_name", "api_key_lower", "secret_mixed_case"])
def test_F_ENV_refused(name, why, monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    reason = _refused(C, "F-ENV", lambda: _call(C, tmp_path, env_allow={name: "v"}))
    assert reason == REFUSAL["F-ENV"].format(name=name, why=why), reason
    assert fake.plans == []


def test_the_plan_is_built_from_nothing(monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    monkeypatch.setenv("TELPERION_PLANTED_MARKER", "planted-value-7f3a")
    monkeypatch.setenv("HOME", "/planted/home")
    _call(C, tmp_path)
    (plan,) = fake.plans
    assert set(plan.env) == {"PATH", "HOME", "LANG", "TZ", "LEAN_PATH"}, sorted(plan.env)
    assert plan.env["HOME"] == str((tmp_path / "scratch").resolve())
    assert plan.env["PATH"].split(":")[0] == str((tmp_path / "roots" / "toolchain" / "bin").resolve())
    assert "planted-value-7f3a" not in repr(plan) and "/planted/home" not in repr(plan)
    assert plan.argv == ("lean", "x.lean") and plan.timeout == 10.0 and plan.limits.memory_mb == 1024


def test_the_result_is_the_backends(monkeypatch, tmp_path):
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    got = _call(C, tmp_path)
    assert got is fake.result
    assert [f for f in C.ConfinedResult.__dataclass_fields__] == ["exit", "stdout", "stderr", "ended_by",
                                                                   "no_survivor"]


def test_no_off_switch_in_the_signature():
    C = _door()
    ps = inspect.signature(C.run_confined).parameters
    assert list(ps) == ["argv", "roots", "scratch", "env_allow", "timeout", "limits", "input_kind", "stdout_to"]
    assert not any(p.kind in (p.VAR_KEYWORD, p.VAR_POSITIONAL) for p in ps.values())
    assert all(p.kind is p.KEYWORD_ONLY for n, p in ps.items() if n != "argv")
    assert all(p.default is p.empty for p in ps.values()), "no parameter has a default that could relax the door"


def test_no_off_switch_in_the_source():
    """bb's point kept in the code's own words: the door reads no environment variable, so none can turn it off."""
    tree = ast.parse(DOOR.read_text(encoding="utf-8"))
    imports = {a.name for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names}
    imports |= {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.module}
    assert "os" not in imports, imports
    # B-2b (2): read_output's descriptor walk lives in confine_front.py, held to the same no-environment rule
    for f in (DOOR, DOOR.with_name("confine_front.py")):
        tree = ast.parse(f.read_text(encoding="utf-8"))
        words = {n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute)}
        words |= {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
        bad = {"environ", "getenv", "putenv", "environb"}
        assert not words & bad, (f.name, words & bad)


def test_no_off_switch_by_any_variable(monkeypatch, tmp_path):
    C = _door()
    for name in ("TELPERION_CONFINE", "TELPERION_UNCONFINED", "TELPERION_NO_SANDBOX", "TELPERION_CONFINE_OFF",
                 "CONFINE", "NO_CONFINE", "UNSAFE"):
        monkeypatch.setenv(name, "0" if name.endswith("CONFINE") else "1")
    monkeypatch.setattr(C, "BWRAP", tmp_path / "absent-bwrap")
    for system, code in (("Linux", "F-NOBACKEND"), ("Darwin", "F-MAC")):
        monkeypatch.setattr(C.platform, "system", lambda s=system: s)
        _refused(C, code, lambda: _call(C, tmp_path))


def test_the_refusal_sentences_are_fixed():
    assert _door().REFUSAL == REFUSAL


def test_a10_k1_the_door_gives_the_self_check_its_plans_toolchain(monkeypatch, tmp_path):
    """B-3 addendum 10 (k-1): the door hands the backend's self-check the plan's own toolchain root, so the Lean row
    checks the toolchain the plan binds, never one found from the home."""
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    _call(C, tmp_path)
    assert fake.toolchain == tmp_path / "roots" / "toolchain", fake.toolchain
    assert len(fake.plans) == 1


def test_a12_the_door_gives_the_self_check_its_plans_memory_limit(monkeypatch, tmp_path):
    """B-3 addendum 12 (2): the door hands the self-check the plan's own memory limit, so row 2 proves Lean can
    elaborate at the limit the plan will run at, or the door refuses before anything foreign runs."""
    C = _door()
    fake = _Fake(C)
    _linux(monkeypatch, C, fake)
    _call(C, tmp_path)
    assert fake.elaborate_mb == 1024, fake.elaborate_mb
