"""Track B TB-1 (TB1_SHEET v0.1, FIT by bb with r-1 to r-4): the static spawn row.

Every reference in src/telperion to a function that starts a process is listed in TABLE, keyed by (file, scope,
starter, n-th in that scope), each with one class:
- DOOR: inside the door, src/telperion/confine.py, or its backend, src/telperion/confine_bwrap.py.
- OWN-TEXT: runs our own rendered text, or replays built modules where no foreign code runs.
- SEAM: a call of a runner parameter; what it starts is its caller's (the runner's own row).
- OPEN-B2: starts Lean, lake or Comparator on input that can be foreign, and is not yet routed through the door. It is
  the exact remainder of "every such place goes through the door or is closed" (bb Q-2): B-2 and B-4 empty it, and it
  may only shrink. While it is not empty, no text of ours says foreign Lean is confined (r-2).
- FOREIGN-PYTHON (s-5): runs a project's listed scripts; the user's own project only, called by the CLI alone, and the
  help says so (Q-5).
- NOT-LEAN: git or gh.
The walker reads src by ast and imports nothing. It sees: references (called or not) to subprocess, os, asyncio and
anyio starters, through aliases and from-imports; calls of a parameter named run, runner or _runner, or annotated
RunFn or Runner, directly or inside `a or b`; and calls of the lean_run helper run_lean.
Its limits (bb's Q-6 on the sandbox note): it reads src only, and it cannot see a starter reached through a value it
cannot name statically. The door's own run-time checks and the hostile controls (B-3) are the measurements.
"""
from __future__ import annotations

import ast
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"

SUB = frozenset({"run", "Popen", "call", "check_output", "check_call", "getoutput", "getstatusoutput"})
ANYIO = frozenset({"open_process", "run_process"})
RUNNER_PARAMS = frozenset({"run", "runner", "_runner"})
RUNNER_TYPES = frozenset({"RunFn", "Runner"})
HELPERS = frozenset({"run_lean"})
CLASSES = frozenset({"DOOR", "OWN-TEXT", "SEAM", "OPEN-B2", "FOREIGN-PYTHON", "NOT-LEAN"})
#: bb Q-2: the OPEN-B2 remainder may only shrink. B-2 lowers this number in the commit that routes or closes a place.
OPEN_B2_LEN = 18
HELP_SENTENCE = ("This runs every script the project's manifest lists, as you and with no confinement: use it only "
                 "on a project you trust.")


def _os_starter(attr: str) -> bool:
    return attr.startswith(("exec", "spawn")) or attr in ("system", "popen", "posix_spawn", "posix_spawnp")


def _starter(mod: str, attr: str) -> str | None:
    if mod == "subprocess" and attr in SUB:
        return f"subprocess.{attr}"
    if mod == "os" and _os_starter(attr):
        return f"os.{attr}"
    if mod == "asyncio" and attr.startswith("create_subprocess"):
        return f"asyncio.{attr}"
    if mod == "anyio" and attr in ANYIO:
        return f"anyio.{attr}"
    return None


def spawn_refs(text: str, rel: str) -> list[tuple[tuple[str, str, str, int], int]]:
    """((file, scope, starter, n-th), line) for every spawn reference in one module's text."""
    tree = ast.parse(text)
    mods, names = {}, {}
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.name in ("subprocess", "os", "asyncio", "anyio"):
                    mods[a.asname or a.name] = a.name
        elif isinstance(n, ast.ImportFrom) and n.module in ("subprocess", "os", "asyncio", "anyio"):
            for a in n.names:
                s = _starter(n.module, a.name)
                if s:
                    names[a.asname or a.name] = s
    found = []

    def visit(node, scope, params):
        for ch in ast.iter_child_nodes(node):
            if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef)):
                ps = set()
                for a in ch.args.args + ch.args.kwonlyargs + ch.args.posonlyargs:
                    ann = ast.unparse(a.annotation) if a.annotation is not None else ""
                    if a.arg in RUNNER_PARAMS or ann.split("[")[0].split(".")[-1] in RUNNER_TYPES:
                        ps.add(a.arg)
                visit(ch, scope + [ch.name], ps)
                continue
            if isinstance(ch, ast.ClassDef):
                visit(ch, scope + [ch.name], set())
                continue
            where = ".".join(scope) or "<module>"
            if isinstance(ch, ast.Attribute) and isinstance(ch.value, ast.Name) and ch.value.id in mods:
                s = _starter(mods[ch.value.id], ch.attr)
                if s:
                    found.append((where, s, ch.lineno))
            elif isinstance(ch, ast.Name) and isinstance(ch.ctx, ast.Load) and ch.id in names:
                found.append((where, names[ch.id], ch.lineno))
            elif isinstance(ch, ast.Call):
                f = ch.func
                if isinstance(f, ast.Name) and f.id in params:
                    pn = [f.id]
                elif isinstance(f, ast.BoolOp):
                    pn = [v.id for v in f.values if isinstance(v, ast.Name) and v.id in params]
                else:
                    pn = []
                if pn and ch.args:
                    found.append((where, f"param:{pn[0]}", ch.lineno))
                h = f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else None)
                if h in HELPERS:
                    found.append((where, f"helper:{h}", ch.lineno))
            visit(ch, scope, params)

    visit(tree, [], set())
    out, seen = [], {}
    for where, s, line in sorted(found, key=lambda x: x[2]):
        seen[(where, s)] = seen.get((where, s), 0) + 1
        out.append(((rel, where, s, seen[(where, s)]), line))
    return out


def inventory(src: Path = SRC) -> dict:
    rows = {}
    for p in sorted(src.rglob("*.py")):
        rel = p.relative_to(src).as_posix()
        for key, line in spawn_refs(p.read_text(encoding="utf-8"), rel):
            rows[key] = line
    return rows


TABLE = {
    ('cert_meta.py', 'measure_heartbeats', 'subprocess.run', 1): 'OPEN-B2',
    ('checks/build.py', 'build_module', 'param:runner', 1): 'OWN-TEXT',
    ('checks/fingerprint.py', '_read_decl_ranges', 'helper:run_lean', 1): 'OPEN-B2',
    ('checks/lean_replay.py', 'run_replay.run', 'helper:run_lean', 1): 'OWN-TEXT',
    ('checks/lean_run.py', 'run_lean', 'subprocess.Popen', 1): 'OWN-TEXT',
    ('cli.py', 'cmd_verify', 'subprocess.run', 1): 'FOREIGN-PYTHON',
    ('cli.py', 'cmd_mission_ci_record', 'subprocess.run', 1): 'NOT-LEAN',
    ('cli.py', 'cmd_mission_rejudge_backfill_closure', 'subprocess.run', 1): 'NOT-LEAN',
    ('cli.py', 'cmd_mission_rejudge_backfill_closure', 'subprocess.run', 2): 'NOT-LEAN',
    ('cli.py', 'cmd_mission_rejudge_backfill_closure', 'subprocess.run', 3): 'NOT-LEAN',
    ('cli.py', '_run_ok', 'subprocess.run', 1): 'NOT-LEAN',
    ('cli.py', 'cmd_kernel_policy_check', 'subprocess.run', 1): 'NOT-LEAN',
    ('closure_audit.py', 'run_closure_audit', 'subprocess.run', 1): 'OPEN-B2',
    ('confine_bwrap.py', 'BwrapBackend._spawn', 'subprocess.Popen', 1): 'DOOR',
    ('evolve/kernel.py', 'kernel_check_family', 'subprocess.run', 1): 'OPEN-B2',
    ('freeze_manifest.py', '_git', 'subprocess.run', 1): 'NOT-LEAN',
    ('freeze_manifest.py', '_package_record', 'subprocess.run', 1): 'NOT-LEAN',
    ('islands.py', '_dirty_clone_problem', 'param:run', 1): 'NOT-LEAN',
    ('islands.py', '_dirty_clone_problem', 'param:run', 2): 'NOT-LEAN',
    ('islands.py', 'place_overlay', 'param:run', 1): 'NOT-LEAN',
    ('islands.py', 'subprocess_run', 'subprocess.Popen', 1): 'OPEN-B2',
    ('islands.py', 'replay_island', 'param:run', 1): 'NOT-LEAN',
    ('islands.py', 'replay_island', 'param:run', 2): 'NOT-LEAN',
    ('kernel/identity.py', 'statement_match_check', 'param:run', 1): 'SEAM',
    ('kernel/identity.py', 'statement_match_check', 'param:run', 2): 'SEAM',
    ('kernel/identity.py', 'def_identity_check', 'param:run', 1): 'SEAM',
    ('kernel/identity.py', 'check_signatures', 'param:run', 1): 'SEAM',
    ('kernel/identity.py', 'check_signatures', 'param:run', 2): 'SEAM',
    ('kernel/identity.py', 'check_signatures', 'param:run', 3): 'SEAM',
    ('lean_server.py', 'LeanServer._lsp_start', 'subprocess.Popen', 1): 'OPEN-B2',
    ('lean_server.py', 'LeanServer._elaborate_stdin', 'subprocess.run', 1): 'OPEN-B2',
    ('mcp_kernel.py', 'call', 'anyio.open_process', 1): 'OWN-TEXT',
    ('missions/compose.py', 'export_sha256', 'subprocess.Popen', 1): 'OPEN-B2',
    ('missions/compose.py', 'inspect', 'subprocess.run', 1): 'OPEN-B2',
    ('missions/kernel_policy_scan.py', '_tracked_paths', 'subprocess.run', 1): 'NOT-LEAN',
    ('missions/nanoda_direct.py', 'run_direct', 'param:run', 1): 'OPEN-B2',
    ('missions/nanoda_direct.py', 'run_direct', 'param:run', 2): 'OPEN-B2',
    ('missions/process.py', '_git', 'subprocess.run', 1): 'NOT-LEAN',
    ('missions/provenance.py', 'git_identity', 'subprocess.run', 1): 'NOT-LEAN',
    ('missions/verify.py', 'verify_campaign', 'subprocess.run', 1): 'OPEN-B2',
    ('prove2me/attempt.py', 'lake_build', 'subprocess.run', 1): 'OPEN-B2',
    ('prove2me/attempt.py', 'lake_build', 'param:runner', 1): 'OPEN-B2',
    ('prove2me/attempt.py', 'lake_build', 'param:runner', 2): 'OPEN-B2',
    ('prove2me/workspace.py', 'Workspace.sync_official', 'subprocess.run', 1): 'NOT-LEAN',
    ('prove2me/workspace.py', 'Workspace.sync_official', 'subprocess.run', 2): 'NOT-LEAN',
    ('source_mining_challenges.py', 'run_comparator_check', 'subprocess.run', 1): 'OPEN-B2',
    ('status.py', 'generate_status', 'subprocess.run', 1): 'FOREIGN-PYTHON',
    ('verify.py', 'verify_lean', 'subprocess.run', 1): 'OPEN-B2',
    ('verify.py', 'verify_lean', 'subprocess.run', 2): 'OPEN-B2',
}
#: Why each (file, scope) has its class, with its H-7 number where it has one.
NOTES = {
    ('cert_meta.py', 'measure_heartbeats'):
        "P5: cert_meta's copy of the dev loop; foreign callers",
    ('checks/build.py', 'build_module'):
        'P11: our rendered text, through run_lean',
    ('checks/fingerprint.py', '_read_decl_ranges'):
        'P12: fingerprint on text',
    ('checks/lean_replay.py', 'run_replay.run'):
        'P11: the replay of built oleans; no foreign code runs',
    ('checks/lean_run.py', 'run_lean'):
        'P11: the replayed checks and our rendered text; no foreign code runs',
    ('cli.py', '_run_ok'):
        'git and gh only (its callers pass git or gh argv)',
    ('cli.py', 'cmd_kernel_policy_check'):
        'git show',
    ('cli.py', 'cmd_mission_ci_record'):
        'gh run view',
    ('cli.py', 'cmd_mission_rejudge_backfill_closure'):
        'git rev-parse / status / log',
    ('cli.py', 'cmd_verify'):
        "s-5: the user's own project only; help says so (Q-5)",
    ('closure_audit.py', 'run_closure_audit'):
        'P13: direct mode; B-2 closes it for foreign projects',
    ('confine_bwrap.py', 'BwrapBackend._spawn'):
        "the door's bubblewrap backend: its one spawn (B-3)",
    ('evolve/kernel.py', 'kernel_check_family'):
        'P15: an evolved genome is a proposal',
    ('freeze_manifest.py', '_git'):
        'git',
    ('freeze_manifest.py', '_package_record'):
        'git apply --check',
    ('islands.py', '_dirty_clone_problem'):
        'git status / ls-files through the run seam',
    ('islands.py', 'place_overlay'):
        'git rev-parse through the run seam',
    ('islands.py', 'replay_island'):
        'git rev-parse through the run seam; its Lean steps go through subprocess_run',
    ('islands.py', 'subprocess_run'):
        "P1: the island replay's runner (Comparator, lake exe cache get); B-4",
    ('kernel/identity.py', 'check_signatures'):
        "a text runner: its caller's verify_lean (P5) or the judge's own",
    ('kernel/identity.py', 'def_identity_check'):
        "a text runner: its caller's verify_lean (P5) or the judge's own",
    ('kernel/identity.py', 'statement_match_check'):
        "a text runner: its caller's verify_lean (P5) or the judge's own",
    ('lean_server.py', 'LeanServer._elaborate_stdin'):
        'P6: B-2 closes the warm server for foreign text',
    ('lean_server.py', 'LeanServer._lsp_start'):
        'P6: B-2 closes the warm server for foreign text',
    ('mcp_kernel.py', 'call'):
        'the MCP kernel worker: our own rendered text',
    ('missions/compose.py', 'export_sha256'):
        'P10: lean --run imports the module',
    ('missions/compose.py', 'inspect'):
        'P10: lean --run imports the module',
    ('missions/kernel_policy_scan.py', '_tracked_paths'):
        'git ls-files',
    ('missions/nanoda_direct.py', 'run_direct'):
        'P9: lean4export and nanoda through a run seam; caller outside src',
    ('missions/process.py', '_git'):
        'git',
    ('missions/provenance.py', 'git_identity'):
        'git config',
    ('missions/verify.py', 'verify_campaign'):
        'P7: deep verify, lake build',
    ('prove2me/attempt.py', 'lake_build'):
        'P14: lake exe cache get and lake build; B-4',
    ('prove2me/workspace.py', 'Workspace.sync_official'):
        'git clone / pull',
    ('source_mining_challenges.py', 'run_comparator_check'):
        'P3: Comparator on mined repositories',
    ('status.py', 'generate_status'):
        "s-5: the user's own project only; help says so (Q-5)",
    ('verify.py', 'verify_lean'):
        'P5: the dev loop; foreign callers',
}


def test_S_the_inventory_is_the_table():
    got = inventory()
    new = sorted(f"{k[0]}:{got[k]} {k[1]} {k[2]} #{k[3]}" for k in got.keys() - TABLE.keys())
    gone = sorted(f"{k[0]} {k[1]} {k[2]} #{k[3]}" for k in TABLE.keys() - got.keys())
    assert (new, gone) == ([], []), f"new spawn references (class each): {new}; gone from src: {gone}"


def test_S_every_entry_has_a_known_class():
    assert set(TABLE.values()) <= CLASSES, set(TABLE.values()) - CLASSES
    assert {(k[0], k[1]) for k in TABLE} == set(NOTES), "every (file, scope) has its note, and only those"
    assert all(n.strip() for n in NOTES.values())


def test_S_open_b2_is_exact_and_shrink_only():
    open_b2 = sorted(k for k, c in TABLE.items() if c == "OPEN-B2")
    assert len(open_b2) == OPEN_B2_LEN, (len(open_b2), open_b2)
    assert all(NOTES[(k[0], k[1])].startswith("P") for k in open_b2), "each OPEN-B2 place names its H-7 number"


def test_S_foreign_python_is_called_only_by_the_cli():
    """s-5: no pipeline of ours hands a fetched project to the two places that run a project's scripts. Their only
    callers are the CLI's own `verify` (cmd_verify is itself the place) and `status` (cmd_status calls
    generate_status)."""
    callers = {}
    for p in sorted(SRC.rglob("*.py")):
        rel = p.relative_to(SRC).as_posix()
        tree = ast.parse(p.read_text(encoding="utf-8"))
        for fn in ast.walk(tree):
            if isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for n in ast.walk(fn):
                    if isinstance(n, ast.Call):
                        f = n.func
                        name = f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else "")
                        if name in ("generate_status", "cmd_verify"):
                            callers.setdefault(name, set()).add(f"{rel}:{fn.name}")
    assert callers == {"generate_status": {"cli.py:cmd_status"}}, callers
    assert sum(1 for c in TABLE.values() if c == "FOREIGN-PYTHON") == 2


def test_S_the_door_holds_no_spawn():
    door = SRC / "confine.py"
    assert door.is_file(), "src/telperion/confine.py, the door (bb Q-1)"
    assert spawn_refs(door.read_text(encoding="utf-8"), "confine.py") == []
    assert {k for k, c in TABLE.items() if c == "DOOR"} == {
        ("confine_bwrap.py", "BwrapBackend._spawn", "subprocess.Popen", 1)}


_PLANTS = {
    "alias": "import subprocess as sp\ndef f():\n    sp.run(['lake', 'build'])\n",
    "from_import": "from subprocess import Popen as P\ndef f():\n    P(['lean', 'x.lean'])\n",
    "posix_spawn": "import os\ndef f():\n    os.posix_spawn('/x/lean', ['lean'], {})\n",
    "anyio": "import anyio\nasync def f():\n    await anyio.run_process(['lake', 'env'])\n",
    "run_param": "def f(run):\n    run(['lean', 'x.lean'])\n",
    "boolop_runner": "def f(runner=None):\n    (runner or g)(['lean', 'x.lean'])\n",
    "stored_ref": "import subprocess\ndef f(r=None):\n    r = r if r is not None else subprocess.check_output\n",
    "run_lean_helper": "from .lean_run import run_lean\ndef f():\n    run_lean(['lean', 'x'], '.', 1)\n",
}


@pytest.mark.parametrize("name", sorted(_PLANTS))
def test_S_control_a_planted_spawn_is_found(name):
    got = spawn_refs(_PLANTS[name], "planted.py")
    assert len(got) == 1 and got[0][0][0:2] == ("planted.py", "f"), got


def _help(argv, capsys) -> str:
    from telperion import cli
    with pytest.raises(SystemExit) as e:
        cli.main([*argv, "--help"])
    assert e.value.code == 0
    return " ".join(capsys.readouterr().out.split())


@pytest.mark.parametrize("cmd", ["verify", "status"])
def test_S_H_help_sentence(cmd, capsys):
    """Q-5, word for word, in the command's own --help and in the top-level list."""
    assert HELP_SENTENCE in _help([cmd], capsys)
    assert HELP_SENTENCE in _help([], capsys)


#: r-2: a sentence that says foreign Lean (code, input, text) is, or runs, confined or sandboxed.
_CLAIM = re.compile(r"\bforeign\s+(?:lean|code|input|text|projects?)\b[^.]{0,60}?\b(?:is|are|runs?|now)\s+"
                    r"(?:now\s+)?(?:confined|sandboxed|isolated)\b", re.IGNORECASE)


def _claim_texts() -> list[tuple[str, str]]:
    out = [("README.md", (ROOT / "README.md").read_text(encoding="utf-8"))]
    out += [(p.relative_to(ROOT).as_posix(), p.read_text(encoding="utf-8"))
            for p in sorted((ROOT / "docs").rglob("*.md"))]
    cl = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    out.append(("CHANGELOG.md (head entry)", cl.split("\n## ", 2)[1] if "\n## " in cl else cl))
    door = SRC / "confine.py"
    if door.is_file():
        out.append(("src/telperion/confine.py", door.read_text(encoding="utf-8")))
    return out


def test_S_r2_no_text_claims_foreign_lean_is_confined():
    assert sum(1 for c in TABLE.values() if c == "OPEN-B2") > 0     # the rule binds while OPEN-B2 is not empty
    hits = [(name, m.group(0)) for name, text in _claim_texts() for m in _CLAIM.finditer(" ".join(text.split()))]
    assert hits == [], hits


def test_S_r2_control_a_negated_sentence_passes():
    """bb e-2: a negated statement is not a claim; Q-5's own sentence is among them."""
    for s in (HELP_SENTENCE, "foreign Lean is not confined", "foreign input is never sandboxed by this module"):
        assert not _CLAIM.search(" ".join(s.split())), s
    assert _CLAIM.search("Foreign Lean now runs confined in the Linux sandbox.")      # the planted claim, caught


def test_S_r2_control_a_claim_is_found():
    assert _CLAIM.search("Foreign Lean now runs confined in the Linux sandbox.")
    assert _CLAIM.search("foreign projects are sandboxed")
    assert not _CLAIM.search("foreign Lean runs only in the Linux confinement")      # the door's own refusal
    assert not _CLAIM.search("a door and an inventory; nothing is routed yet")
