"""Round One closure, the lift item (bb's class of the evaluation sweep, (b): F-1, tier 1).

The proof platform's lift writes family.py from a template by str.format; the name and the milestone id sit inside
Python string literals unescaped, the platform's statement sits in the module docstring unescaped, and the name is a
path part with no check. The attempt then RUNS that file. The fix shape these rows pin (bb, verbatim in the RED
console): f-1 the leaf validates a name and an id by full match of a strict form, before anything is fetched or
written, and the resolved folder is a direct child of attempts/; f-2 the statement goes to a data file beside
family.py, which reads it, and family.py quotes nothing; f-3 the two tools and the server's instructions say that the
attempt executes attempts/<name>/family.py; f-4 `--` before the two tools' positionals.

How every row is kept harmless:
- the platform is FAKED at the leaf (the module's transport function); no login, no network; the autouse guard below
  refuses and records any socket connect or name lookup, and its teardown fails a row that tried one;
- every plant's ONLY act is to create an empty marker file, by a name relative to the current folder, and every row
  runs with the current folder set to its own tmp_path;
- every workspace root is inside tmp_path (`--workspace`, or HOME pointed into tmp_path for the MCP tools, which pass
  none); the absolute, climbing and linked names point into folders the row made inside tmp_path;
- `lake_build` is replaced by a no-op wherever an attempt could reach it.
The rows that call the MCP tools need the optional mcp package (CI's 3.14 job with .[mcp]); without it they skip.
"""
from __future__ import annotations

import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import socket
from pathlib import Path

import pytest

from telperion.cli import main
from telperion.prove2me import api as p2m_api
from telperion.prove2me.workspace import Workspace

ROOT = Path(__file__).resolve().parents[1]
MCP_SERVER = ROOT / "src" / "telperion" / "mcp_server.py"

REFUSED_PREFIX = "telperion: INPUT_REFUSED - the input was refused before anything ran ("
# The bound of the strict form: bb's fix shape says "bounded"; 64 is this item's proposal, pinned here.
FORM_MAX = 64

ID_OK = "mile9"
NAME_OK = "M9"
STATEMENT_PLAIN = "theorem solution : (1 : ℚ) + 1 = 2"
# An ordinary statement that holds what a byte-exact store must keep: a CRLF, a tab, both quote characters, non-ASCII
# letters and a trailing newline. No backslash: today's docstring cannot hold one (row F2-3).
STATEMENT_RICH = ("theorem solution : ∀ x : ℚ, 0 ≤ x ^ 2 + 1\r\n"
                  "  -- 'single' and \"double\"\tq7Zplatformtoken\n")


# --------------------------------------------------------------------------------------------------------------------
# harness
# --------------------------------------------------------------------------------------------------------------------

@pytest.fixture(autouse=True)
def no_socket(monkeypatch):
    """Refuse and record every socket connect and every name lookup for the row's whole run."""
    tried: list = []

    def refuse(*a, **k):
        tried.append(a[:2])
        raise OSError("test_r1c_p2mlift: a socket was opened")

    monkeypatch.setattr(socket.socket, "connect", refuse)
    monkeypatch.setattr(socket.socket, "connect_ex", refuse)
    monkeypatch.setattr(socket, "create_connection", refuse)
    monkeypatch.setattr(socket, "getaddrinfo", refuse)
    yield tried
    assert tried == [], f"{len(tried)} socket attempt(s) in this row"


@pytest.fixture(autouse=True)
def in_tmp(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setattr("telperion.prove2me.attempt.lake_build", lambda project_dir, runner=None: None)
    return tmp_path


def fake_platform(monkeypatch, root: Path, statement: str) -> list:
    """The platform, faked at the leaf: every GET returns `statement` as the milestone's formal_statement. A valid
    token is stored in the workspace `root` so the auth chain makes no request. Returns the list of requests."""
    calls: list = []
    root.mkdir(parents=True, exist_ok=True)
    (root / "telperion_tokens.json").write_text(
        json.dumps({"access_token": "t0", "access_expires": "2999-01-01T00:00:00Z"}))

    def transport(method, url, headers, body):
        calls.append((method, url))
        if method == "GET" and "/theorems/" in url:
            return p2m_api.HttpResponse(200, json.dumps({"formal_statement": statement}))
        return p2m_api.HttpResponse(404, "{}")

    monkeypatch.setattr(p2m_api, "_urllib_transport", transport)
    return calls


def run(argv):
    """main(argv) with stdout and stderr captured; an exception is returned, never raised."""
    out, err = io.StringIO(), io.StringIO()
    rc, exc = None, None
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = main(argv)
        except SystemExit as e:
            rc = e.code
        except Exception as e:  # noqa: BLE001 -- the attempt may fail after a plant ran; the rows read the marker
            exc = e
    return rc, out.getvalue(), err.getvalue(), exc


def files_under(p: Path) -> list:
    return sorted(str(q.relative_to(p)) for q in p.rglob("*")) if p.exists() else []


def lift(ws: Path, milestone_id: str, name: str | None, statement: str | None = None):
    argv = ["p2m", "lift", milestone_id, "--workspace", str(ws)]
    if name is not None:
        argv += ["--name", name]
    if statement is not None:
        argv += ["--statement", statement]
    return run(argv)


def attempt(ws: Path, milestone_id: str, name: str | None):
    argv = ["p2m", "attempt", milestone_id, "--no-submit", "--workspace", str(ws)]
    if name is not None:
        argv += ["--name", name]
    return run(argv)


def assert_refused(rc, out, err, what: str):
    assert rc == 10, f"exit {rc!r}, not 10 (INPUT_REFUSED)"
    assert out == ""
    assert err.startswith(REFUSED_PREFIX), err[:200]
    assert what in err


# The plants. Each one's only act is `open(<marker>, "w").close()`, a relative name, so the marker lands in the row's
# own tmp_path (the current folder).
def plant_call(marker: str) -> str:
    return 'open("' + marker + '", "w").close()'


STATEMENT_PLANT = ("theorem solution : True := by\n"
                   '""";' + plant_call("MARK_stmt") + ';"""\n'
                   "  trivial")                                   # the second line's shape ends the docstring
NAME_PLANT = 'N"+str(' + plant_call("MARK_name") + ')+"'         # a name with a quote
ID_PLANT = 'm1"+str(' + plant_call("MARK_id") + ')+"'            # an id with a quote
ID_PLANT_NONAME = 'm2"+str(' + plant_call("MARK_id2") + ')+"'


# --------------------------------------------------------------------------------------------------------------------
# PL: the plants. Today each marker is written (or a family.py lands outside the workspace): the measurement of the
# finding, which until this RED was by reading only. After the fix: refused, nothing fetched, nothing written.
# --------------------------------------------------------------------------------------------------------------------

def test_PL_1_statement_ending_the_docstring_never_runs(tmp_path, monkeypatch):
    ws = tmp_path / "ws"
    fake_platform(monkeypatch, ws, STATEMENT_PLANT)
    rc_l, *_ = lift(ws, ID_OK, NAME_OK)
    attempt(ws, ID_OK, NAME_OK)
    assert not (tmp_path / "MARK_stmt").exists(), "the platform's statement ran as Python"
    assert rc_l == 0                                                # the statement is data: the lift itself stands


def test_PL_2_name_with_a_quote_refused_before_fetch(tmp_path, monkeypatch):
    ws = tmp_path / "ws"
    calls = fake_platform(monkeypatch, ws, STATEMENT_PLAIN)
    rc, out, err, _ = lift(ws, ID_OK, NAME_PLANT)
    attempt(ws, ID_OK, NAME_PLANT)
    assert not (tmp_path / "MARK_name").exists(), "the name ran as Python"
    assert calls == [], "the platform was asked before the name was checked"
    assert files_under(ws / "attempts") == []
    assert_refused(rc, out, err, repr(NAME_PLANT))


def test_PL_3_id_with_a_quote_refused_before_fetch(tmp_path, monkeypatch):
    ws = tmp_path / "ws"
    calls = fake_platform(monkeypatch, ws, STATEMENT_PLAIN)
    rc, out, err, _ = lift(ws, ID_PLANT, "Mid")
    attempt(ws, ID_PLANT, "Mid")
    assert not (tmp_path / "MARK_id").exists(), "the milestone id ran as Python"
    assert calls == []
    assert files_under(ws / "attempts") == []
    assert_refused(rc, out, err, repr(ID_PLANT))


def _outside_cases(tmp_path):
    """name -> the folder that name resolves to today, all inside tmp_path; the linked one is made here."""
    ws = tmp_path / "ws"
    (ws / "attempts").mkdir(parents=True, exist_ok=True)
    (tmp_path / "outside_link").mkdir(exist_ok=True)
    (ws / "attempts" / "LinkOut").symlink_to(tmp_path / "outside_link", target_is_directory=True)
    return ws, {
        "absolute": (str(tmp_path / "outside_abs" / "lift"), tmp_path / "outside_abs" / "lift"),
        "climbing": ("../../outside_climb", tmp_path / "outside_climb"),
        "linked": ("LinkOut", tmp_path / "outside_link"),
    }


@pytest.mark.parametrize("case", ["absolute", "climbing", "linked"])
def test_PL_4_lift_never_writes_outside_attempts(tmp_path, monkeypatch, case):
    ws, cases = _outside_cases(tmp_path)
    name, lands = cases[case]
    calls = fake_platform(monkeypatch, ws, STATEMENT_PLAIN)
    rc, out, err, _ = lift(ws, ID_OK, name)
    assert not (lands / "family.py").exists(), f"the lift wrote family.py outside attempts/ ({case})"
    assert calls == []
    assert_refused(rc, out, err, repr(name))


@pytest.mark.parametrize("case", ["absolute", "climbing", "linked"])
def test_PL_5_attempt_never_runs_a_family_outside_attempts(tmp_path, monkeypatch, case):
    ws, cases = _outside_cases(tmp_path)
    name, lands = cases[case]
    lands.mkdir(parents=True, exist_ok=True)
    marker = "MARK_run_" + case
    (lands / "family.py").write_text(plant_call(marker) + "\n")
    before = hashlib.sha256((lands / "family.py").read_bytes()).hexdigest()
    rc, out, err, _ = attempt(ws, ID_OK, name)
    assert not (tmp_path / marker).exists(), f"the attempt ran a family.py outside attempts/ ({case})"
    assert hashlib.sha256((lands / "family.py").read_bytes()).hexdigest() == before
    assert_refused(rc, out, err, repr(name))


# --------------------------------------------------------------------------------------------------------------------
# F1: the strict form, at the leaf (Workspace.scaffold_lift), for a name and for an id
# --------------------------------------------------------------------------------------------------------------------

BAD = {
    "empty": "", "leading-hyphen": "-x", "space": "a b", "trailing-space": "M9 ", "dot": ".", "dotdot": "..",
    "dotted": "a.b", "slash": "a/b", "backslash": "a\\b", "newline": "a\n", "dquote": 'a"b', "squote": "a'b",
    "non-ascii": "été", "too-long": "a" * (FORM_MAX + 1),
}
GOOD = {"M9": "M9", "mile9": "mile9", "hyphen-underscore": "M-1_x", "leading-digit": "9abc",
        "leading-underscore": "_x", "at-the-bound": "a" * FORM_MAX}


@pytest.mark.parametrize("key", sorted(BAD))
def test_F1_1_scaffold_refuses_a_name_outside_the_form(tmp_path, key):
    ws = Workspace(root=tmp_path / "ws")
    ws.ensure_layout()
    with pytest.raises(ValueError):
        ws.scaffold_lift(ID_OK, STATEMENT_PLAIN, name=BAD[key])
    assert files_under(tmp_path / "ws" / "attempts") == []
    assert sorted(p.name for p in (tmp_path / "ws").iterdir()) == sorted(
        ["Definitions", "Theorems", "Solutions", "attempts", ".gitignore"])


@pytest.mark.parametrize("key", sorted(BAD))
def test_F1_2_scaffold_refuses_an_id_outside_the_form(tmp_path, key):
    ws = Workspace(root=tmp_path / "ws")
    ws.ensure_layout()
    with pytest.raises(ValueError):
        ws.scaffold_lift(BAD[key], STATEMENT_PLAIN, name=NAME_OK)
    assert files_under(tmp_path / "ws" / "attempts") == []


@pytest.mark.parametrize("key", sorted(GOOD))
def test_F1_3_scaffold_accepts_the_form(tmp_path, key):
    ws = Workspace(root=tmp_path / "ws")
    ws.ensure_layout()
    fam = ws.scaffold_lift(GOOD[key], STATEMENT_PLAIN, name=GOOD[key])
    assert fam == tmp_path / "ws" / "attempts" / GOOD[key] / "family.py"
    compile(fam.read_text(encoding="utf-8"), str(fam), "exec")


# --------------------------------------------------------------------------------------------------------------------
# C: each caller of scaffold_lift and of the attempt's path (cli.py: cmd_p2m_lift, cmd_p2m_attempt; the MCP tools
# p2m_lift and p2m_attempt, through the command line; Workspace.scaffold_lift for a library caller: F1 above)
# --------------------------------------------------------------------------------------------------------------------

def test_C_1_cli_lift_with_statement_refuses_a_bad_name(tmp_path):
    ws = tmp_path / "ws"
    rc, out, err, _ = lift(ws, ID_OK, "a b", statement=STATEMENT_PLAIN)
    assert files_under(ws / "attempts") == [], "the command line's lift wrote with a name outside the form"
    assert_refused(rc, out, err, repr("a b"))


def test_C_2_cli_lift_with_statement_refuses_a_bad_id(tmp_path):
    ws = tmp_path / "ws"
    rc, out, err, _ = lift(ws, "m 1", NAME_OK, statement=STATEMENT_PLAIN)
    assert files_under(ws / "attempts") == [], "the command line's lift wrote with an id outside the form"
    assert_refused(rc, out, err, repr("m 1"))


def test_C_3_cli_attempt_refuses_a_bad_id_when_no_name_is_given(tmp_path):
    """The attempt's default name is M<id>: an id outside the form never becomes a path, nor runs one."""
    ws = tmp_path / "ws"
    d = ws / "attempts" / ("M" + ID_PLANT_NONAME)
    d.mkdir(parents=True)
    (d / "family.py").write_text(plant_call("MARK_id2_run") + "\n")
    rc, out, err, _ = attempt(ws, ID_PLANT_NONAME, None)
    assert not (tmp_path / "MARK_id2_run").exists(), "the attempt ran attempts/M<id>/family.py for a bad id"
    assert_refused(rc, out, err, repr(ID_PLANT_NONAME))


def _mcp():
    pytest.importorskip("mcp")
    import telperion.mcp_server as srv
    return srv


def test_C_4_mcp_lift_refuses_a_bad_name_before_fetch(tmp_path, monkeypatch):
    srv = _mcp()
    ws = tmp_path / "home" / "prove2me_workspace"
    calls = fake_platform(monkeypatch, ws, STATEMENT_PLAIN)
    text = srv.p2m_lift(ID_OK, name=NAME_PLANT)
    assert files_under(ws / "attempts") == [], "the MCP lift wrote with a name outside the form"
    assert calls == []
    assert text.startswith(REFUSED_PREFIX), text[:200]


def test_C_5_mcp_lift_refuses_a_bad_id_before_fetch(tmp_path, monkeypatch):
    srv = _mcp()
    ws = tmp_path / "home" / "prove2me_workspace"
    calls = fake_platform(monkeypatch, ws, STATEMENT_PLAIN)
    text = srv.p2m_lift(ID_PLANT, name="Mid")
    assert files_under(ws / "attempts") == [], "the MCP lift wrote with an id outside the form"
    assert calls == []
    assert text.startswith(REFUSED_PREFIX), text[:200]


def test_C_6_mcp_attempt_refuses_a_bad_name(tmp_path):
    srv = _mcp()
    d = tmp_path / "home" / "prove2me_workspace" / "attempts" / "old lift"
    d.mkdir(parents=True)
    (d / "family.py").write_text(plant_call("MARK_mcp_run") + "\n")
    try:
        text = srv.p2m_attempt(ID_OK, name="old lift", no_submit=True)
    except Exception as e:  # noqa: BLE001 -- `_cli` does not catch; the planted file may run and then fail
        text = "raised " + type(e).__name__
    assert not (tmp_path / "MARK_mcp_run").exists(), "the MCP attempt ran a family.py under a name outside the form"
    assert text.startswith(REFUSED_PREFIX), text[:200]


# --------------------------------------------------------------------------------------------------------------------
# OLD: a lift scaffolded before the fix, under a name outside the form, is left as it is; the attempt refuses it by
# name, with the reason, and does not run it
# --------------------------------------------------------------------------------------------------------------------

def test_OLD_1_attempt_refuses_an_old_lift_by_name_and_leaves_it(tmp_path):
    ws = tmp_path / "ws"
    d = ws / "attempts" / "old lift"
    d.mkdir(parents=True)
    (d / "family.py").write_text(plant_call("MARK_old") + "\n")
    before = hashlib.sha256((d / "family.py").read_bytes()).hexdigest()
    rc, out, err, _ = attempt(ws, ID_OK, "old lift")
    assert not (tmp_path / "MARK_old").exists(), "the attempt ran an old lift under a name outside the form"
    assert hashlib.sha256((d / "family.py").read_bytes()).hexdigest() == before, "the old lift was changed"
    assert_refused(rc, out, err, "the name 'old lift'")
    assert err.count("\n") == 1, "one status line"


# --------------------------------------------------------------------------------------------------------------------
# F2: the statement is DATA beside family.py; family.py quotes nothing of it
# --------------------------------------------------------------------------------------------------------------------

def _lift_rich(tmp_path, monkeypatch, statement=STATEMENT_RICH):
    ws = tmp_path / "ws"
    calls = fake_platform(monkeypatch, ws, statement)
    rc, out, err, exc = lift(ws, ID_OK, NAME_OK)
    assert (rc, exc) == (0, None), (rc, err[:200], exc)
    assert [m for m, _ in calls] == ["GET"] and calls[0][1].endswith("/theorems/" + ID_OK)
    return ws / "attempts" / NAME_OK


def _load(fam: Path):
    spec = importlib.util.spec_from_file_location("p2m_lift_row_" + hashlib.md5(str(fam).encode()).hexdigest(), fam)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_F2_1_statement_is_a_data_file_beside_family_py(tmp_path, monkeypatch):
    d = _lift_rich(tmp_path, monkeypatch)
    data = [p for p in d.iterdir() if p.name != "family.py" and p.is_file()
            and p.read_bytes() == STATEMENT_RICH.encode("utf-8")]
    assert len(data) == 1, "no file beside family.py holds the platform's statement byte for byte"
    assert data[0].name in (d / "family.py").read_text(encoding="utf-8"), "family.py does not name its data file"


def test_F2_2_family_py_quotes_nothing_of_the_statement(tmp_path, monkeypatch):
    d = _lift_rich(tmp_path, monkeypatch)
    text = (d / "family.py").read_text(encoding="utf-8")
    assert "q7Zplatformtoken" not in text, "family.py's source holds the platform's text"


def test_F2_3_a_statement_with_a_backslash_still_loads_byte_for_byte(tmp_path, monkeypatch):
    stmt = "theorem solution : (1 : ℚ) = 1 -- a\\xb and \\N"
    d = _lift_rich(tmp_path, monkeypatch, statement=stmt)
    mod = _load(d / "family.py")
    assert mod.FORMAL_STATEMENT.encode("utf-8") == stmt.encode("utf-8")


# --------------------------------------------------------------------------------------------------------------------
# F3 and F4: the server says the attempt executes the file; `--` before the two tools' positionals
# --------------------------------------------------------------------------------------------------------------------

def _server_texts():
    tree = ast.parse(MCP_SERVER.read_text(encoding="utf-8"))
    docs = {n.name: ast.get_docstring(n) or "" for n in tree.body if isinstance(n, ast.FunctionDef)}
    instructions = None
    for n in ast.walk(tree):
        if isinstance(n, ast.Call) and getattr(n.func, "id", None) == "FastMCP":
            for kw in n.keywords:
                if kw.arg == "instructions":
                    instructions = ast.literal_eval(kw.value)
    return docs, instructions


def _says_executes(text: str) -> bool:
    return "executes" in text.lower() and "attempts/<name>/family.py" in text


def test_F3_1_attempt_tool_says_it_executes_the_file():
    docs, _ = _server_texts()
    assert _says_executes(docs["p2m_attempt"]), docs["p2m_attempt"]


def test_F3_2_lift_tool_says_the_attempt_executes_the_file():
    docs, _ = _server_texts()
    assert _says_executes(docs["p2m_lift"]), docs["p2m_lift"]


def test_F3_3_server_instructions_say_the_attempt_executes_the_file():
    """f-3, folded into bb's sentence on the seven tools (RULING_R1C_P2MLIFT_R5_SEVEN_TOOLS_bb): p2m_attempt EXECUTEs
    the caller's Python module, and that module is attempts/<name>/family.py."""
    _, instructions = _server_texts()
    text = " ".join((instructions or "").split())
    assert "p2m_attempt EXECUTE the caller's Python module" in text and "attempts/<name>/family.py" in text, text


def _says_builds(text: str) -> bool:
    """r-5 (bb, NOTE R1C-C52): the attempt BUILDS Lean text that includes the platform's statement and preamble, and
    fetches a build cache first: the two commands of prove2me/attempt.py's lake_build, in their order."""
    cache, build = "`lake exe cache get`", "`lake build`"
    return ("builds" in text.lower() and "formal_statement" in text and "preamble" in text
            and cache in text and build in text and text.index(cache) < text.index(build))


def test_R_5_1_attempt_tool_says_it_builds_the_platforms_text():
    docs, _ = _server_texts()
    assert _says_builds(docs["p2m_attempt"]), docs["p2m_attempt"]


# bb's words for the instructions, in their order (RULING_R1C_P2MLIFT_R5_INSTRUCTIONS_bb ac4e0bef, extended by
# RULING_R1C_P2MLIFT_R5_SEVEN_TOOLS_bb abd9aea6). A tool the table below marks yes in either column has its clause.
INSTRUCTION_WORDS = (
    "prove_kernel alone gives a kernel check (of one goal).",
    "p2m_attempt also runs a Lean build, after fetching a build cache, of text that includes the platform's statement "
    "and preamble, as a gate before it submits: that build is not a kernel check by this tool.",
    "certify_family, emit_family, diff_family, margins, relax and p2m_attempt EXECUTE the caller's Python module, and "
    "verify_project runs the scripts its manifest names, each with this user's rights: what that code starts is not "
    "this tool's doing and is not checked by it.",
    "No other tool starts Lean or runs the caller's code: the Lean they return is emitted, not yet checked.",
    "Do not report it as verified or proved until it has been built with Lean.",
)


def test_R_5_2_server_instructions_say_the_attempt_builds_in_bbs_words():
    _, instructions = _server_texts()
    text = " ".join((instructions or "").split())
    at = [text.find(w) for w in INSTRUCTION_WORDS]
    assert all(i >= 0 for i in at) and at == sorted(at), list(zip(INSTRUCTION_WORDS, at))


def test_R_5_3_server_instructions_no_longer_say_alone_runs_lean_or_no_other_tool_builds():
    """bb's rulings on r-5: "alone runs Lean" and the bare "no other tool builds" are gone."""
    _, instructions = _server_texts()
    text = " ".join((instructions or "").split()).lower()
    assert instructions is not None and "alone runs lean" not in text and "no other tool builds" not in text


# --------------------------------------------------------------------------------------------------------------------
# T: the 23 MCP tools, by reading main 08c78025 (WORD R1C-C55..C57; lines are main's): does the tool's path start
# Lean, the build tool or the comparator by Telperion's own code; does it run the caller's own module or scripts
# (which may do anything); where read. The instructions' sentence rests on this table; the completeness row keeps it
# whole.
# --------------------------------------------------------------------------------------------------------------------

TOOLS = {
    # name: (starts Lean or a build, runs the caller's code, where read)
    "polya_probe": (False, False, "mcp_server _refused, cli.cmd_probe -> certify (sympy)"),
    "diagnose": (False, False, "mcp_server: _refused runs first and refuses ':', so cmd_diagnose's _load is "
                               "unreachable"),
    "prove_goal": (False, False, "prove.prove_goal (Door A): certify and emit only"),
    "prove_kernel": (True, False, "mcp_kernel.py:175 anyio.open_process(argv or WORKER_ARGV, ...) -> kernel_prove_json "
                                  "-> KernelPipeline.prove (kernel/pipeline.py:675) -> checks/build.py "
                                  "-> checks/lean_run.py:140 subprocess.Popen"),
    "audit_lean": (False, False, "audit.audit_lean_text: a text scan"),
    "discharge_goal": (False, False, "tactic.discharge with kernel False: the _discharge_v2 branch is not taken"),
    "certify_family": (False, True, "cli.py:59 modspec.loader.exec_module(mod), the family, via cmd_certify"),
    "emit_family": (False, True, "cli.py:59 exec_module via _resolve_emit: family, profile, validation; emit; freeze"),
    "diff_family": (False, True, "cli.py:59 exec_module via _resolve_emit; diff_frozen"),
    "init_project": (False, False, "scaffold.init_project: writes files only"),
    "verify_project": (False, True, "cli.py:182 subprocess.run([sys.executable, <manifest script>, '--check'])"),
    "margins": (False, True, "cli.py:59 exec_module via cmd_margins; margins.margin_report"),
    "ties": (False, False, "parse_goal; margins.tie_faces"),
    "hunt": (False, False, "parse_goal; hunt"),
    "relax": (False, True, "cli.py:59 exec_module via cmd_relax; relax"),
    "p2m_triage": (False, False, "the platform's API (urllib); triage"),
    "p2m_lift": (False, False, "the platform's API; Workspace.scaffold_lift writes files"),
    "p2m_attempt": (True, True, "cli.py:1454 spec.loader.exec_module(mod), family.py; prove2me/attempt.py:121 "
                                "runner(['lake', 'exe', 'cache', 'get']), :123 runner(['lake', 'build'])"),
    "p2m_status": (False, False, "the ledger, read"),
    "p2m_coverage": (False, False, "imports Telperion's own emit* modules; the registry"),
    "read_manifest": (False, False, "reads manifest.json only"),
    "mission_status": (False, False, "the missions registry, read"),
    "mission_open_leaves": (False, False, "the missions registry, read"),
}


def _registered_tools() -> set:
    out = set()
    for path in (MCP_SERVER, ROOT / "src" / "telperion" / "mcp_kernel.py"):
        for n in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and any(
                    ast.unparse(d) in ("mcp.tool()", "mcp.tool") or ast.unparse(d).startswith("mcp.tool(")
                    for d in n.decorator_list):
                out.add(n.name)
    return out


def test_T_1_the_tool_table_is_complete_and_its_lean_starters_are_named():
    """A tool added (or removed) later cannot leave the instructions' sentence false in silence: every registered tool
    is in the table, and every tool marked yes in EITHER column is named in the instructions."""
    assert _registered_tools() == set(TOOLS), sorted(_registered_tools() ^ set(TOOLS))
    _, instructions = _server_texts()
    marked = sorted(t for t, (lean, caller, _) in TOOLS.items() if lean or caller)
    assert [t for t in marked if t not in (instructions or "")] == []


# One clause in each of the seven docstrings (bb: "each of the seven says the same of itself in one clause").
RUNS_CALLER_CODE = {t: (
    "runs the scripts its manifest names" if t == "verify_project"
    else "EXECUTES attempts/<name>/family.py" if t == "p2m_attempt"
    else "EXECUTES the caller's Python module") for t, (_, caller, _) in TOOLS.items() if caller}
CLAUSE_TAIL = "with this user's rights: what that code starts is not this tool's doing and is not checked by it."


@pytest.mark.parametrize("tool", sorted(RUNS_CALLER_CODE))
def test_D_1_each_tool_that_runs_the_callers_code_says_so_in_its_docstring(tool):
    docs, _ = _server_texts()
    doc = " ".join(docs[tool].split())
    assert RUNS_CALLER_CODE[tool] in doc and CLAUSE_TAIL in doc, doc


# --------------------------------------------------------------------------------------------------------------------
# Q-1 and Q-2: bb's ruling (RULING_R1C_P2MLIFT_Q1_Q2_bb)
# --------------------------------------------------------------------------------------------------------------------

def test_Q1_1_a_workspace_whose_attempts_folder_is_a_link_is_refused(tmp_path):
    """Q-1: attempts/ itself a symbolic link: refused at the lift and at the attempt, before anything is written or
    loaded. (The workspace root's own components are the person's choice and are not checked.)"""
    ws = tmp_path / "ws"
    ws.mkdir()
    elsewhere = tmp_path / "elsewhere"
    (elsewhere / NAME_OK).mkdir(parents=True)
    (elsewhere / NAME_OK / "family.py").write_text(plant_call("MARK_attempts_link") + "\n")
    (elsewhere / NAME_OK / STATEMENT_FILE).write_bytes(STATEMENT_PLAIN.encode("utf-8"))
    (ws / "attempts").symlink_to(elsewhere, target_is_directory=True)
    before = files_under(elsewhere)
    rc_l, out_l, err_l, _ = lift(ws, ID_OK, "N1", statement=STATEMENT_PLAIN)
    rc_a, out_a, err_a, _ = attempt(ws, ID_OK, NAME_OK)
    assert not (tmp_path / "MARK_attempts_link").exists(), "the attempt ran a family.py through a linked attempts/"
    assert files_under(elsewhere) == before, "the lift wrote through a linked attempts/"
    assert_refused(rc_l, out_l, err_l, "attempts/ is a symbolic link")
    assert_refused(rc_a, out_a, err_a, "attempts/ is a symbolic link")


OLD_LAYOUT_WORDS = ("scaffolded by an earlier version", "wrote the platform's text into the Python file",
                    "read the file", "lift again under a new name")


def test_Q2_1_an_old_layout_lift_under_a_good_name_is_refused_before_loading(tmp_path):
    """Q-2 (ii): family.py with no statement data file beside it is the OLD layout; refused before the load, with no
    override; the folder is left untouched."""
    ws = tmp_path / "ws"
    d = ws / "attempts" / NAME_OK
    d.mkdir(parents=True)
    (d / "family.py").write_text(plant_call("MARK_old_layout") + "\n")
    before = {p: hashlib.sha256((d / p).read_bytes()).hexdigest() for p in files_under(d)}
    rc, out, err, _ = attempt(ws, ID_OK, NAME_OK)
    assert not (tmp_path / "MARK_old_layout").exists(), "the attempt ran an old-layout lift"
    assert {p: hashlib.sha256((d / p).read_bytes()).hexdigest() for p in files_under(d)} == before
    assert_refused(rc, out, err, "attempts/" + NAME_OK)
    assert all(w in err for w in OLD_LAYOUT_WORDS), err
    assert err.count("\n") == 1


def test_Q2_2_attempt_tool_says_the_old_layout_is_refused_and_what_that_is_not():
    """Q-2 (i): the attempt tool's docstring says it plainly, and does not overstate: a layout check, not a judgement
    that a file is safe."""
    docs, _ = _server_texts()
    doc = " ".join(docs["p2m_attempt"].split())
    assert "scaffolded by an earlier version" in doc and "not a judgement that a file is safe" in doc, doc


def _argv_of(monkeypatch, srv, call):
    seen = []
    monkeypatch.setattr(srv, "_cli", lambda args: (seen.append(list(args)), (0, ""))[1])
    call()
    assert len(seen) == 1
    return seen[0]


def test_F4_1_lift_tool_puts_double_dash_before_the_id(monkeypatch):
    srv = _mcp()
    argv = _argv_of(monkeypatch, srv, lambda: srv.p2m_lift(ID_OK, name=NAME_OK))
    assert argv[-2:] == ["--", ID_OK], argv
    assert "--name" in argv and argv.index("--name") < argv.index("--")


def test_F4_2_attempt_tool_puts_double_dash_before_the_id(monkeypatch):
    srv = _mcp()
    argv = _argv_of(monkeypatch, srv, lambda: srv.p2m_attempt(ID_OK, name=NAME_OK, no_submit=True,
                                                             explanation="x"))
    assert argv[-2:] == ["--", ID_OK], argv
    assert all(argv.index(o) < argv.index("--") for o in ("--name", "--no-submit", "--explanation"))


# --------------------------------------------------------------------------------------------------------------------
# R: bb's conditions for GREEN (READ_R1C_P2MLIFT_RED_9a8263ad_bb, r-1 to r-4)
# --------------------------------------------------------------------------------------------------------------------

# r-1: the value in a refusal line is its repr cut at REPR_MAX characters, with the full length given.
REPR_MAX = 200
BIG = "a" * 1_000_000


@pytest.mark.parametrize("door", ["lift", "attempt"])
def test_R_1_the_refusal_line_is_bounded(tmp_path, door):
    ws = tmp_path / "ws"
    if door == "lift":
        rc, out, err, exc = lift(ws, ID_OK, BIG, statement=STATEMENT_PLAIN)
    else:
        rc, out, err, exc = attempt(ws, ID_OK, BIG)
    assert exc is None, repr(exc)[:200]
    assert_refused(rc, out, err, "(1000000 characters)")
    assert err.count("\n") == 1 and len(err) <= 3 * REPR_MAX, len(err)


# r-2: the refusal for an old lift says how to go on.
def test_R_2_old_lift_refusal_says_how_to_go_on(tmp_path):
    ws = tmp_path / "ws"
    d = ws / "attempts" / "old lift"
    d.mkdir(parents=True)
    (d / "family.py").write_text(plant_call("MARK_old2") + "\n")
    rc, out, err, _ = attempt(ws, ID_OK, "old lift")
    assert not (tmp_path / "MARK_old2").exists(), "the attempt ran an old lift under a name outside the form"
    assert_refused(rc, out, err, "the name 'old lift'")
    assert "the folder is left as it is" in err and "rename it to a name of the form" in err, err


# r-3: the data file's name is fixed, and it is written and read with no newline translation.
STATEMENT_FILE = "formal_statement.txt"


def test_R_3_1_the_data_file_name_is_fixed(tmp_path):
    ws = Workspace(root=tmp_path / "ws")
    ws.ensure_layout()
    for mid, name, stmt in (("mile1", "A1", STATEMENT_PLAIN), ("mile-2", "B_2", STATEMENT_RICH)):
        fam = ws.scaffold_lift(mid, stmt, name=name)
        assert (fam.parent / STATEMENT_FILE).read_bytes() == stmt.encode("utf-8"), name
        assert sorted(p.name for p in fam.parent.iterdir()) == sorted(["family.py", STATEMENT_FILE])


def test_R_3_2_carriage_returns_survive_both_ways(tmp_path):
    stmt = "theorem solution : True\r  -- a lone CR\r\n  -- and a CRLF\n"
    ws = Workspace(root=tmp_path / "ws")
    ws.ensure_layout()
    fam = ws.scaffold_lift(ID_OK, stmt, name=NAME_OK)
    assert (fam.parent / STATEMENT_FILE).read_bytes() == stmt.encode("utf-8")
    assert _load(fam).FORMAL_STATEMENT.encode("utf-8") == stmt.encode("utf-8")


# r-4: the folder is checked on the REAL path: a direct child of attempts/ and not a symbolic link, at the lift and
# again at the attempt, before the file is loaded.
def _alias(tmp_path):
    ws = tmp_path / "ws"
    real = ws / "attempts" / "Real"
    real.mkdir(parents=True)
    (ws / "attempts" / "Alias").symlink_to(real, target_is_directory=True)
    return ws, real


def test_R_4_1_lift_refuses_a_linked_folder_even_inside_attempts(tmp_path):
    ws, real = _alias(tmp_path)
    rc, out, err, _ = lift(ws, ID_OK, "Alias", statement=STATEMENT_PLAIN)
    assert files_under(real) == [], "the lift wrote through a symbolic link"
    assert_refused(rc, out, err, "the name 'Alias'")


def test_R_4_2_attempt_refuses_a_linked_folder_even_inside_attempts(tmp_path):
    ws, real = _alias(tmp_path)
    (real / "family.py").write_text(plant_call("MARK_alias") + "\n")
    rc, out, err, _ = attempt(ws, ID_OK, "Alias")
    assert not (tmp_path / "MARK_alias").exists(), "the attempt ran a family.py through a symbolic link"
    assert_refused(rc, out, err, "the name 'Alias'")


def test_R_4_3_attempt_refuses_a_linked_family_py(tmp_path):
    """The lane's addition to r-4 (for bb's ruling): family.py itself a symbolic link to a file outside attempts/."""
    ws = tmp_path / "ws"
    d = ws / "attempts" / NAME_OK
    d.mkdir(parents=True)
    outside = tmp_path / "outside_file.py"
    outside.write_text(plant_call("MARK_linkfile") + "\n")
    (d / "family.py").symlink_to(outside)
    rc, out, err, _ = attempt(ws, ID_OK, NAME_OK)
    assert not (tmp_path / "MARK_linkfile").exists(), "the attempt ran a family.py that is a symbolic link"
    assert_refused(rc, out, err, "family.py")


def test_Q3_1_attempt_refuses_a_linked_data_file_before_loading(tmp_path):
    """Q-3 (RULING_R1C_P2MLIFT_Q3_Q4_bb): before family.py is loaded, both of the lift's files must be regular files,
    not links (family.py's is R-4-3). A data file that is a link to an outside file is refused; family.py, which holds
    the marker, is not loaded, and the outside file is unchanged."""
    ws = tmp_path / "ws"
    d = ws / "attempts" / NAME_OK
    d.mkdir(parents=True)
    (d / "family.py").write_text(plant_call("MARK_linked_data") + "\n")
    outside = tmp_path / "outside_statement.txt"
    outside.write_bytes(STATEMENT_PLAIN.encode("utf-8"))
    (d / STATEMENT_FILE).symlink_to(outside)
    rc, out, err, _ = attempt(ws, ID_OK, NAME_OK)
    assert not (tmp_path / "MARK_linked_data").exists(), "the attempt loaded a lift whose data file is a link"
    assert outside.read_bytes() == STATEMENT_PLAIN.encode("utf-8")
    assert_refused(rc, out, err, STATEMENT_FILE)


# --------------------------------------------------------------------------------------------------------------------
# W: the lift's two writes (WORD R1C-C59, the Lead's probe on the second staging): each file is CREATED, exclusively and
# without following a link, so a lift never overwrites a file and never writes through a link, even one that appears
# between the checks and the write; and a lift that stops part way is refused at the attempt, by name.
# --------------------------------------------------------------------------------------------------------------------


ORIGINAL = b"the link's target, not the platform's text\n"


def _folder_with(tmp_path, kind: str):
    """ws/attempts/M1 exists with no family.py; formal_statement.txt there is a link to a file outside the workspace
    (kind "link") or a regular file holding other text (kind "file"). Returns (ws, the file whose bytes must not
    change)."""
    ws = tmp_path / "ws"
    d = ws / "attempts" / "M1"
    d.mkdir(parents=True)
    if kind == "link":
        target = tmp_path / "outside_target.txt"
        target.write_bytes(ORIGINAL)
        (d / STATEMENT_FILE).symlink_to(target)
        return ws, target
    (d / STATEMENT_FILE).write_bytes(ORIGINAL)
    return ws, d / STATEMENT_FILE


@pytest.mark.parametrize("kind", ["link", "file"])
def test_W_1_the_leaf_never_writes_the_data_file_through_a_link_or_over_a_file(tmp_path, kind):
    ws, keep = _folder_with(tmp_path, kind)
    w = Workspace(root=ws)
    w.ensure_layout()
    raised = None
    try:
        w.scaffold_lift("mile1", STATEMENT_PLAIN, name="M1")
    except Exception as exc:  # noqa: BLE001 -- the row reads what was raised after the bytes
        raised = exc
    assert keep.read_bytes() == ORIGINAL, f"the lift wrote the platform's text into the {kind}"
    assert not (ws / "attempts" / "M1" / "family.py").exists()
    from telperion.prove2me.workspace import LiftRefused
    assert isinstance(raised, LiftRefused), repr(raised)


@pytest.mark.parametrize("kind", ["link", "file"])
def test_W_2_the_door_refuses_a_lift_into_a_folder_holding_a_data_file(tmp_path, kind):
    ws, keep = _folder_with(tmp_path, kind)
    rc, out, err, _ = lift(ws, ID_OK, "M1", statement=STATEMENT_PLAIN)
    assert keep.read_bytes() == ORIGINAL, f"the lift wrote the platform's text into the {kind}"
    assert not (ws / "attempts" / "M1" / "family.py").exists()
    assert_refused(rc, out, err, STATEMENT_FILE)


def _recording_open(monkeypatch, before=None, fail_on=None):
    """A fake for os.open (patched on the os module, so it holds whatever module calls it) that records (file name,
    flags), runs `before(path)` first (to make a link appear between the checks and the write) and raises
    `fail_on[name]` for that name; every other call passes through unchanged."""
    real = os.open
    seen = []

    def fake(path, flags, mode=0o777, *a, **k):
        name = os.path.basename(os.fspath(path))
        seen.append((name, flags))
        if before is not None:
            before(path)
        if fail_on and name in fail_on:
            raise fail_on[name]
        return real(path, flags, mode, *a, **k)

    monkeypatch.setattr(os, "open", fake)
    return seen


def test_W_3_both_files_are_created_exclusively_without_following_a_link(tmp_path, monkeypatch):
    seen = _recording_open(monkeypatch)
    w = Workspace(root=tmp_path / "ws")
    w.ensure_layout()
    w.scaffold_lift(ID_OK, STATEMENT_PLAIN, name=NAME_OK)
    want = os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_WRONLY
    flags = {n: f for n, f in seen if n in (STATEMENT_FILE, "family.py")}
    assert set(flags) == {STATEMENT_FILE, "family.py"}, seen
    assert all(f & want == want for f in flags.values()), flags


@pytest.mark.parametrize("victim", [STATEMENT_FILE, "family.py"])
def test_W_4_a_link_that_appears_after_the_checks_is_not_written_through(tmp_path, monkeypatch, victim):
    """The checks pass; a link to an outside file appears at `victim` just before its write (a fake os.open makes it);
    the exclusive, no-follow create refuses it and the outside file is unchanged."""
    target = tmp_path / "outside_race.txt"
    target.write_bytes(ORIGINAL)

    def before(path):
        if os.path.basename(os.fspath(path)) == victim and not os.path.lexists(path):
            os.symlink(target, path)

    _recording_open(monkeypatch, before=before)
    w = Workspace(root=tmp_path / "ws")
    w.ensure_layout()
    raised = None
    try:
        w.scaffold_lift(ID_OK, STATEMENT_PLAIN, name=NAME_OK)
    except Exception as exc:  # noqa: BLE001
        raised = exc
    assert target.read_bytes() == ORIGINAL, f"the lift wrote through a link that appeared at {victim}"
    from telperion.prove2me.workspace import LiftRefused
    assert isinstance(raised, LiftRefused), repr(raised)


def test_W_5_control_a_lift_into_an_existing_empty_folder_as_before(tmp_path):
    ws = Workspace(root=tmp_path / "ws")
    ws.ensure_layout()
    (tmp_path / "ws" / "attempts" / NAME_OK).mkdir()
    fam = ws.scaffold_lift(ID_OK, STATEMENT_RICH, name=NAME_OK)
    assert sorted(p.name for p in fam.parent.iterdir()) == sorted(["family.py", STATEMENT_FILE])
    assert _load(fam).FORMAL_STATEMENT.encode("utf-8") == STATEMENT_RICH.encode("utf-8")


def test_W_6_a_lift_that_stops_part_way_leaves_the_data_file_alone_and_is_refused_by_name(tmp_path, monkeypatch):
    """family.py's create fails after the data file was written (a fake os.open raises OSError for it). What remains
    is the data file alone, holding the statement; the attempt refuses that folder as an INCOMPLETE lift, by name,
    and a second lift into it is refused (it never overwrites)."""
    import errno
    _recording_open(monkeypatch, fail_on={"family.py": OSError(errno.ENOSPC, "no space (a fake)")})
    ws = tmp_path / "ws"
    w = Workspace(root=ws)
    w.ensure_layout()
    raised = None
    try:
        w.scaffold_lift(ID_OK, STATEMENT_PLAIN, name=NAME_OK)
    except Exception as exc:  # noqa: BLE001
        raised = exc
    d = ws / "attempts" / NAME_OK
    assert isinstance(raised, OSError) and not isinstance(raised, FileExistsError), repr(raised)
    assert sorted(p.name for p in d.iterdir()) == [STATEMENT_FILE]
    assert (d / STATEMENT_FILE).read_bytes() == STATEMENT_PLAIN.encode("utf-8")
    rc, out, err, _ = attempt(ws, ID_OK, NAME_OK)
    assert_refused(rc, out, err, "attempts/" + NAME_OK)
    assert "incomplete" in err, err
    rc2, out2, err2, _ = lift(ws, ID_OK, NAME_OK, statement=STATEMENT_PLAIN)
    assert_refused(rc2, out2, err2, STATEMENT_FILE)
    assert sorted(p.name for p in d.iterdir()) == [STATEMENT_FILE]


# --------------------------------------------------------------------------------------------------------------------
# CT: controls. An ordinary lift and attempt work as before; the statement read back equals the platform's text
# byte for byte; the no-socket guard is live
# --------------------------------------------------------------------------------------------------------------------

def test_CT_1_ordinary_lift_then_attempt_as_before(tmp_path, monkeypatch):
    ws = tmp_path / "ws"
    calls = fake_platform(monkeypatch, ws, STATEMENT_PLAIN)
    rc, out, err, exc = lift(ws, ID_OK, NAME_OK)
    assert (rc, exc) == (0, None)
    assert len(calls) == 1
    fam = ws / "attempts" / NAME_OK / "family.py"
    text = fam.read_text(encoding="utf-8")
    edit = "target=lambda pt: x - x,"                  # the stub's own REPLACE line, edited as a person would
    assert text.count(edit) == 1
    fam.write_text(text.replace(edit, "target=lambda pt: x,"), encoding="utf-8")
    rc, out, err, exc = attempt(ws, ID_OK, NAME_OK)
    assert exc is None, repr(exc)
    assert rc == 0, out
    assert "DryRun  milestone=mile9 submission=-" in out
    rec = json.loads((ws / "telperion_ledger.jsonl").read_text().splitlines()[-1])
    assert (rec["milestone_id"], rec["verdict"]) == (ID_OK, "DryRun")


def test_CT_2_statement_read_back_equals_the_platforms_text(tmp_path, monkeypatch):
    d = _lift_rich(tmp_path, monkeypatch)
    mod = _load(d / "family.py")
    assert mod.FORMAL_STATEMENT.encode("utf-8") == STATEMENT_RICH.encode("utf-8")
    assert mod.MILESTONE_ID == ID_OK


def test_CT_3_the_no_socket_guard_is_live(no_socket):
    with pytest.raises(OSError, match="a socket was opened"):
        socket.create_connection(("127.0.0.1", 9))
    with pytest.raises(OSError, match="a socket was opened"):
        socket.getaddrinfo("localhost", 80)
    assert len(no_socket) == 2
    no_socket.clear()
