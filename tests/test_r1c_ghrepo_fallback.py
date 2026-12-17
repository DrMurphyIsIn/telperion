"""The GitHub repository helper fails closed (GHREPO_FALLBACK_NOTE v0.1; bb's FIT, f-1 to f-4).

`cli._gh_repo()` names the repository that `mission comparator-record` asks the hosting service about. It reads
GITHUB_REPOSITORY, then the origin remote of the current directory. When neither names a github.com repository it used
to return a FIXED owner/name, so the command sent its request about a repository the user never named: the default
path then refused with a false reason, and the `--log --job-id` path skipped its head-commit cross-check without a
word. Now the helper raises RepoUnknown (a ValueError), and the command stops before its first request: one line on
stderr, nothing on stdout, exit 1, no record.

Rules of these rows:
- f-2: no process is started. `cli._run_ok`, the one function that starts one on these paths, is replaced by a
  recorder that answers `git remote get-url origin` with a chosen value and every other command with None (as if the
  tool had failed). The recorder keeps every command, and each row asserts on them. As a belt, subprocess.Popen and
  os.system raise inside every sealed row.
- f-4: GITHUB_REPOSITORY is deleted inside every row: CI's runners set it.
- No real repository is named. Where a row needs a value, it is the made-up OWNER_NAME below.
- G-8 reads src/telperion/cli.py by path (bb f-3: on C-3's list of rows that read cli.py by path).
"""
from __future__ import annotations

import ast
import os
import re
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from telperion import cli
from telperion.missions.registry import load_campaign
from telperion.missions.schema import load_node
from telperion.missions.verify import grant_status

from test_missions_provenance import (  # noqa: F401  (the autouse fixture is used by name)
    GATE, _cli, _demo, _no_ambient_provenance, _open_with_proof,
)

ROOT = Path(__file__).resolve().parents[1]
CLI_PY = ROOT / "src" / "telperion" / "cli.py"
OWNER_NAME = "example-owner/example-repo"
ERROR_WORDS = "cannot determine the GitHub repository"


class Recorder:
    """Stands in for cli._run_ok: records each command, answers `git remote get-url origin` with `origin`."""

    def __init__(self, origin: str | None):
        self.origin = origin
        self.calls: list[list[str]] = []

    def __call__(self, cmd, **kw):
        self.calls.append([str(c) for c in cmd])
        if list(cmd[:4]) == ["git", "remote", "get-url", "origin"] and self.origin is not None:
            return SimpleNamespace(stdout=self.origin + "\n", stderr="", returncode=0)
        return None

    def gh(self) -> list[list[str]]:
        return [c for c in self.calls if c and c[0] == "gh"]


def _no_process(*a, **k):
    raise AssertionError(f"a process was started in a sealed row: {a!r}")


def _seal(monkeypatch, origin: str | None) -> Recorder:
    """f-2 and f-4: the recorder in place of _run_ok, no process at all, no GITHUB_REPOSITORY."""
    monkeypatch.delenv("GITHUB_REPOSITORY", raising=False)
    rec = Recorder(origin)
    monkeypatch.setattr(cli, "_run_ok", rec)
    monkeypatch.setattr(subprocess, "Popen", _no_process)
    monkeypatch.setattr(os, "system", _no_process)
    return rec


def _proved(tmp_path, slug: str, thm: str):
    """A granted (proved) node with its artifact on disk, as test_missions_provenance builds one."""
    mroot, croot = _demo(tmp_path)
    stmt = f"theorem {thm} : 5 = 5"
    _open_with_proof(croot, slug, stmt, f"{stmt} := by rfl\n")
    grant_status(load_campaign(croot), slug, **GATE)
    return mroot, croot


# ---------------------------------------------------------------- the helper
def test_G1_unknown_repository_raises(monkeypatch):
    """No environment value and no origin: today the FIXED fallback is returned; after, RepoUnknown."""
    rec = _seal(monkeypatch, None)
    with pytest.raises(ValueError) as e:
        cli._gh_repo()
    assert type(e.value).__name__ == "RepoUnknown"
    assert ERROR_WORDS in str(e.value) and "of the current directory" in str(e.value)
    assert rec.calls == [["git", "remote", "get-url", "origin"]]


def test_G2_an_origin_not_on_github_raises(monkeypatch):
    _seal(monkeypatch, "https://gitlab.example/example-owner/example-repo.git")
    with pytest.raises(ValueError) as e:
        cli._gh_repo()
    assert type(e.value).__name__ == "RepoUnknown" and ERROR_WORDS in str(e.value)


def test_G3_the_environment_value_wins(monkeypatch):
    rec = _seal(monkeypatch, None)
    monkeypatch.setenv("GITHUB_REPOSITORY", OWNER_NAME)
    assert cli._gh_repo() == OWNER_NAME
    assert rec.calls == []


@pytest.mark.parametrize("url", ["https://github.com/example-owner/example-repo.git",
                                 "git@github.com:example-owner/example-repo.git"], ids=["https", "ssh"])
def test_G4_a_github_origin_is_read(monkeypatch, url):
    _seal(monkeypatch, url)
    assert cli._gh_repo() == OWNER_NAME


# ---------------------------------------------------------------- the command
def test_G5_default_path_stops_before_any_request(tmp_path, monkeypatch, capsys):
    """P-1: today a request about the FIXED fallback is made and the refusal blames `gh`; after, no request."""
    mroot, croot = _proved(tmp_path, "N_cmp", "n_cmp")
    capsys.readouterr()
    rec = _seal(monkeypatch, None)
    rc = _cli(mroot, "comparator-record", "N_cmp", "--campaign", "demo", "--run-id", "42", "--theorem", "n_cmp")
    out, err = capsys.readouterr()
    n = len(rec.gh())
    assert n == 0, f"{n} request(s) to the hosting service recorded"      # counted, never printed: no name in a log
    assert rc == 1 and out == ""
    lines = err.strip().splitlines()
    assert len(lines) == 1 and lines[0].startswith(f"N_cmp: {ERROR_WORDS}"), lines
    assert load_node(croot / "nodes" / "N_cmp.toml").comparator is None


def test_G6_log_job_id_path_stops_before_any_request(tmp_path, monkeypatch, capsys):
    """P-3 (bb Q-2, strict): today the head-commit cross-check asks about the FIXED fallback and is skipped
    silently; after, no request and no record."""
    mroot, croot = _proved(tmp_path, "L_cmp", "l_cmp")
    log = tmp_path / "job.log"
    log.write_text("COMPARATOR PASS island=demo node=L_cmp theorem=l_cmp run=42 kernel=nanoda\n")
    capsys.readouterr()
    rec = _seal(monkeypatch, None)
    rc = _cli(mroot, "comparator-record", "L_cmp", "--campaign", "demo", "--run-id", "42", "--theorem", "l_cmp",
              "--log", str(log), "--head-sha", "a" * 40, "--job-id", "7")
    out, err = capsys.readouterr()
    n = len(rec.gh())
    assert n == 0, f"{n} request(s) to the hosting service recorded"
    assert rc == 1 and out == ""
    lines = err.strip().splitlines()
    assert len(lines) == 1 and lines[0].startswith(f"L_cmp: {ERROR_WORDS}"), lines
    assert load_node(croot / "nodes" / "L_cmp.toml").comparator is None


def test_G7_no_verify_path_is_unchanged(tmp_path, monkeypatch, capsys):
    """P-4 (control): --no-verify needs no repository; it records, with no request."""
    mroot, croot = _proved(tmp_path, "V_cmp", "v_cmp")
    rec = _seal(monkeypatch, None)
    rc = _cli(mroot, "comparator-record", "V_cmp", "--campaign", "demo", "--run-id", "42", "--theorem", "v_cmp",
              "--no-verify")
    assert rc == 0 and rec.gh() == [] and rec.calls == []
    assert load_node(croot / "nodes" / "V_cmp.toml").comparator.log_check == "skipped"


# ---------------------------------------------------------------- static
#: Owner/name-shaped constants in cli.py that are not a repository, each with its reason.
NOT_A_REPOSITORY = {"telperion.prove/3": "the prove output's schema id"}


def test_G8_no_owner_name_constant_in_cli():
    """bb f-3: reads src/telperion/cli.py by path. No string constant there has the owner/name form a repository has,
    beyond the named exceptions: the fallback's constant is gone (read by its FORM, so this file names nothing)."""
    shaped = re.compile(r"^[A-Za-z0-9][\w.-]*/[\w.-]+$")
    tree = ast.parse(CLI_PY.read_text(encoding="utf-8"))
    found = sorted({n.value for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, str) and shaped.match(n.value)})
    n = len([v for v in found if v not in NOT_A_REPOSITORY])
    assert n == 0, f"{n} owner/name-shaped constant(s) in {CLI_PY.relative_to(ROOT)}"      # counted, never printed
    assert set(NOT_A_REPOSITORY) <= set(found), "a named exception no longer occurs: remove it"


# ---------------------------------------------------------------- controls: the rows can see what they assert on
def test_PL1_the_recorder_sees_a_request_on_the_default_path(tmp_path, monkeypatch, capsys):
    """Control for G-5: with the helper patched to name a repository, the default path's request IS recorded."""
    mroot, _ = _proved(tmp_path, "P_cmp", "p_cmp")
    rec = _seal(monkeypatch, None)
    monkeypatch.setattr(cli, "_gh_repo", lambda: OWNER_NAME)
    assert _cli(mroot, "comparator-record", "P_cmp", "--campaign", "demo", "--run-id", "42",
                "--theorem", "p_cmp") == 1
    assert rec.gh() and all(OWNER_NAME in " ".join(c) for c in rec.gh()), rec.gh()


def test_PL2_stdout_is_observed_when_gh_is_unusable(tmp_path, monkeypatch, capsys):
    """Control for G-5's empty stdout: with the repository given, an unusable `gh` is refused ON STDOUT."""
    mroot, croot = _proved(tmp_path, "Q_cmp", "q_cmp")
    capsys.readouterr()
    _seal(monkeypatch, None)
    monkeypatch.setenv("GITHUB_REPOSITORY", OWNER_NAME)
    rc = _cli(mroot, "comparator-record", "Q_cmp", "--campaign", "demo", "--run-id", "42", "--theorem", "q_cmp")
    out = capsys.readouterr().out
    assert rc == 1 and "could not read the judge logs" in out
    assert load_node(croot / "nodes" / "Q_cmp.toml").comparator is None


def test_PL3_the_recorder_sees_the_head_check_request(tmp_path, monkeypatch, capsys):
    """Control for G-6: with the helper patched, the --log --job-id path's head-commit request IS recorded."""
    mroot, _ = _proved(tmp_path, "R_cmp", "r_cmp")
    log = tmp_path / "job.log"
    log.write_text("COMPARATOR PASS island=demo node=R_cmp theorem=r_cmp run=42 kernel=nanoda\n")
    rec = _seal(monkeypatch, None)
    monkeypatch.setattr(cli, "_gh_repo", lambda: OWNER_NAME)
    _cli(mroot, "comparator-record", "R_cmp", "--campaign", "demo", "--run-id", "42", "--theorem", "r_cmp",
         "--log", str(log), "--head-sha", "a" * 40, "--job-id", "7")
    assert ["gh", "api", f"repos/{OWNER_NAME}/actions/jobs/7"] in rec.gh(), rec.gh()


def test_F2_the_process_belt_refuses(monkeypatch):
    """Control for f-2: inside a sealed row, starting a process fails the row."""
    _seal(monkeypatch, None)
    with pytest.raises(AssertionError, match="a process was started"):
        subprocess.run(["true"])
