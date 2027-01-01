"""Round One C-10 (O13, verify_lean hygiene; C10_O13_NOTE v0.2 f70a661b, bb R-708; RED v0.2 7ba02ade, bb FIT).

verify_lean and measure_heartbeats are the DEV LOOP: they elaborate given text in a caller's built environment with
that environment's own lake and lean. No Lean here: subprocess.run is faked in each row, and every subject is read
inside its test, so a missing name fails one id and does not stop collection.

- R-1 (no file under env_dir): the fake is a watcher. At the moment of each call it records env_dir's recursive
  listing, the path `argv[-1]`, and that path's parent (mode, owner). The rows assert:
  - env_dir is empty during the call and after it;
  - the file is not under env_dir;
  - its parent is mode 0700 and owned by the caller;
  - the parent no longer exists after return.
  Rows a to d are verify_lean's cold path, the E2BIG fallback, a raised TimeoutExpired, and the warm path (a fake
  server: nothing is written and no subprocess runs). Rows e and f are measure_heartbeats' path and its failure path
  (bb Q-1).
- R-2 (the label, bb Q-3a): each module door (verify, gap_fill, simplify) prints claims.dev_loop_line(env) as its
  first stdout line (gap_fill only with --env: R-2e), and its --help holds the sentence. The docstrings of verify say
  dev loop and never TRUSTED, and the sentence is ASCII and is bb's words verbatim. Each door refuses an empty
  --env (R-2f).
- R-T (bb Q-3b): no summary() tag equals a claims Status name.
- R-P (bb, the package channel): `from telperion import verify_lean` reaches the same function.
"""
from __future__ import annotations

import os
import stat
import subprocess
import sys
from pathlib import Path

import pytest
from telperion.confine import InputKind  # B-2a: the kind of each call's text (RED v0.4 section 3)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

#: bb's sentence (REVIEW_R1C_C10_NOTE_v0.1_bb, Q-3a), verbatim.
SENTENCE = ("dev loop, not a trust result: Lean elaborated this in the environment at {env} with that "
            "environment's own lake and lean; no pinned toolchain, no replay, no statement tie, no sandbox")
HELP_ENV = "--env"


class _Proc:
    def __init__(self, stdout="", stderr="", returncode=0):
        self.stdout, self.stderr, self.returncode = stdout, stderr, returncode


def _listing(d: Path) -> list[str]:
    return sorted(str(p.relative_to(d)) for p in d.rglob("*"))


class _Watcher:
    """A fake subprocess.run that records, at each call, env_dir's listing and the file's place."""

    def __init__(self, env_dir: Path, answers=None, raise_exc=None):
        self.env_dir, self.answers, self.raise_exc = env_dir, list(answers or [_Proc()]), raise_exc
        self.calls = []

    def __call__(self, cmd, **kwargs):
        f = Path(cmd[-1])
        parent = f.parent
        st = parent.stat()
        self.calls.append({"cmd": list(cmd), "listing": _listing(self.env_dir), "file": f, "parent": parent,
                           "mode": stat.S_IMODE(st.st_mode), "uid": st.st_uid, "exists": f.is_file()})
        if self.raise_exc is not None:
            raise self.raise_exc
        return self.answers.pop(0) if len(self.answers) > 1 else self.answers[0]


def _assert_private(w: _Watcher, env_dir: Path) -> None:
    assert w.calls, "no subprocess call was made"
    for c in w.calls:
        assert c["listing"] == [], c["listing"]                                  # nothing under env_dir during
        assert c["exists"], c["file"]
        assert not c["file"].resolve().is_relative_to(env_dir.resolve()), c["file"]
        assert c["mode"] == 0o700 and c["uid"] == os.getuid(), (oct(c["mode"]), c["uid"])
    assert _listing(env_dir) == []                                               # nor after
    assert not any(c["parent"].exists() for c in w.calls), [str(c["parent"]) for c in w.calls]


@pytest.fixture
def env_dir(tmp_path):
    d = tmp_path / "env"
    d.mkdir()
    return d


def test_R1a_cold_path_writes_nothing_under_env_dir(monkeypatch, env_dir):
    from telperion import verify as V
    w = _Watcher(env_dir, [_Proc("'t' does not depend on any axioms\n")])
    monkeypatch.setattr(V.subprocess, "run", w)
    r = V.verify_lean("theorem t : True := trivial", env_dir=env_dir, decls=["t"], input_kind=InputKind.OWN)
    assert r.okay, r.summary()
    assert len(w.calls) == 1 and w.calls[0]["cmd"][:3] == ["lake", "env", "lean"]
    _assert_private(w, env_dir)


def test_R1b_e2big_path_writes_nothing_under_env_dir(monkeypatch, env_dir):
    from telperion import verify as V
    w = _Watcher(env_dir, [_Proc("could not execute external process 'lean'\n", returncode=1),
                           _Proc("'t' does not depend on any axioms\n")])
    monkeypatch.setattr(V.subprocess, "run", w)
    r = V.verify_lean("theorem t : True := trivial", env_dir=env_dir, decls=["t"], input_kind=InputKind.OWN)
    assert r.okay, r.summary()
    assert [c["cmd"][0] for c in w.calls] == ["lake", "lean"]
    _assert_private(w, env_dir)


def test_R1c_timeout_leaves_no_file_and_no_private_dir(monkeypatch, env_dir):
    from telperion import verify as V
    w = _Watcher(env_dir, raise_exc=subprocess.TimeoutExpired(["lake"], 1))
    monkeypatch.setattr(V.subprocess, "run", w)
    with pytest.raises(subprocess.TimeoutExpired):
        V.verify_lean("theorem t : True := trivial", env_dir=env_dir, decls=["t"], timeout=1,
                      input_kind=InputKind.OWN)
    _assert_private(w, env_dir)


def test_R1d_warm_path_writes_nothing_and_runs_no_subprocess(monkeypatch, env_dir):
    from telperion import verify as V

    class Server:
        def available(self):
            return True

        def elaborate(self, body, *, input_kind, env_dir=None, timeout=600):   # B-2a: as LeanServer.elaborate
            return "'t' does not depend on any axioms\n", 0

    def refuse(*a, **k):
        raise AssertionError("the warm path ran a subprocess")
    monkeypatch.setattr(V.subprocess, "run", refuse)
    r = V.verify_lean("theorem t : True := trivial", env_dir=env_dir, decls=["t"], server=Server(),
                      input_kind=InputKind.OWN)
    assert r.okay, r.summary()
    assert _listing(env_dir) == []


def test_R1e_measure_heartbeats_writes_nothing_under_env_dir(monkeypatch, env_dir):
    from telperion import cert_meta as CM
    w = _Watcher(env_dir, [_Proc("info: Used 1234 heartbeats\n")])
    monkeypatch.setattr(CM.subprocess, "run", w)
    assert CM.measure_heartbeats("theorem t : True := trivial", env_dir=env_dir, name="t",
                                 input_kind=InputKind.OWN) == 1234
    _assert_private(w, env_dir)


def test_R1f_measure_heartbeats_failure_leaves_no_file_and_no_private_dir(monkeypatch, env_dir):
    from telperion import cert_meta as CM
    w = _Watcher(env_dir, raise_exc=subprocess.TimeoutExpired(["lake"], 1))
    monkeypatch.setattr(CM.subprocess, "run", w)
    assert CM.measure_heartbeats("theorem t : True := trivial", env_dir=env_dir, name="t", timeout=1,
                                 input_kind=InputKind.OWN) is None
    _assert_private(w, env_dir)


def _door(name):
    import importlib
    return importlib.import_module(f"telperion.{name}")


DOORS = ("verify", "gap_fill", "simplify")


@pytest.mark.parametrize("name", DOORS)
def test_R2a_door_prints_the_dev_loop_line_first(name, monkeypatch, capsys, tmp_path, env_dir):
    from telperion import verify as V
    from telperion.trust import claims
    monkeypatch.setattr(V.subprocess, "run", lambda cmd, **k: _Proc(""))
    src = tmp_path / "f.lean"
    src.write_text("" if name == "gap_fill" else "theorem t : True := trivial\n", encoding="utf-8")
    _door(name)._main([str(src), "--env", str(env_dir)])
    out = capsys.readouterr().out
    assert out.splitlines()[0] == claims.dev_loop_line(env=str(env_dir)), out


@pytest.mark.parametrize("name", DOORS)
def test_R2b_door_help_holds_the_dev_loop_line(name, capsys):
    from telperion.trust import claims
    with pytest.raises(SystemExit) as e:
        _door(name)._main(["--help"])
    assert e.value.code == 0
    flat = " ".join(capsys.readouterr().out.split())
    assert " ".join(claims.dev_loop_line(env=HELP_ENV).split()) in flat, flat


def test_R2c_verify_docstrings_hold_the_label_and_not_trusted():
    from telperion import verify as V
    for what, doc in (("module", V.__doc__), ("verify_lean", V.verify_lean.__doc__),
                      ("VerifyResult", V.VerifyResult.__doc__)):
        assert doc and "dev loop" in doc.lower(), what
        assert "TRUSTED" not in doc, what


def test_R2d_the_dev_loop_sentence_is_ascii():
    from telperion.trust import claims
    assert claims.DEV_LOOP_SENTENCE == SENTENCE
    assert claims.DEV_LOOP_SENTENCE.isascii()
    assert claims.dev_loop_line(env="E") == SENTENCE.format(env="E")


def test_R2e_gap_fill_without_env_prints_no_dev_loop_line(monkeypatch, capsys, tmp_path):
    """C-10 n-1 (bb r-1): gap_fill prints the dev-loop line only with --env. Without it no Lean is reached,
    and no stdout or stderr line holds the sentence's fixed head."""
    from telperion import verify as V
    from telperion.trust import claims

    def _no_lean(cmd, **kwargs):
        raise AssertionError(f"gap_fill without --env reached a subprocess: {cmd}")

    monkeypatch.setattr(V.subprocess, "run", _no_lean)
    src = tmp_path / "f.lean"
    src.write_text("", encoding="utf-8")
    rc = _door("gap_fill")._main([str(src)])
    cap = capsys.readouterr()
    head = claims.DEV_LOOP_SENTENCE.split("{env}")[0]
    assert rc == 0
    assert [ln for ln in cap.out.splitlines() if head in ln] == [], cap.out
    assert [ln for ln in cap.err.splitlines() if head in ln] == [], cap.err


@pytest.mark.parametrize("name", DOORS)
def test_R2f_door_refuses_an_empty_env(name, monkeypatch, capsys, tmp_path):
    """src pass 1 (bb f-1): `--env ""` names no directory, and verify_lean's Path("") is the current directory.
    Each door refuses it with exit 2, before the dev-loop line and before any Lean."""
    from telperion import verify as V
    from telperion.trust import claims

    def _no_lean(cmd, **kwargs):
        raise AssertionError(f"{name} with an empty --env reached a subprocess: {cmd}")

    monkeypatch.setattr(V.subprocess, "run", _no_lean)
    src = tmp_path / "f.lean"
    src.write_text("" if name == "gap_fill" else "theorem t : True := trivial\n", encoding="utf-8")
    with pytest.raises(SystemExit) as e:
        _door(name)._main([str(src), "--env", ""])
    assert e.value.code == 2
    cap = capsys.readouterr()
    head = claims.DEV_LOOP_SENTENCE.split("{env}")[0]
    assert [ln for ln in cap.out.splitlines() if head in ln] == [], cap.out
    assert "--env is empty" in cap.err, cap.err


def test_RT_no_summary_tag_is_a_status_name():
    from telperion.trust import claims
    from telperion.verify import VerifyResult, _parse_output
    kernel = "f.lean:3:0: error: (kernel) declaration type mismatch, 'bad' has type\n  Nat\n"
    tags = set()
    for out, rc, decls in ((kernel, 1, ()), ("'t' does not depend on any axioms\n", 0, ("t",)),
                           ("f.lean:1:0: error: unknown identifier 'x'\n", 1, ())):
        r = VerifyResult(**_parse_output(out, rc, decls=decls, permitted=("propext",)))
        tags.add(r.summary()[1:].split("]")[0])
    assert len(tags) == 3, tags
    assert tags.isdisjoint({s.value for s in claims.Status}), tags


def test_RP_verify_lean_through_the_package(monkeypatch, env_dir):
    from telperion import verify as V
    from telperion import VerifyResult, verify_lean
    assert verify_lean is V.verify_lean
    monkeypatch.setattr(V.subprocess, "run", lambda cmd, **k: _Proc("'t' does not depend on any axioms\n"))
    r = verify_lean("theorem t : True := trivial", env_dir=env_dir, decls=["t"], input_kind=InputKind.OWN)
    assert isinstance(r, VerifyResult) and r.okay
