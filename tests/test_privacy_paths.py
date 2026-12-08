"""Private paths out of the engine (PRIVACY_CLEANUP_NOTE v0.4, C-1 to C-4; bb's review q-1 to q-4).

- C-1: the Lean wrapper prefix comes only from TELPERION_LEAN_WRAPPER (a command line, split as a shell would): unset or
  empty is no wrapper, with one stderr line per process saying so (q-1); a set value whose program is not an
  executable is refused, so a typo cannot silently drop the lock. No default path, and no look under the home
  directory (q-3: the property is tested, not a planted file at an old place).
- C-2: `island replay` takes the same setting unless --leanlock names a script or 'none'.
- C-3: every help that describes the wrapper names the setting; the pinned kernel-lock phrase stays and the setting's
  name follows it (q-4).
- C-4: the fakes library's provenance roots are generic prefixes, each read from its own setting, with no default.
"""
from __future__ import annotations

import os
import re
import shutil
import stat
from pathlib import Path

import pytest

from telperion import cli, fakes_library, islands
from telperion.checks import lean_replay

VAR = "TELPERION_LEAN_WRAPPER"


def _exe(path: Path) -> Path:
    path.write_text("#!/bin/sh\nexec \"$@\"\n")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


@pytest.fixture
def fresh(monkeypatch):
    monkeypatch.delenv(VAR, raising=False)
    monkeypatch.setattr(lean_replay, "_WARNED", [False], raising=False)
    return monkeypatch


# ---------------------------------------------------------------- C-1
def test_T1_unset_is_empty_and_probes_nothing_under_home(fresh, monkeypatch):
    home = os.path.realpath(os.path.expanduser("~"))
    probed = []

    def spy(fn):
        def inner(p, *a, **k):
            probed.append(os.path.realpath(os.fspath(p)) if isinstance(p, (str, os.PathLike)) else str(p))
            return fn(p, *a, **k)
        return inner
    for mod, name in ((os.path, "exists"), (os.path, "isfile"), (os, "access"), (shutil, "which")):
        monkeypatch.setattr(mod, name, spy(getattr(mod, name)))
    monkeypatch.setattr(Path, "exists", spy(Path.exists))
    monkeypatch.setattr(Path, "is_file", spy(Path.is_file))
    assert lean_replay.default_wrapper() == []
    assert [p for p in probed if p.startswith(home)] == []


def test_T1b_unset_says_so_once_on_stderr(fresh, capsys):
    lean_replay.default_wrapper()
    lean_replay.default_wrapper()
    out = capsys.readouterr()
    assert out.out == ""
    lines = [ln for ln in out.err.splitlines() if VAR in ln]
    assert len(lines) == 1 and "unwrapped" in lines[0]


def test_T2_reads_the_setting(fresh, tmp_path, capsys):
    w = _exe(tmp_path / "w.sh")
    fresh.setenv(VAR, f"env SLOTS_FOR_TEST=1 {w}")
    assert lean_replay.default_wrapper() == ["env", "SLOTS_FOR_TEST=1", str(w)]
    assert VAR not in capsys.readouterr().err


@pytest.mark.parametrize("value", ["env SLOTS_FOR_TEST=1 {missing}", "{missing}", "no-such-program-xyz7 --flag"])
def test_T3_refuses_a_missing_program(fresh, tmp_path, value):
    fresh.setenv(VAR, value.format(missing=tmp_path / "absent.sh"))
    with pytest.raises(ValueError, match=VAR):
        lean_replay.default_wrapper()


# ---------------------------------------------------------------- C-2
def test_T4_island_replay_takes_the_setting(fresh, tmp_path):
    w = _exe(tmp_path / "w.sh")
    assert islands.replay_lock(islands.FROM_SETTING) == []
    fresh.setenv(VAR, f"env SLOTS_FOR_TEST=1 {w}")
    assert islands.replay_lock(islands.FROM_SETTING) == ["env", "SLOTS_FOR_TEST=1", str(w)]
    assert islands.replay_lock(Path(w)) == [str(w)]
    assert islands.replay_lock(None) == []
    assert islands.REPLAY_ENV == {"OPENBLAS_NUM_THREADS": "1"}
    assert not hasattr(islands, "DEFAULT_LEANLOCK")


@pytest.mark.parametrize("extra, want", [([], "setting"), (["--leanlock", "none"], None),
                                         (["--leanlock", "/x/lock.sh"], Path("/x/lock.sh"))],
                         ids=["default", "none", "path"])
def test_T4b_cli_island_replay_passes_the_choice(monkeypatch, extra, want):
    seen = {}

    def fake(root, name, **kw):
        seen.update(kw)
        raise RuntimeError("stop here")
    monkeypatch.setattr(islands, "replay_island", fake)
    assert cli.main(["island", "replay", "demo", *extra]) == 1
    got = seen["leanlock"]
    assert (got is islands.FROM_SETTING) if want == "setting" else (got == want)


# ---------------------------------------------------------------- C-3
HELPS = [["mission", "freeze", "--help"], ["audit-closure", "--help"], ["probe-negation", "--help"],
         ["fingerprint", "--help"], ["island", "replay", "--help"]]


@pytest.mark.parametrize("argv", HELPS, ids=lambda a: " ".join(a[:-1]))
def test_T5_helps_name_the_setting(argv, capsys):
    with pytest.raises(SystemExit):
        cli.main(argv)
    text = " ".join(capsys.readouterr().out.split())
    assert VAR in text
    # argparse may wrap the tools directory's name at its hyphen ("telperion- tools")
    assert "leanlock.sh exists" not in text and "~/" not in re.sub("~" + r"/telperion-\s*tools", "", text)


def test_T5b_prove_help_keeps_the_pin_and_names_the_setting(capsys):
    with pytest.raises(SystemExit):
        cli.main(["prove", "--help"])
    text = " ".join(capsys.readouterr().out.split())
    i = text.index("leanlock, when present")
    assert VAR in text[i:i + 80]


# ---------------------------------------------------------------- C-4
def test_T6_provenance_roots_need_their_setting(monkeypatch, tmp_path):
    assert set(fakes_library._ROOTS) == {"notes", "research"}
    assert all(len(v) == 1 or v[1] is None for v in fakes_library._ROOTS.values())
    for var in ("TELPERION_NOTES_ROOT", "TELPERION_RESEARCH_ROOT"):
        monkeypatch.delenv(var, raising=False)
    assert fakes_library.resolve_provenance("notes:memo/S.md 3.2") is None
    monkeypatch.setenv("TELPERION_NOTES_ROOT", str(tmp_path))
    assert fakes_library.resolve_provenance("notes:memo/S.md 3.2") == tmp_path / "memo/S.md"
    monkeypatch.setenv("TELPERION_RESEARCH_ROOT", str(tmp_path / "r"))
    assert fakes_library.resolve_provenance("research:x.md") == tmp_path / "r" / "x.md"
