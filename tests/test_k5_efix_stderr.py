"""K-5 block E10-E12 (K5-EFIX): `_check_built_json` of tests/test_statement_tie_lean.py keeps check-built's stderr
in its assertion, so that a refusal whose reason is on stderr only (the kernel lock's INFRA 9, for one) can be read in
the test's report. In the K-5 block the helper's message was `(9, '')`. No Lean: `main` is a stub on the tie module.
These tests sit in their own file so that the tie file's collection (17 cases of 12 functions, the block's E0) does
not change."""
from __future__ import annotations

import sys

import pytest

import test_statement_tie_lean as T

PLANTED = "telperion: INFRA - the kernel lock is unusable: (planted by the K5-EFIX stub)"


def _stub(rc: int, out: str = "", err: str = ""):
    def main(argv):
        assert argv[0] == "check-built" and "--json" in argv
        print(out, end="")
        print(err, end="", file=sys.stderr)
        return rc
    return main


def test_a_refused_check_built_carries_its_stderr_into_the_failure(monkeypatch, capsys, tmp_path):
    monkeypatch.setattr(T, "main", _stub(9, err=PLANTED + "\n"))
    with pytest.raises(AssertionError) as ei:
        T._check_built_json(capsys, tmp_path, tmp_path, "Helper.main_thm", tmp_path / "art.lean")
    assert PLANTED in str(ei.value)


def test_a_not_passing_check_built_writes_its_json(monkeypatch, capsys, tmp_path):
    doc = '{"schema": "telperion.check/1"}\n'
    monkeypatch.setattr(T, "main", _stub(13, out=doc, err="ignored\n"))
    path = T._check_built_json(capsys, tmp_path, tmp_path, "Helper.main_thm", tmp_path / "art.lean")
    assert path.read_text() == doc
