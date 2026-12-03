"""bb q-1 (REVIEW_K2_6b_7_9357e3b_bb): verdict.py reads row 3b's replay cases from run_replay's detail wording. This
pins the coupling: if lean_replay.py loses any of the four phrases, or verdict.py's patterns stop matching them, this
fails, so a rewording there cannot turn INFRA into GATE_ERROR unnoticed."""
from __future__ import annotations

from pathlib import Path

import pytest

from telperion.kernel import verdict as V

SRC = (Path(__file__).resolve().parents[1] / "src" / "telperion" / "checks" / "lean_replay.py").read_text(
    encoding="utf-8")

# (the literal lean_replay.py holds, a detail as run_replay builds it from that literal)
PHRASES = [
    ('f"cannot set up the replay: {exc}"', "cannot set up the replay: no trusted env"),
    ('f"replay did not finish: {exc}"', "replay did not finish: timed out after 1800 seconds"),
    ('f"replay did not finish (list run): {exc}"', "replay did not finish (list run): timed out"),
    ('f"lean exited {rc}: ', "lean exited -9: 'Killed'"),
    ('f"list run: {detail}"', "list run: lean exited -15: ''"),
    ('f"cannot copy or hash a listed untrusted file into the run dir: {exc}"',
     "cannot copy or hash a listed untrusted file into the run dir: [Errno 2]"),
]


@pytest.mark.parametrize("literal,detail", PHRASES)
def test_the_phrase_is_in_lean_replay_and_verdict_matches_it(literal, detail):
    assert literal in SRC, literal
    assert any(p.match(detail) for p in V._REPLAY_INFRA), detail


def test_four_patterns_each_used():
    assert len(V._REPLAY_INFRA) == 4
    for p in V._REPLAY_INFRA:
        assert any(p.match(d) for _l, d in PHRASES), p.pattern


@pytest.mark.parametrize("detail", ["lean exited 1: 'x'", "lean exited 127: ''", "list run: lean exited 2: ''",
                                    "the callback failed: x", "protocol broken (no single final DONE ...)"])
def test_positive_exits_and_other_errors_are_not_infra(detail):
    """bb q-4: a positive exit below 128 (e.g. Lean's memory bound) is not matched; it falls to row 9 (11). Since
    K2-9d (bb X-1) an exit of 128 or more IS matched (a signal through the leanlock wrapper): test_k2_9d."""
    assert not any(p.match(detail) for p in V._REPLAY_INFRA)
