"""K-4 K4-7: the user-facing texts the K-4 block measured (K4_7_NOTE v0.2 4b0b68ce; bb 57d48e41 k-1 to k-3). No Lean.
BATCH_MAX stays 4, the largest round size measured through the `--goals` door; the help says so instead of "a value to
be set by measurement". The per-goal time in prove_kernel's docstring and in the discharge v2 docstring is "a minute
or more per goal", measured on one machine (less than half of it Lean). policy.py's comment no longer calls 4 a guess.
"""
from __future__ import annotations

import inspect

import pytest

from telperion import cli, tactic
from telperion.trust import policy


def test_goals_help_names_the_measured_round(capsys):
    """(a) the --goals help: BATCH_MAX is the largest round size measured through this door, no longer "to be set"."""
    with pytest.raises(SystemExit):
        cli.main(["prove", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    assert "(BATCH_MAX, the largest round size measured through this door)" in out
    assert "to be set by measurement" not in out


def test_prove_kernel_docstring_drops_the_old_time():
    """(b) prove_kernel's docstring: the measured time, and not the old "About a minute per goal"."""
    pytest.importorskip("mcp")
    from telperion import mcp_server as S
    doc = " ".join((S.prove_kernel.__doc__ or "").split())
    assert "A minute or more per goal (measured on one machine; less than half of that is Lean)" in doc
    assert "About a minute per goal" not in doc


def test_discharge_v2_docstring_time():
    """(c) the discharge v2 contract text: the measured time, and not "tens of seconds to minutes"."""
    doc = " ".join((tactic.__doc__ or "").split())
    assert "a minute or more per goal, measured on one machine" in doc
    assert "tens of seconds to minutes" not in doc


def test_policy_comment_is_measured_not_a_guess():
    """(d) BATCH_MAX is still 4, and its comment states the measurement and the headroom, not a guess."""
    src = " ".join(inspect.getsource(policy).replace("#:", " ").split())
    assert policy.BATCH_MAX == 4
    assert "4 is the largest round size measured through this door on real Lean" in src
    assert "allows 8, measured at the API only and kept as headroom" in src
    assert "GUESS" not in src
