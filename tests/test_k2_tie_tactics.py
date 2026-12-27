"""K-2 K2-4 (K2_SHEET v0.3 §7, T-5): kernel/tie_tactics.py. Fixed Lean tactic texts keyed by EMITTER CLASS NAME,
each with the one placeholder `{cert}`, replaced only by the validated full name of the emitter's theorem. Whether a
tactic closes a given emitter's form is the block's measurement (A-4), not this test's: no Lean here."""
from __future__ import annotations

import re

import pytest

from telperion.kernel.tie_tactics import PLACEHOLDER, TIE_TACTICS, tie_tactic
from telperion.kernel.validate import validate_module

R = "0123456789abcdef"
CERT = "TelperionK.goal.goal"


def tie_text(tactic: str) -> str:
    """The §6 Tie template, written out by hand (assemble is K2-5), the tactic indented under `by`."""
    body = "\n".join("  " + line for line in tactic.split("\n"))
    return (f"import Mathlib\nimport TpK_{R}_Stmt\nimport TpK_{R}_Cert\nnamespace TpK_{R}\n"
            f"theorem main : TpK_{R}.stmt := by\n{body}\nend TpK_{R}\n")


def test_keys_are_the_route_keys_and_the_tie_path_keys():
    """L3 batch 2 (bb f-1): the three route keys and the two tie-path keys (TIE_PATH_ONLY: no prove route)."""
    from telperion.kernel.tie_tactics import TIE_PATH_ONLY
    assert sorted(TIE_TACTICS) == ["ConeFarkasEmitter", "ConstrainedSOSEmitter", "DirectPolyaEmitter",
                                   "RationalSOSEmitter", "SOSEmitter"]
    assert set(TIE_PATH_ONLY) == {"ConeFarkasEmitter", "ConstrainedSOSEmitter"}
    assert PLACEHOLDER == "{cert}"


def test_the_constrained_sos_branches_are_pinned():
    """L3 batch 2 (bb f-3): ConstrainedSOS's branch text, pinned: arities 1 to 3, then 0 to n hypotheses
    `(by assumption)` after the symbols, the closers ring then field_simp <;> ring (18 branches after `first`)."""
    import hashlib
    t = TIE_TACTICS["ConstrainedSOSEmitter"]
    lines = t.split("\n")
    assert hashlib.md5(t.encode("utf-8")).hexdigest() == "6001b38f6cbc28f67737f64c4b4a9f96", t
    assert len(lines) == 19 and lines[0] == "first", lines
    assert lines[1] == "  | (intro x1 h1; exact le_of_le_of_eq ({cert} x1) (by ring))", lines[1]
    assert lines[-1] == ("  | (intro x1 x2 x3 h1 h2 h3; exact le_of_le_of_eq ({cert} x1 x2 x3 (by assumption) "
                         "(by assumption) (by assumption)) (by field_simp <;> ring))"), lines[-1]


@pytest.mark.parametrize("cls", sorted(TIE_TACTICS))
def test_placeholder_rule(cls):
    t = TIE_TACTICS[cls]
    assert t.isprintable() or "\n" in t
    assert PLACEHOLDER in t
    assert "{" not in t.replace(PLACEHOLDER, "") and "}" not in t.replace(PLACEHOLDER, "")   # the only placeholder
    assert t.startswith("first\n")


@pytest.mark.parametrize("cls", sorted(TIE_TACTICS))
def test_every_branch_uses_the_certificate(cls):
    """A branch that closed the statement WITHOUT naming the certificate would make attributed=false by design; none
    may exist. No `have` of the certificate outside a branch either (it would put it in main's closure always)."""
    lines = TIE_TACTICS[cls].split("\n")
    branches = [ln for ln in lines[1:]]
    assert branches and all(re.fullmatch(r"  \| \(.*\)", b) for b in branches), branches
    assert all(PLACEHOLDER in b for b in branches)


@pytest.mark.parametrize("cls", sorted(TIE_TACTICS))
def test_substituted_text_passes_validate_tie(cls):
    tac = tie_tactic(cls, CERT)
    assert PLACEHOLDER not in tac and CERT in tac
    assert tac == TIE_TACTICS[cls].replace(PLACEHOLDER, CERT)
    assert validate_module(tie_text(tac), "tie", rand=R) == (f"TpK_{R}.main",)


def test_unknown_class_has_no_tactic():
    assert tie_tactic("PlantedEmitter", CERT) is None


@pytest.mark.parametrize("bad", ["", "goal x", "TelperionK.goal.sorry x", "a..b", "TelperionK.goal.theorem",
                                 "TelperionK.«x»", "x)\n  exact trivial\n(", "TelperionK.goal.goal; exact h"])
def test_substitution_only_by_a_validated_name(bad):
    with pytest.raises(ValueError):
        tie_tactic("SOSEmitter", bad)


def test_the_tactics_are_constants():
    """T-5: no Route record or other caller supplies Lean text; the table is a module constant."""
    import inspect

    from telperion.kernel import tie_tactics
    assert list(inspect.signature(tie_tactic).parameters) == ["emitter_class", "cert_name"]
    src = inspect.getsource(tie_tactics)
    assert "import" not in src.replace("from ..trust.names import check_name", "").replace(
        "from __future__ import annotations", "")
