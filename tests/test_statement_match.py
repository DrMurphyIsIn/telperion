"""Signature / statement-match gate — the positive half of the trust boundary.

`verify` certifies a proof compiles + is axiom-clean; `negative_control` certifies a
FALSE instance is rejected; neither certifies the TRUE instance states the INTENDED
proposition.  These tests pin that `statement_match_check` catches a WEAKENED theorem
(the AXLE `verify_proof` signature check, `use_def_eq=False`) and accepts an exact
match, and that `def_identity_check` catches a def whose body diverges from intent.
Kernel-backed (needs a built env); guarded to skip cleanly when no env is present.
conjecture1_proved = False.

Also tests `statement_match_example` -- a text-generation utility that emits a
kernel-enforced `example : <type> := <theorem_name>` snippet.  The type ascription
must be defeq to the theorem's type or the Lean build fails; this is the statement-drift
guard wired into BoxRobustEmitter.
"""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from telperion.statement_match import (  # noqa: E402
    statement_match_check, def_identity_check, statement_match_example,
)
from lean_env import lean_env_ready  # noqa: E402
from telperion.confine import InputKind  # B-2a: the kind of each call's text (RED v0.4 section 3)

_ENV = Path(__file__).resolve().parents[1] / "examples" / "log_combination" / "lean"
# Guard on lean_env_ready (lake on PATH AND Mathlib actually built), NOT just the tracked
# lake-manifest.json: the manifest is checked in, so a manifest-only check runs these Lean-
# backed tests in the pip-only CI unit job (no lake) — where they fail. lean_env_ready skips
# cleanly there and still runs them wherever a real built env exists (e.g. telperion-lean-e2e).
_needs_env = pytest.mark.skipif(not lean_env_ready(_ENV), reason="needs a built Lean env")


# ---------------------------------------------------------------------------
# Pure Python tests for statement_match_example (no Lean env required)
# ---------------------------------------------------------------------------

def test_gate_text_shape():
    g = statement_match_example("my_thm", "forall x : R, 0 <= x^2")
    assert g.strip() == "example : forall x : R, 0 <= x^2 := my_thm"


def test_gate_uses_exact_type():
    # the ascribed type must be exactly what is passed (no truncation/normalization)
    t = "(A -> B -> C)"
    assert t in statement_match_example("t", t)


# ---------------------------------------------------------------------------
# Kernel-backed tests (require a built Lean env)
# ---------------------------------------------------------------------------

@pytest.mark.lean
@_needs_env
def test_signature_gate_catches_weakening():
    # foo proves `0 ≤ x²+1`; bar proves `0 ≤ x²`.
    prelude = ("theorem foo (x : ℝ) : 0 ≤ x^2 + 1 := by positivity\n"
               "theorem bar (x : ℝ) : 0 ≤ x^2 := by positivity")
    res = statement_match_check(
        intended={
            "foo": "∀ (x : ℝ), 0 ≤ x^2 + x + 1",   # STRONGER than foo proves -> MISMATCH
            "bar": "∀ (x : ℝ), 0 ≤ x^2",            # exactly what bar proves -> MATCH
        },
        env_dir=str(_ENV), imports=("import Mathlib",), prelude=prelude,
     input_kind=InputKind.OWN)
    assert not res.all_match
    assert res.matched == ["bar"]
    assert "foo" in res.mismatched


@pytest.mark.lean
@_needs_env
def test_signature_gate_accepts_exact():
    prelude = "theorem exact_thm (x : ℝ) : 0 ≤ x^2 + 1 := by positivity"
    res = statement_match_check(
        intended={"exact_thm": "∀ (x : ℝ), 0 ≤ x^2 + 1"},
        env_dir=str(_ENV), imports=("import Mathlib",), prelude=prelude,
     input_kind=InputKind.OWN)
    assert res.all_match and res.matched == ["exact_thm"]


@pytest.mark.lean
@_needs_env
def test_batch_fast_path_all_match():
    # two exact matches -> the batched path (one Mathlib load) returns all_match.
    prelude = ("theorem a1 (x : ℝ) : 0 ≤ x^2 := by positivity\n"
               "theorem a2 (x : ℝ) : 0 ≤ x^2 + 1 := by positivity")
    res = statement_match_check(
        intended={"a1": "∀ (x : ℝ), 0 ≤ x^2", "a2": "∀ (x : ℝ), 0 ≤ x^2 + 1"},
        env_dir=str(_ENV), imports=("import Mathlib",), prelude=prelude, batch=True, input_kind=InputKind.OWN)
    assert res.all_match and set(res.matched) == {"a1", "a2"}


@pytest.mark.lean
@_needs_env
def test_def_identity_catches_divergence():
    prelude = "def myprop (x : ℝ) : Prop := 0 ≤ x^2 + 1"
    # correct body -> MATCH
    ok, _ = def_identity_check(
        "myprop", "(x : ℝ)", "0 ≤ x^2 + 1",
        env_dir=str(_ENV), imports=("import Mathlib",), prelude=prelude, input_kind=InputKind.OWN)
    assert ok
    # wrong body -> MISMATCH
    bad, _ = def_identity_check(
        "myprop", "(x : ℝ)", "0 ≤ x^2",
        env_dir=str(_ENV), imports=("import Mathlib",), prelude=prelude, input_kind=InputKind.OWN)
    assert not bad
