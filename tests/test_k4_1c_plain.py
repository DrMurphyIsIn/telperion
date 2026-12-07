"""K-4 K4-1c: a composite takes plain sections only (bb's review of f909ebc, section 3), with no Lean.

composite._check, where K-1's Q-1 d is enforced, refuses any section that wraps another (one with an `inner`, as
kernel/batch.TiedSection has), with the same message as for a witnessed section. Tying is batch's business, and batch
renders its own callback: batch_plan checks each group's plain inner sections. The check changes no rendered text: the
alone composite's md5 pin (test_k4_1b_tie.test_alone_composite_text_is_byte_equal) still holds."""
from __future__ import annotations

import importlib

import pytest

from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel.composite import plan_of, render_composite
from telperion.kernel.prove_plan import prove_sections
from telperion.kernel.render_ref import r2_witness
from telperion.kernel.sections import WitnessedS3Section

RAND = "a" * 16
KINDS = ("AUDIT", "TIE", "FP", "S3", "TELE", "WITNESSED_S3")


def _kb():
    return importlib.import_module("telperion.kernel.batch")


def _plan_with_one_wrapped(kind):
    """A plain one-goal plan with one section wrapped in a TiedSection (for WITNESSED_S3: a tied witnessed section
    added after the plan's own sections)."""
    secs = prove_sections(RAND, audit_nonce="a" * 32, fp_nonce="f" * 32, vacuity=True)
    if kind == "WITNESSED_S3":
        ws = WitnessedS3Section(ProbeSpec(f"TpK_{RAND}_Tie", f"TpK_{RAND}.mainW", r2_witness(1)), 1)
        return [*secs, _kb().TiedSection(ws)]
    k = KINDS.index(kind)
    return [*secs[:k], _kb().TiedSection(secs[k]), *secs[k + 1:]]


@pytest.mark.parametrize("fn", ["render_composite", "plan_of"])
@pytest.mark.parametrize("kind", KINDS)
def test_composite_refuses_a_wrapped_section(kind, fn):
    with pytest.raises(ValueError, match="a witnessed section belongs to the round's witnessed replay only"):
        {"render_composite": render_composite, "plan_of": plan_of}[fn](_plan_with_one_wrapped(kind))


def test_batch_plan_still_takes_tied_groups():
    """batch_plan checks each group's plain inner sections, so a round's tied groups still plan."""
    kb = _kb()
    groups = [[kb.TiedSection(s) for s in prove_sections(r, vacuity=True)] for r in ("a" * 16, "b" * 16)]
    flat, plan = kb.batch_plan(groups)
    assert len(flat) == 10 and all(isinstance(s, kb.TiedSection) for s in flat) and plan[0] == ("AUDIT", 0)
