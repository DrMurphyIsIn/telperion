"""K-2 K2-10, bb B-1 (REVIEW_K2_BLOCK_RESULT_bb, de8b635c): the K-2 block measured that on Lean v4.35.0 a module
using native_decide DECLARES an axiom of its own (`<thm>._native.native_decide.ax_1_1`), so the replay refuses it as
FAILED, row 8, exit 5, before the axioms rows. The registered "7 (Lean.ofReduceBool in main's axioms)" was wrong. The
verdict's docstring now states the measured route; Lean.ofReduceBool stays a refused name (other toolchains, other
routes), and a Lean.ofReduceBool in main's axioms is still row 11, 7."""
from __future__ import annotations

from telperion.checks.lean_replay import ReplayResult
from telperion.kernel import verdict as V
from telperion.kernel.verdict import judge
from telperion.trust.claims import Status
from telperion.trust.policy import REFUSED_AXIOMS

from test_k2_verdict import audit, good, ok_replay


def test_the_docstring_states_the_measured_route():
    doc = " ".join(V.__doc__.split())
    for words in ("_native.native_decide.ax_1_1", "v4.35.0", "row 8", "KERNEL_REJECTED", "Lean.ofReduceBool"):
        assert words in doc, words


def test_the_measured_case_is_row_8_exit_5():
    detail = ("the untrusted module TpK_0123456789abcdef_Cert declares the axiom "
              "TelperionK.goal.goal._native.native_decide.ax_1_1; refusing")
    v = judge(good(replay=ReplayResult("FAILED", detail)))
    assert (v.row, v.status, v.exit_code) == ("8", Status.KERNEL_REJECTED, 5)


def test_lean_of_reduce_bool_stays_refused_and_is_still_row_11():
    assert "Lean.ofReduceBool" in REFUSED_AXIOMS
    v = judge(good(audit=audit(main_axioms=("Lean.ofReduceBool",)), replay=ok_replay(("Lean.ofReduceBool",))))
    assert (v.row, v.status, v.exit_code) == ("11", Status.AXIOMS_UNCLEAN, 7)
