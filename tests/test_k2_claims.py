"""K-2 K2-1 (K2_SHEET v0.3 §8): trust.claims gains the six `prove --kernel` statuses, each with its reviewed ASCII
sentence, and the --kernel exit-code table as a constant. No caller yet (kernel/verdict is K2-7, the CLI K2-9), so
no command's output changes here: cli._PROVE_EXIT is untouched."""
from __future__ import annotations

import re

import pytest

from telperion.trust.claims import KERNEL_EXIT, RESERVED_EXIT, SENTENCE, Status, status_line

NEW = ("KERNEL_CHECKED", "KERNEL_REJECTED", "NOT_TIED", "AXIOMS_UNCLEAN", "INFRA", "INPUT_REFUSED")

# §8 verbatim, with <d>, <names>, <why> as format fields
WANT = {
    "KERNEL_CHECKED": ("the Lean kernel checked a proof of the statement rendered from your input, under clean axioms; "
                       "the Lean shown is a re-assembly of the checked modules (olean digest {digest}), not the "
                       "checked bytes"),
    "KERNEL_REJECTED": ("the emitted certificate did not pass the Lean kernel (a Telperion bug, please report it); "
                        "nothing is proved"),
    "NOT_TIED": ("the certificate was checked, but it could not be connected to your statement; nothing about your "
                 "statement is proved"),
    "AXIOMS_UNCLEAN": "the proof uses an axiom outside the clean set ({names}); it is not accepted as a proof",
    "INFRA": "the trusted Lean environment could not be used ({why}); nothing was checked",
    "INPUT_REFUSED": "the input was refused before anything ran ({why})",
}


def test_the_statuses_in_order():
    assert [s.value for s in Status] == ["CERTIFICATE_EMITTED", "GATE_ERROR", *NEW, "VACUOUS", "VACUITY_OPEN",  # K3-5
                                         "CONDITIONAL", "STATEMENT_UNSIGNED"]           # R2-1a a-1 (U-1)
    assert set(SENTENCE) == set(Status) - {Status.CONDITIONAL, Status.STATEMENT_UNSIGNED}    # no door prints them yet (F-3)


@pytest.mark.parametrize("name", NEW)
def test_each_sentence_is_the_sheet_text_and_ascii(name):
    s = SENTENCE[Status(name)]
    assert s == WANT[name]
    assert s.isascii()


def test_kernel_checked_words_only_in_kernel_checked():
    """'kernel checked' (any spacing or hyphen) appears in KERNEL_CHECKED's sentence and, as a negation, in
    CERTIFICATE_EMITTED's; nowhere else."""
    pat = re.compile(r"kernel[- ]checked", re.IGNORECASE)
    hits = {s.value for s, t in SENTENCE.items() if pat.search(t)}
    assert hits == {"KERNEL_CHECKED", "CERTIFICATE_EMITTED"}
    assert "NOT kernel-checked" in SENTENCE[Status.CERTIFICATE_EMITTED]


def test_the_exit_code_table():
    assert {s.value: c for s, c in KERNEL_EXIT.items()} == {
        "KERNEL_CHECKED": 0, "KERNEL_REJECTED": 5, "NOT_TIED": 6, "AXIOMS_UNCLEAN": 7, "INFRA": 9,
        "INPUT_REFUSED": 10, "GATE_ERROR": 11, "VACUITY_OPEN": 8, "VACUOUS": 12,      # K3-5: the user's D-4
        "CONDITIONAL": 14, "STATEMENT_UNSIGNED": 16}                                  # R2-1a a-1 (U-1)
    assert RESERVED_EXIT == {15: "DISPROVED"}            # K3-5: 8 is VACUITY_OPEN; R2-1a a-1: 15 reserved (U-1)
    assert len(set(KERNEL_EXIT.values())) == len(KERNEL_EXIT)


def test_the_table_keeps_todays_prove_codes():
    """2, 3, 4 stay prove's (FALSE, NOT_POLYA_IN_THIS_FORM, the default); GATE_ERROR is 11 in both tables."""
    from telperion.cli import _PROVE_EXIT
    assert _PROVE_EXIT == {"FALSE": 2, "NOT_POLYA_IN_THIS_FORM": 3, "GATE_ERROR": 11}
    used = set(KERNEL_EXIT.values()) | set(RESERVED_EXIT)
    assert used.isdisjoint({2, 3, 4})
    assert KERNEL_EXIT[Status.GATE_ERROR] == _PROVE_EXIT["GATE_ERROR"]


def test_status_lines():
    assert status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest="ab12") == (
        "telperion: KERNEL_CHECKED via SOSEmitter - " + WANT["KERNEL_CHECKED"].format(digest="ab12"))
    assert status_line(Status.KERNEL_CHECKED, emitter="SOSEmitter", digest="ab12", attributed=False) == (
        "telperion: KERNEL_CHECKED via the tie tactic; the certificate was not used - "
        + WANT["KERNEL_CHECKED"].format(digest="ab12"))
    assert status_line(Status.NOT_TIED, emitter="DirectPolyaEmitter") == (
        "telperion: NOT_TIED via DirectPolyaEmitter - " + WANT["NOT_TIED"])
    assert status_line(Status.AXIOMS_UNCLEAN, emitter="SOSEmitter", names="sorryAx") == (
        "telperion: AXIOMS_UNCLEAN via SOSEmitter - " + WANT["AXIOMS_UNCLEAN"].format(names="sorryAx"))
    assert status_line(Status.INFRA, why="manifest digest mismatch") == (
        "telperion: INFRA - " + WANT["INFRA"].format(why="manifest digest mismatch"))
    assert status_line(Status.INPUT_REFUSED, why="--namespace with --kernel") == (
        "telperion: INPUT_REFUSED - " + WANT["INPUT_REFUSED"].format(why="--namespace with --kernel"))


@pytest.mark.parametrize("status,kw", [
    (Status.KERNEL_CHECKED, {}), (Status.AXIOMS_UNCLEAN, {}), (Status.INFRA, {}), (Status.INPUT_REFUSED, {}),
    (Status.KERNEL_REJECTED, {"attributed": False}), (Status.CERTIFICATE_EMITTED, {"attributed": False}),
    (Status.NOT_TIED, {"why": "x"}), (Status.KERNEL_CHECKED, {"digest": "d", "why": "x"}),
])
def test_a_missing_or_foreign_field_is_refused(status, kw):
    with pytest.raises(ValueError):
        status_line(status, **kw)


def test_todays_lines_are_unchanged():
    assert status_line(Status.CERTIFICATE_EMITTED, emitter="DirectPolyaEmitter") == (
        "telperion: CERTIFICATE_EMITTED via DirectPolyaEmitter - Lean text emitted, NOT kernel-checked "
        "(compile it with Lean to check it)")
    assert status_line(Status.GATE_ERROR, stage="emit") == (
        "telperion: GATE_ERROR at emit - Telperion failed inside its own emit step (a Telperion bug, please report "
        "it); no Lean emitted")
