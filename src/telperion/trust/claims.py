"""What a Telperion front door may say it did (K-0a, user decision D-1; KERNEL_BRIDGE_ARCH v0.3 L0, stdlib only).

This module is the only source of the sentences that describe a result's trust status. In K-0a there is ONE status,
CERTIFICATE_EMITTED: `telperion prove` certified a goal and emitted Lean text, which the Lean kernel checks only when
someone builds it. K-0b C9 adds GATE_ERROR: Telperion's own certify or emit step failed (not a refusal of the goal),
so no Lean was emitted. Every other status is added at the milestone that first produces it, with its sentence
reviewed there, so no claim text ships before its check exists (bb F-3). K-2 (K2_SHEET v0.3 section 8) adds the six
`prove --kernel` statuses, KERNEL_CHECKED .. INPUT_REFUSED, and KERNEL_EXIT, their exit codes. K-3 K3-5 (the user's
decisions D-4, Q-1 of 2026-12-04/05) adds VACUOUS (12) and VACUITY_OPEN (8, --strict-vacuity), and the GATE_ERROR
stages vacuity, refuted and inconsistent, the last two with sentences of their own (STAGE_SENTENCE).
R2-1a a-1 (prove/4; arch R2_1A_A1_NOTE v0.2 to v0.5, the user's U-1 to U-4) adds CONDITIONAL (14: the kernel accepted
a proof that registry hypotheses imply the statement) and STATEMENT_UNSIGNED (16: the statement was written by none of
Telperion's renderer, a signed card or a pinned benchmark; nothing was built), and reserves 15 (DISPROVED, a schema step
of its own). No door produces either new status yet, so neither has a sentence (F-3): a status line is keyed by the
status AND the statement's provenance kind, and today every form is the `rendered` one; any other pair raises. The
GATE_ERROR stages gain `hypotheses` and `provenance`.
Every sentence is ASCII only, so a status line prints the same under any locale (bb F-2).
"""
from __future__ import annotations

import string
from enum import Enum


class Status(str, Enum):
    CERTIFICATE_EMITTED = "CERTIFICATE_EMITTED"
    GATE_ERROR = "GATE_ERROR"
    KERNEL_CHECKED = "KERNEL_CHECKED"
    KERNEL_REJECTED = "KERNEL_REJECTED"
    NOT_TIED = "NOT_TIED"
    AXIOMS_UNCLEAN = "AXIOMS_UNCLEAN"
    INFRA = "INFRA"
    INPUT_REFUSED = "INPUT_REFUSED"
    VACUOUS = "VACUOUS"
    VACUITY_OPEN = "VACUITY_OPEN"
    CONDITIONAL = "CONDITIONAL"                        # R2-1a a-1: no door produces it yet (F-3)
    STATEMENT_UNSIGNED = "STATEMENT_UNSIGNED"          # R2-1a a-1: no door produces it yet (F-3)


#: The `rendered` sentence form of each status a door prints (R2-1a a-1: a form per provenance kind; only `rendered`
#: forms exist, and CONDITIONAL and STATEMENT_UNSIGNED have none until the first door that prints them, U-2).
SENTENCE: dict[Status, str] = {
    Status.CERTIFICATE_EMITTED: "Lean text emitted, NOT kernel-checked (compile it with Lean to check it)",
    Status.GATE_ERROR: ("Telperion failed inside its own {stage} step (a Telperion bug, please report it); "
                        "no Lean emitted"),
    Status.KERNEL_CHECKED: ("the Lean kernel checked a proof of the statement rendered from your input, under clean "
                            "axioms; the Lean shown is a re-assembly of the checked modules (olean digest {digest}), "
                            "not the checked bytes"),
    Status.KERNEL_REJECTED: ("the emitted certificate did not pass the Lean kernel (a Telperion bug, please report "
                             "it); nothing is proved"),
    Status.NOT_TIED: ("the certificate was checked, but it could not be connected to your statement; nothing about "
                      "your statement is proved"),
    Status.AXIOMS_UNCLEAN: "the proof uses an axiom outside the clean set ({names}); it is not accepted as a proof",
    Status.INFRA: "the trusted Lean environment could not be used ({why}); nothing was checked",
    Status.INPUT_REFUSED: "the input was refused before anything ran ({why})",
    Status.VACUOUS: ("the Lean kernel accepted a proof, but the statement is vacuous ({kind}); it says nothing about "
                     "any value; no Lean on stdout: the re-assembly is in --json's lean_block (olean digest {digest})"),
    Status.VACUITY_OPEN: ("the Lean kernel accepted a proof under clean axioms; vacuity is not settled ({cols}) and "
                          "--strict-vacuity was given; no Lean on stdout: the re-assembly is in --json's lean_block "
                          "(olean digest {digest})"),
}

class Rung(str, Enum):
    """L1 (amendment A-2 item 3; Round Two plan v1.1's Track A ladder): what the tool says about a MODULE from a
    recorded run, never about a result. No front door prints a rung, and none has an exit code. L2 (L2 staging 2,
    bb R-703) rests on L1 and a recorded vacuity reading; L3 (L3 staging 2, bb 6bca4511) rests on L2 and a recorded
    tie of the sample on R2's orthant statement (bb F-3: no claim text before its check exists)."""
    L0 = "L0"
    L1 = "L1"
    L2 = "L2"
    L3 = "L3"


#: ASCII only (bb F-2). L1's words name the builder as what it is: the census runs in the emitter-kernel CI job, not
#: in an independent judge (bb R-423 f-3).
RUNG_SENTENCE: dict[Rung, str] = {
    Rung.L0: "not at L1: {reason}",
    Rung.L1: ("built by the emitter-kernel CI job in the pinned environment, not tied: a sample of this module's "
              "output built there, its theorem depending only on the clean axioms, with no refused token, and its "
              "forged twin failed to build at its claim, in run {run} at commit {commit}; no statement was tied, so "
              "nothing about any user's statement is shown"),
    Rung.L2: ("read by the emitter-kernel workflow in the pinned environment, not tied: a sample of this module's "
              "output built there with its forged twin refused, as at L1, and check-built's vacuity reading of "
              "that sample, in run {run} at commit {commit}, found no column vacuous, refuted, inconsistent or in "
              "error, with every hypothesis of the sample read (or none to read); it does not show a witness that "
              "the hypotheses can hold (V4), who stated the statement (V9), or a search for a counterexample (F), "
              "and no statement was tied, so nothing about any user's statement is shown"),
    Rung.L3: ("tied by the emitter-kernel-2 workflow in the pinned environment, on the nonnegative orthant only: a "
              "sample of this module's output, at L2, was placed in the tie path's namespace, and the tie path built "
              "and replayed, from that sample alone, a proof of the statement R2 renders for its polynomial with every "
              "variable assumed nonnegative, in run {run} at commit {commit}, with its forged twin refused and the "
              "run's planted unequal statements not tied; the sample's own theorem is over more of the reals than "
              "the orthant and was not tied, and nothing about any user's statement is shown"),
}
#: The reason a module with a sample but no working must-fail twin gives (v1.1: "sample only", not counted).
SAMPLE_ONLY = "sample only: {why}; not counted"


#: K3-5: the GATE_ERROR stages whose sentence is their own (the user, 2026-12-05), not GATE_ERROR's.
STAGE_SENTENCE: dict[str, str] = {
    "refuted": ("the Lean kernel accepted a proof, but the evaluator reports a counterexample; the evaluator and the "
                "kernel disagree (please report it); no Lean shown"),
    "inconsistent": ("the Lean kernel accepted a proof of a statement that is False after unfolding; the trusted "
                     "environment or Telperion is inconsistent (please report it); no Lean shown"),
}

#: B-4 (bb's ruling on R2B5-H1, section 1): what the RH-program families print, stamp into a file or return about
#: what was and was not established. None is a front-door Status and none has an exit code: no Lean runs on these
#: paths. Built on CERTIFICATE_EMITTED's sentence, so "NOT kernel-checked" keeps one source. ASCII only (bb F-2).
NONKERNEL_SENTENCE: dict[str, str] = {
    "header": ("{n_theorems} theorem(s): " + SENTENCE[Status.CERTIFICATE_EMITTED]
               + "; {n_checks} generation-time Python self-check(s) passed"),
    "conditional": (SENTENCE[Status.CERTIFICATE_EMITTED]
                    + ": a conditional theorem whose hypotheses {hyps} are inputs, not proved here"),
    "ball_winding": "boundary winding N={n} by ball arithmetic (python-flint), not a Lean result",
    "regenerated": "{file} regenerates byte-for-byte (a text comparison; no Lean ran)",
    "not_certified": "NOT certified: {why}; nothing is claimed",
}


def nonkernel_line(key: str, **fields: str) -> str:
    """NONKERNEL_SENTENCE[key] with its fields filled. A missing or an extra field raises ValueError, as status_line
    does (the field names come from string.Formatter().parse of the sentence)."""
    text = NONKERNEL_SENTENCE[key]
    want = {name for _lit, name, _spec, _conv in string.Formatter().parse(text) if name}
    if set(fields) != want:
        raise ValueError(f"{key} takes the fields {tuple(sorted(want))}, not {tuple(sorted(fields))}")
    return text.format(**fields)


#: Round One C-10 (bb Q-3a): the label of the dev loop (telperion.verify, gap_fill, simplify, cert_meta's
#: measure_heartbeats). The module doors of verify and simplify print it first; gap_fill's prints it first only
#: when given --env (R-2e); measure_heartbeats has no door. It says what ran, and nothing about trust.
DEV_LOOP_SENTENCE = ("dev loop, not a trust result: Lean elaborated this in the environment at {env} with that "
                     "environment's own lake and lean; no pinned toolchain, no replay, no statement tie, no sandbox")


def dev_loop_line(*, env: str) -> str:
    """DEV_LOOP_SENTENCE with its one field filled."""
    return DEV_LOOP_SENTENCE.format(env=env)


#: `prove --kernel` exit codes (section 8). 2, 3 and 4 stay prove's (cli._PROVE_EXIT). K3-5: 8 (reserved for K-3
#: until now) is VACUITY_OPEN, and 12 is VACUOUS.
KERNEL_EXIT: dict[Status, int] = {
    Status.KERNEL_CHECKED: 0, Status.KERNEL_REJECTED: 5, Status.NOT_TIED: 6, Status.AXIOMS_UNCLEAN: 7,
    Status.VACUITY_OPEN: 8, Status.INFRA: 9, Status.INPUT_REFUSED: 10, Status.GATE_ERROR: 11, Status.VACUOUS: 12,
    Status.CONDITIONAL: 14, Status.STATEMENT_UNSIGNED: 16,                     # R2-1a a-1 (U-1)
}
RESERVED_EXIT: dict[int, str] = {15: "DISPROVED"}      # R2-1a a-1 (U-1): a schema step of its own, no sentence now

#: The stages a GATE_ERROR line may name: K-0b's certify and emit, K4-5f's family (the rung's family builder, before
#: certify), and the --kernel stages of kernel/verdict (K2-9).
GATE_STAGES: tuple[str, ...] = ("family", "certify", "emit", "validate", "build_stmt", "build_cert", "build_tie", "replay", "tie",
                                "axioms", "audit", "fingerprint", "reassemble", "vacuity", "refuted", "inconsistent",
                                "hypotheses", "provenance")           # R2-1a a-1: rows 14h and 13p

# The format fields each sentence needs; a status line refuses a missing one and one the sentence does not take.
_FIELDS: dict[Status, tuple[str, ...]] = {
    Status.KERNEL_CHECKED: ("digest",), Status.AXIOMS_UNCLEAN: ("names",), Status.INFRA: ("why",),
    Status.INPUT_REFUSED: ("why",), Status.VACUOUS: ("kind", "digest"), Status.VACUITY_OPEN: ("cols", "digest"),
}


def status_line(status: Status, *, emitter: str | None = None, stage: str | None = None, attributed: bool = True,
                provenance: str = "rendered", **fields: str) -> str:
    """The one-line status a front door prints on stderr, e.g. `telperion: CERTIFICATE_EMITTED via DirectPolyaEmitter -
    Lean text emitted, NOT kernel-checked (compile it with Lean to check it)`. GATE_ERROR names its `stage` (certify
    or emit): `telperion: GATE_ERROR at emit - Telperion failed inside its own emit step (...); no Lean emitted`.
    A --kernel status takes its sentence's fields (`digest`, `names`, `why`) as keywords; KERNEL_CHECKED with
    `attributed=False` says "via the tie tactic; the certificate was not used" in place of the emitter.
    R2-1a a-1: `provenance` is the statement's provenance kind; only the `rendered` forms exist, so any other kind,
    and a status with no form (CONDITIONAL, STATEMENT_UNSIGNED), raises ValueError("no sentence form ...")."""
    if provenance != "rendered" or status not in SENTENCE:
        raise ValueError(f"no sentence form for ({status.value}, {provenance}): no door prints it yet")
    if not attributed and status is not Status.KERNEL_CHECKED:
        raise ValueError(f"attributed=False is only for KERNEL_CHECKED, not {status.value}")
    if set(fields) != set(_FIELDS.get(status, ())):
        raise ValueError(f"{status.value} takes the fields {_FIELDS.get(status, ())}, not {tuple(sorted(fields))}")
    if status is Status.GATE_ERROR:
        if stage not in GATE_STAGES:
            raise ValueError(f"GATE_ERROR needs a stage in {GATE_STAGES}, not {stage!r}")
        text = STAGE_SENTENCE.get(stage) or SENTENCE[status].format(stage=stage)
        if stage not in ("family", "certify", "emit"):  # bb s-3: at a kernel stage Lean was emitted, then not shown
            text = text.replace("no Lean emitted", "no Lean shown")
        return f"telperion: {status.value} at {stage} - {text}"
    via = " via the tie tactic; the certificate was not used" if not attributed else f" via {emitter}" if emitter else ""
    return f"telperion: {status.value}{via} - {SENTENCE[status].format(**fields)}"
