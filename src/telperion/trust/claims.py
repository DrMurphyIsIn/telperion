"""What a Telperion front door may say it did (K-0a, user decision D-1; KERNEL_BRIDGE_ARCH v0.3 L0, stdlib only).

This module is the only source of the sentences that describe a result's trust status. In K-0a there is ONE status,
CERTIFICATE_EMITTED: `telperion prove` certified a goal and emitted Lean text, which the Lean kernel checks only when
someone builds it. K-0b C9 adds GATE_ERROR: Telperion's own certify or emit step failed (not a refusal of the goal),
so no Lean was emitted. Every other status (KERNEL_CHECKED, KERNEL_REJECTED, NOT_TIED, ...) is added at the milestone
that first produces it, with its sentence reviewed there, so no claim text ships before its check exists (bb F-3).
Every sentence is ASCII only, so a status line prints the same under any locale (bb F-2).
"""
from __future__ import annotations

from enum import Enum


class Status(str, Enum):
    CERTIFICATE_EMITTED = "CERTIFICATE_EMITTED"
    GATE_ERROR = "GATE_ERROR"


SENTENCE: dict[Status, str] = {
    Status.CERTIFICATE_EMITTED: "Lean text emitted, NOT kernel-checked (compile it with Lean to check it)",
    Status.GATE_ERROR: ("Telperion failed inside its own {stage} step (a Telperion bug, please report it); "
                        "no Lean emitted"),
}


def status_line(status: Status, *, emitter: str | None = None, stage: str | None = None) -> str:
    """The one-line status a front door prints on stderr, e.g. `telperion: CERTIFICATE_EMITTED via DirectPolyaEmitter -
    Lean text emitted, NOT kernel-checked (compile it with Lean to check it)`. GATE_ERROR names its `stage` (certify
    or emit): `telperion: GATE_ERROR at emit - Telperion failed inside its own emit step (...); no Lean emitted`."""
    if status is Status.GATE_ERROR:
        if stage not in ("certify", "emit"):
            raise ValueError(f"GATE_ERROR needs stage 'certify' or 'emit', not {stage!r}")
        return f"telperion: {status.value} at {stage} - {SENTENCE[status].format(stage=stage)}"
    via = f" via {emitter}" if emitter else ""
    return f"telperion: {status.value}{via} - {SENTENCE[status]}"
