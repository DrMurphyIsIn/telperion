"""What a Telperion front door may say it did (K-0a, user decision D-1; KERNEL_BRIDGE_ARCH v0.3 L0, stdlib only).

This module is the only source of the sentences that describe a result's trust status. In K-0a there is ONE status,
CERTIFICATE_EMITTED: `telperion prove` certified a goal and emitted Lean text, which the Lean kernel checks only when
someone builds it. Every other status (KERNEL_CHECKED, KERNEL_REJECTED, NOT_TIED, ...) is added at the milestone that
first produces it, with its sentence reviewed there, so no claim text ships before its check exists (bb F-3).
Every sentence is ASCII only, so a status line prints the same under any locale (bb F-2).
"""
from __future__ import annotations

from enum import Enum


class Status(str, Enum):
    CERTIFICATE_EMITTED = "CERTIFICATE_EMITTED"


SENTENCE: dict[Status, str] = {
    Status.CERTIFICATE_EMITTED: "Lean text emitted, NOT kernel-checked (compile it with Lean to check it)",
}


def status_line(status: Status, *, emitter: str | None = None) -> str:
    """The one-line status a front door prints on stderr, e.g. `telperion: CERTIFICATE_EMITTED via DirectPolyaEmitter -
    Lean text emitted, NOT kernel-checked (compile it with Lean to check it)`."""
    via = f" via {emitter}" if emitter else ""
    return f"telperion: {status.value}{via} - {SENTENCE[status]}"
