"""The trust policy (K-0b C1, O1; KERNEL_BRIDGE_ARCH v0.3 L0, stdlib only): the one source of the axiom whitelist, the
refused axioms, the Lean toolchain floor and the library roots. Every older definition in the package is an alias of a
name here (comparator.CLEAN_AXIOMS, missions/compose.CLEAN_AXIOMS, missions/nanoda_direct.PERMITTED_AXIOMS,
islands._CLEAN, verify._MATHLIB_AXIOMS, checks/kernel_policy.FLOOR, closure_audit.DEFAULT_LIBRARY_ROOTS); only
scripts/guard_anchors.py keeps its own literal, because it is stdlib-only and runs outside the package, and a parity
test pins it. tests/test_trust_policy.py fails on any new literal axiom set elsewhere."""
from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from typing import Iterable

#: The axioms Mathlib itself is built on, in the order the comparator configs list them.
CLEAN_AXIOMS_ORDERED: tuple[str, ...] = ("propext", "Quot.sound", "Classical.choice")
CLEAN_AXIOMS: frozenset[str] = frozenset(CLEAN_AXIOMS_ORDERED)

#: Axioms that are refused by name, each with its reason.
REFUSED_AXIOMS: dict[str, str] = {
    "sorryAx": "an unfinished proof (`sorry`) proves anything",
    "Lean.ofReduceBool": "native evaluation (`native_decide`): trusts compiled code, not the kernel",
    "Lean.trustCompiler": "trusts the compiler, not the kernel",
}

#: The first Lean line carrying the v4.33.1 kernel soundness fixes (see checks/kernel_policy).
TOOLCHAIN_FLOOR = "leanprover/lean4:v4.34.1"

#: Root modules that count as "library": their constants are tallied, not listed, and never unfolded by the probes.
LIBRARY_ROOTS: tuple[str, ...] = (
    "Init", "Lean", "Std", "Batteries", "Mathlib", "Aesop", "Qq", "ProofWidgets",
    "Plausible", "LeanSearchClient", "ImportGraph", "Lake", "Cli",
)


# parse_toolchain and below_floor moved VERBATIM from checks/kernel_policy (K-0b C3, O3-b).
_TC = re.compile(r"^leanprover/lean4:v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?$")


def parse_toolchain(s: str) -> tuple[int, int, int, int, int]:
    m = _TC.match(s.strip())
    if not m:
        raise ValueError(f"cannot parse Lean toolchain {s.strip()!r}")
    maj, mi, pa, rc = m.groups()
    return (int(maj), int(mi), int(pa), 0 if rc else 1, int(rc or 0))


def below_floor(toolchain: str) -> bool:
    return parse_toolchain(toolchain) < parse_toolchain(TOOLCHAIN_FLOOR)



@dataclass(frozen=True)
class TrustPolicy:
    clean_axioms: frozenset[str]
    refused_axioms: frozenset[str]
    toolchain_floor: str
    library_roots: tuple[str, ...]
    memory_mb: int
    heartbeats: int


DEFAULT_POLICY = TrustPolicy(clean_axioms=CLEAN_AXIOMS, refused_axioms=frozenset(REFUSED_AXIOMS),
                             toolchain_floor=TOOLCHAIN_FLOOR, library_roots=LIBRARY_ROOTS,
                             memory_mb=8192, heartbeats=200000)


def classify_axioms(axioms: Iterable[str], policy: TrustPolicy = DEFAULT_POLICY
                    ) -> tuple[tuple[str, ...], tuple[str, ...], tuple[str, ...]]:
    """(clean, refused, other) in input order: an axiom is clean, refused by name, or neither."""
    clean, refused, other = [], [], []
    for a in axioms:
        (clean if a in policy.clean_axioms else refused if a in policy.refused_axioms else other).append(a)
    return tuple(clean), tuple(refused), tuple(other)


def policy_digest(policy: TrustPolicy = DEFAULT_POLICY) -> str:
    """sha256 of the policy's canonical JSON (sets sorted): equal policies, equal digests."""
    doc = {"clean_axioms": sorted(policy.clean_axioms), "refused_axioms": sorted(policy.refused_axioms),
           "toolchain_floor": policy.toolchain_floor, "library_roots": list(policy.library_roots),
           "memory_mb": policy.memory_mb, "heartbeats": policy.heartbeats}
    return hashlib.sha256(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
