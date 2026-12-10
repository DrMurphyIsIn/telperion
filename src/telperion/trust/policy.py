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
import tomllib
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

#: K-5 (bb Z-2, a2a9c87b): the one toolchain whose pinned trusted env check-built's composite sections have run on.
#: Held by three ties: check-built's set-up refuses (INFRA) a trusted env of any other toolchain before any Lean
#: (lean_replay.run_replay's `pinned_toolchain`); a Lean-free test pins it to the lean-checks workflow's
#: LEAN_TOOLCHAIN and above the floor; and a row of the K-5 Lean block against the pinned env itself. Islands on any
#: other toolchain get no new record from check-built (K5_4_NOTE v0.2 z-1).
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"

#: K-5 (K5-2 c-4, e-2; K5-4a z-3; bb v-3: one definition, read by kernel.pipeline and the CLI): the most theorems in
#: ONE check-built composite replay, and in one check-built run (four composites). G7-5b (G7_5b_NOTE v0.1; bb u-2,
#: a8a63ea7): measured, not "the largest island": G7-5's G5d, the largest count whose peak RSS is at or under 6.8e9
#: (0.2e9 under the 7.0e9 line) on the heaviest subject measured. G7-5c (bb 7fffaf5b m-1): the G7-6 run measured a
#: heavier subject than the goals, zeta-zeros-v2's statements: 6.874e9 at 8 theorems, 6.633e9 at 4 (the peak follows
#: the subject's imports more than the count), so the bound is 4. Lean's own --memory limit (8192 MB) stops a runaway;
#: a composite crossing it reads ERROR, failing closed. The run bound stays 32 (eight composites).
CHECK_COMPOSITE_MAX = 4
CHECK_RUN_MAX = 32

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


# The exceptions file's parser, moved VERBATIM from missions/kernel_policy_scan (K-0b C7), so that pinned_env (L1)
# reads the same entries the kernel-policy scan checks.
def parse_exceptions_text(text: str, source: str) -> dict[str, dict]:
    """Shared by load_exceptions and shrink_problems: parse exceptions TOML *text*
    (not yet read from a path — a base-ref blob has no path of its own), reporting
    problems against *source* (a path, or a ref-qualified label for a base blob)."""
    try:
        doc = tomllib.loads(text)
    except tomllib.TOMLDecodeError as e:
        raise ValueError(f"exceptions file {source}: not valid TOML: {e}") from e
    result: dict[str, dict] = {}
    for i, e in enumerate(doc.get("exception", [])):
        for key in ("project", "toolchain", "reason"):
            if key not in e:
                raise ValueError(f"exceptions file {source}: entry {i} is missing '{key}'")
        name = e["project"]
        if name in result:
            raise ValueError(f"exceptions file {source}: duplicate project '{name}'")
        result[name] = {"toolchain": e["toolchain"], "reason": e["reason"]}
    return result


def excepted_label(project: str) -> str:
    """What every result made on a below-floor env under `project`'s exception carries (K-0b C7, bb condition 2)."""
    return f"BELOW_FLOOR(excepted: {project})"



@dataclass(frozen=True)
class TrustPolicy:
    clean_axioms: frozenset[str]
    refused_axioms: frozenset[str]
    toolchain_floor: str
    library_roots: tuple[str, ...]
    memory_mb: int
    heartbeats: int


#: Lean's --memory bound for a replay run (MB), and the heartbeat budget of a replay and of each probe. The ONE
#: definition (K-0b C11, bb N-2): lean_replay.DEFAULT_MEMORY_MB and negation_probe.HEARTBEATS are aliases of these.
DEFAULT_MEMORY_MB = 8192
DEFAULT_HEARTBEATS = 200000

#: K-4 K4-2: the most goals in one round of `prove --kernel --goals` (kernel/batch.prove_batch's round_max default; sheet
#: v0.4 2.4). 4 is the largest round size measured through this door on real Lean, in the K-4 block. The registered
#: rule (the largest measured size whose peak RSS is at or below 7.0e9 bytes) allows 8, measured at the API only and
#: kept as headroom: the door has not run a round above 4, and the measured goals were small; a round of larger goals
#: can sit higher. TELPERION_KERNEL_ROUND_MAX can lower it, never raise it.
BATCH_MAX = 4

DEFAULT_POLICY = TrustPolicy(clean_axioms=CLEAN_AXIOMS, refused_axioms=frozenset(REFUSED_AXIOMS),
                             toolchain_floor=TOOLCHAIN_FLOOR, library_roots=LIBRARY_ROOTS,
                             memory_mb=DEFAULT_MEMORY_MB, heartbeats=DEFAULT_HEARTBEATS)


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
