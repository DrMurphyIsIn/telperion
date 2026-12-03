"""Kernel policy (spec 5.1): a Lean toolchain floor with a shrink-only exception list, and judge configs that
never turn the second kernel (nanoda) off except for re-judged heavy nodes.

Lean v4.33.1 fixed kernel soundness bugs (#14806 order-dependent defeq cache, #14807 is_prop on a stuck type,
#14808 recursor checks, #14582 non-uniform inductives, #14849 numeral size). v4.34.1 is the first line we pin
that carries them; older projects are allowed only by name, on a list meant to shrink.

A project is the directory of a tracked `lean-toolchain`, or an island (step 6): `islands/<name>`, whose toolchain
is its island.toml's. An island's toolchain is held to the same floor, so registering a library cannot bypass it.
"""
from __future__ import annotations

# K-0b C3 (O3-b): thin aliases for one release. The floor and the toolchain parser live in trust.policy; the repo scan
# and judge_config_problems in missions/kernel_policy_scan (resolved lazily below, so importing this module does not
# import the missions package).
from ..trust.policy import TOOLCHAIN_FLOOR as FLOOR  # noqa: F401
from ..trust.policy import _TC, below_floor, parse_toolchain  # noqa: F401

_SCAN = ("find_projects", "load_exceptions", "shrink_problems", "policy_problems", "judge_config_problems",
         "_projects", "_island_projects", "_tracked_paths", "_tracked_toolchain_paths", "_parse_exceptions_text")


def __getattr__(name: str):
    if name in _SCAN:
        from ..missions import kernel_policy_scan
        return getattr(kernel_policy_scan, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
