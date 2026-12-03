"""Build one Lean module from text with the pinned `lean` (K-0b C8; KERNEL_BRIDGE_ARCH v0.3 L2, kernel/build.py).

The implementation lives at L1 in checks/build.py (K-0b C11, bb P-1), so that checks/fingerprint uses it without an
upward import; this module re-exports it for the kernel pipeline (K-1, K-2)."""
from __future__ import annotations

from ..checks.build import BuildResult, build_module  # noqa: F401  (re-exported)
