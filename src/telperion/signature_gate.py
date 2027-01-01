"""Signature gate: an alias of the syntactic cross-check in telperion.kernel.identity (R1C C-1, O4).

The gate moved, verbatim, into kernel/identity.py, the single statement-identity service (KERNEL_BRIDGE_ARCH v0.3):
there it is the "syntactic cross-check" beside the kernel, fingerprint and frozen ties. Every name stays importable
from here. `forall_type`, `sig_guard_name`, `build_sig_guards`, `SignatureMatch` and `SignatureResult` are identity's
own objects. `check_signatures` passes identity's check the dev-loop runner and the prelude splice, read from this
module at call time, so `verify_lean`, `VerifyResult` and `_splice_prelude` stay names of this module.

conjecture1_proved = False.
"""
from __future__ import annotations

import functools

try:
    from .confine import InputKind, kind_of  # B-2a: the kind of each call's text
except ImportError:                          # run as a script
    from telperion.confine import InputKind, kind_of

try:  # normal package import
    from .kernel import identity as _identity
    from .kernel.identity import (  # noqa: F401
        SignatureMatch, SignatureResult, build_sig_guards, forall_type, sig_guard_name,
    )
    from .negative_control import _splice_prelude
    from .verify import VerifyResult, verify_lean  # noqa: F401
except ImportError:  # run directly
    import os
    import sys

    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from telperion.kernel import identity as _identity
    from telperion.kernel.identity import (  # noqa: F401
        SignatureMatch, SignatureResult, build_sig_guards, forall_type, sig_guard_name,
    )
    from telperion.negative_control import _splice_prelude
    from telperion.verify import VerifyResult, verify_lean  # noqa: F401


def check_signatures(
    content: str,
    *,
    env_dir,
    expected: dict,
    input_kind,
    prelude: str = "",
    allow_axioms=(),
    timeout: int = 600,
    server=None,
) -> SignatureResult:
    """`kernel.identity.check_signatures` with the dev-loop runner (`verify_lean`), bound to the caller's kind (B-2a
    k-5), and `_splice_prelude`."""
    kind_of(input_kind)
    run = functools.partial(verify_lean, input_kind=input_kind)
    return _identity.check_signatures(content, env_dir=env_dir, run=run, splice=_splice_prelude,
                                      expected=expected, prelude=prelude, allow_axioms=allow_axioms,
                                      timeout=timeout, server=server)
