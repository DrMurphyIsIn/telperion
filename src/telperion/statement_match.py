"""Statement match: an alias of the syntactic cross-check in telperion.kernel.identity (R1C C-1, O4).

The checks moved, verbatim, into kernel/identity.py, the single statement-identity service (KERNEL_BRIDGE_ARCH
v0.3): there they are the "syntactic cross-check" beside the kernel, fingerprint and frozen ties. Every name stays
importable from here. `StatementMatchResult`, `statement_match_example` and `_safe` are identity's own objects;
`statement_match_check` and `def_identity_check` pass identity's checks the dev-loop runner,
`telperion.verify.verify_lean`, read at call time.

conjecture1_proved = False.
"""
from __future__ import annotations

import functools

from .confine import InputKind, kind_of  # B-2a: the kind of each call's text

from .kernel import identity as _identity
from .kernel.identity import StatementMatchResult, _safe, statement_match_example  # noqa: F401


def statement_match_check(intended, *, env_dir, input_kind, imports=("import Mathlib",),
                          prelude="", allow_axioms=(), batch=True):
    """`kernel.identity.statement_match_check` with the dev-loop runner (`telperion.verify.verify_lean`), bound to the
    caller's kind (B-2a k-5)."""
    kind_of(input_kind)
    from .verify import verify_lean
    run = functools.partial(verify_lean, input_kind=input_kind)
    return _identity.statement_match_check(intended, env_dir=env_dir, run=run, imports=imports,
                                           prelude=prelude, allow_axioms=allow_axioms, batch=batch)


def def_identity_check(name, binder, intended_body, *, env_dir, input_kind,
                       imports=("import Mathlib",), prelude=""):
    """`kernel.identity.def_identity_check` with the dev-loop runner (`telperion.verify.verify_lean`), bound to the
    caller's kind (B-2a k-5)."""
    kind_of(input_kind)
    from .verify import verify_lean
    run = functools.partial(verify_lean, input_kind=input_kind)
    return _identity.def_identity_check(name, binder, intended_body, env_dir=env_dir, run=run,
                                        imports=imports, prelude=prelude)
