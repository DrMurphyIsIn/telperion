"""Statement authors (K-3 K3-3; K3_SHEET v0.2 K3-d, K3-e; bb c-1, c-2, c-3, h-5): who wrote a statement that
`prove --kernel` checks, as distinct from who emitted its certificate.

R2 (kernel/render_ref) renders the statement from the parsed input; the Stmt module holds no emitter text, and TIE
checks that `main`'s type is that statement. So the certificate cannot change the statement (V2), and the statement's
only hypotheses are the domain's `0 ≤ s`, one per symbol (V9 UNCONDITIONAL by the template's construction, pinned by
a test on render_ref's output).

This is a table of its own, NOT a row of emitter_sensitivity.REGISTRY: R2 is not an emitter, and the registry is
iterated in several places (emitter listings, "every emitter has ..." checks) that must not see it (c-2). Only label
v3 reads it, on the --kernel path after TIE MATCH (c-1)."""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class StatementAuthor:
    v2: str              # the exact V2 text label v3 accepts for this author, and no other
    v9: str              # V9, declared by the author's construction, never inferred


STATEMENT_AUTHORS: dict[str, StatementAuthor] = {
    "R2": StatementAuthor(
        v2="NOT_APPLICABLE(statement rendered by R2 from the input; the certificate cannot change it)",
        v9="UNCONDITIONAL"),
}
