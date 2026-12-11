"""The one Lean name rule (K-2, K2_SHEET v0.3 §4). Stdlib only (L0).

A name `prove --kernel` accepts is ASCII: components separated by `.`, none empty, each `[A-Za-z][A-Za-z0-9_]*`
(a LEADING LETTER, bb G-1: `_` is a hole and `_root_` escapes a namespace), none a Lean keyword or term word
(LEAN_KEYWORDS) and none a script placeholder (`__X__`). Lean allows more (a trailing `!`/`?`,
Greek, subscripts, guillemets); all of it is refused here, for confusables, normalization and notation tokens. In
K-2 only kernel/validate uses this rule; the fingerprint, audit and probe name checks adopt it later.

B-2 pass 2 (RV-11; bb Q-2, Q-3): a name, or a component of it, that kernel/validate's module check would refuse
(trust.lean_tokens: COMMAND_KEYWORDS, K1A_TOKENS, or a COMMAND_PREFIXES prefix) is refused here too, so it is refused
up front as an input, not later as GATE_ERROR at validate."""
from __future__ import annotations

import re

from .lean_tokens import COMMAND_KEYWORDS, COMMAND_PREFIXES, K1A_TOKENS

LEAN_KEYWORDS: tuple[str, ...] = (
    "theorem", "lemma", "def", "abbrev", "instance", "example", "axiom", "opaque", "structure", "inductive", "class",
    "namespace", "section", "end", "open", "variable", "universe", "import", "export", "mutual", "where", "with",
    "fun", "let", "have", "show", "from", "by", "do", "then", "else", "if", "match", "at", "in", "deriving",
    "private", "protected", "noncomputable", "partial", "unsafe", "local", "scoped", "attribute", "macro", "syntax",
    "notation", "infix", "prefix", "postfix", "elab", "initialize", "set_option", "Type", "Sort", "Prop",
    # bb G-1: term words that cannot be binders
    "sorry", "admit", "calc", "for", "return", "try", "catch", "finally", "unless", "mut", "nomatch", "nofun",
    "suffices", "using", "extends", "omit", "include", "forall", "exists", "this",
)

_COMPONENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
_PLACEHOLDER = re.compile(r"__[A-Za-z0-9_]*__")


def check_name(name: str) -> tuple[str, ...]:
    """The components of `name` under the one rule; ValueError naming the first offending component otherwise."""
    if not isinstance(name, str) or not name:
        raise ValueError(f"not a Lean name: {name!r}")
    parts = tuple(name.split("."))
    for c in parts:
        if not _COMPONENT.fullmatch(c):
            raise ValueError(f"Lean name {name!r}: component {c!r} is not [A-Za-z][A-Za-z0-9_]*")
        if c in LEAN_KEYWORDS:
            raise ValueError(f"Lean name {name!r}: component {c!r} is a Lean keyword")
        if _PLACEHOLDER.fullmatch(c):
            raise ValueError(f"Lean name {name!r}: component {c!r} has the form of a script placeholder")
    for c in (name, *parts):                            # B-2 pass 2 (RV-11): the module check's one list
        if c in COMMAND_KEYWORDS or c in K1A_TOKENS or c.startswith(COMMAND_PREFIXES):
            raise ValueError(f"Lean name {name!r}: component {c!r} is a token Telperion's module check refuses")
    return parts
