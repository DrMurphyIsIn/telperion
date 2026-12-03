"""Lean text helpers (K-0b C2, O3-a): a dotted name as a Lean `Name` literal, and a Python string as a Lean string
literal. Moved VERBATIM from closure_audit (which re-exports them), so that nothing under checks/ imports
closure_audit."""
from __future__ import annotations

import json
import re

_IDENT_COMPONENT = re.compile(r"^[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏][\w'!?Ͱ-Ͽἀ-῿℀-⅏₀-₉ₐ-ₜᵢ-ᵪ]*$")


def lean_name_literal(name: str) -> str:
    """A backtick ``Name`` literal for a dotted Lean name, guillemet-quoting any component
    that is not a plain identifier (``\\`Foo.«bar baz».qux``).  Single backtick: the name
    need not exist at elaboration time, so a missing target is REPORTED, not a Lean error."""
    parts = name.split(".")
    if any(p == "" for p in parts):
        raise ValueError(f"malformed Lean name {name!r}")
    out = []
    for p in parts:
        if _IDENT_COMPONENT.match(p) and not p[0].isdigit():
            out.append(p)
        else:
            if "»" in p:
                raise ValueError(f"cannot quote Lean name component {p!r}")
            out.append(f"«{p}»")
    return "`" + ".".join(out)


def lean_string_literal(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)
