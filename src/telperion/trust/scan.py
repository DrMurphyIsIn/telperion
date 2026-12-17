"""The one Lean declaration scanner (K-0b C6, O2-b; KERNEL_BRIDGE_ARCH v0.3 L0, stdlib only).

`declarations(text)` finds every declaration in the CODE of a Lean text (comments and string literals blanked by
`trust.lexer`, offsets kept), wherever Lean allows it to start: at a line start after any indentation, any
`open ... in` / `set_option ... in` prefixes, any `@[...]` attributes (on the same or earlier lines, doc comments
between) and any modifiers. lint, lean_lint, bundle, vacuity_battery and nonvacuity delegate to it, each keeping
its own kinds.

`unmatched_keywords(text)` is the occurrence check as code: every declaration keyword in the code that
`declarations` did not account for. `refusals(text)` lists the refused tokens in the code. Neither is wired into
any gate in K-0b; K-2's validate refuses on a non-empty `unmatched_keywords`, and Round One C-9 (O12) wires
`refusals` into lean_lint.gated_text, the gate every writer of Lean text goes through.
"""
from __future__ import annotations

import re
from dataclasses import dataclass

from .lexer import lean_segments
from .policy import REFUSED_AXIOMS

KINDS = ("theorem", "lemma", "def", "abbrev", "instance", "example", "axiom", "opaque", "structure", "inductive",
         "class")
MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "local", "scoped")

_ATTR = r"@\[(?:[^\[\]\n]|\[[^\[\]\n]*\])*\]"
_IN_PREFIX = r"(?:(?:open|set_option|omit|include|variable)\b[^\n]*?\bin\b\s*)"
_KIND = r"class\s+inductive|deriving\s+instance|" + "|".join(KINDS)
_DECL = re.compile(
    r"^[ \t]*" + _IN_PREFIX + r"*"
    r"((?:" + _ATTR + r"\s*)*)"
    r"((?:(?:" + "|".join(MODIFIERS) + r")[ \t]+)*)"
    r"(" + _KIND + r")\b[ \t]*([^\s(){}\[\]:,]*)",
    re.M)
_TOKEN = re.compile(r"(?<![\w.'])(" + "|".join(KINDS) + r")(?![\w.'!?])")
_ATTR_LIST = re.compile(_ATTR + r"|\battribute\s*\[(?:[^\[\]\n]|\[[^\[\]\n]*\])*\]")
_REFUSED = re.compile(r"(?<![\w.'])(sorry|admit|native_decide|" +
                      "|".join(re.escape(a) for a in REFUSED_AXIOMS) + r")(?![\w.'!?])")
_REFUSED_REASON = {
    "sorry": "an unfinished proof: the kernel accepts it as a hole (sorryAx)",
    "admit": "an unfinished proof: the kernel accepts it as a hole (sorryAx)",
    "native_decide": ("trusts the compiled evaluator, not the kernel (its axiom: a generated "
                      "_native.native_decide.ax_* on current toolchains, Lean.ofReduceBool on older ones)"),
    **REFUSED_AXIOMS,
}


@dataclass(frozen=True)
class Decl:
    kind: str                     # one of KINDS, or "class inductive" / "deriving instance"
    name: str                     # "" for an anonymous instance or example and for `deriving instance`
    line: int                     # the line of the kind keyword (1-based)
    modifiers: tuple              # e.g. ("private", "noncomputable")
    attributes: bool              # an `@[...]` stands before it
    pos: int                      # offset of the kind keyword in the source text
    end: int                      # offset just past the name (past the keyword when anonymous)


@dataclass(frozen=True)
class Refusal:
    line: int
    what: str
    reason: str


def blank_code(text: str) -> str:
    """`text` with every comment, string, raw-string and char literal replaced by spaces, newlines kept: the same
    length, so an offset or a line in the result is the same offset or line in `text`."""
    return "".join(t if k == "code" else re.sub(r"[^\n]", " ", t) for k, t in lean_segments(text))


def _line(code: str, pos: int) -> int:
    return code.count("\n", 0, pos) + 1


def _decls(code: str) -> list[Decl]:
    out = []
    for m in _DECL.finditer(code):
        kind = " ".join(m.group(3).split())
        name = "" if kind == "deriving instance" else m.group(4)
        end = m.end(4) if name else m.end(3)
        if name.endswith("."):            # `theorem t.{u}`: the universe list is not part of the name
            name, end = name[:-1], end - 1
        out.append(Decl(kind, name, _line(code, m.start(3)), tuple(m.group(2).split()), bool(m.group(1).strip()),
                        m.start(3), end))
    return out


def declarations(text: str) -> list[Decl]:
    """Every declaration in the code of `text`, in order (see the module docstring)."""
    return _decls(blank_code(text))


def unmatched_keywords(text: str) -> list[tuple[int, str]]:
    """(line, keyword) for each declaration keyword in the code of `text` that `declarations` did not account for.
    Keywords inside `@[...]` and `attribute [...]` (e.g. `@[instance]`) are attribute names, not declarations."""
    code = blank_code(text)
    seen = set()
    for d in _decls(code):
        seen.update(m.start() + d.pos for m in _TOKEN.finditer(code[d.pos:d.end + 1]))
    code = _ATTR_LIST.sub(lambda m: " " * len(m.group(0)), code)
    return [(_line(code, m.start()), m.group(1)) for m in _TOKEN.finditer(code) if m.start() not in seen]


def refusals(text: str) -> list[Refusal]:
    """Each refused token in the code of `text` (sorry, admit, native_decide, a refused axiom's name) and each
    `axiom` declaration, in order. Text in comments and strings is not code and is never a refusal."""
    code = blank_code(text)
    out = [(m.start(), Refusal(_line(code, m.start()), m.group(1), _REFUSED_REASON[m.group(1)]))
           for m in _REFUSED.finditer(code)]
    out += [(d.pos, Refusal(d.line, f"axiom {d.name}", "declares an axiom the kernel does not check"))
            for d in _decls(code) if d.kind == "axiom"]
    return [r for _, r in sorted(out, key=lambda x: x[0])]
