"""K-5 (K5_NOTE v0.4 section 3.2 a-1; bb ea9b655d s-1 to s-7): which declaration of a source file a Door B check's
FULLY QUALIFIED theorem name is, so that the text columns of label v3 (V1[text], V5[text], V8[text]) are read from
that declaration and from no other.

The text scans (vacuity_battery.v1_text, v5_text, v8_text) key a declaration by the name as DECLARED, and the
trust scanner does not track namespaces: `namespace A.B` + `theorem t` is keyed "t", and a second `theorem t` in
another namespace shares that key. Those scans are unchanged (s-6: the kernel path and the 35 corpus labels read them
as before). This module is a narrow text model of how Lean names a declaration, used by Door B only. A wrong key
would hand one theorem another's PASS on a gating column, so it gives up early: whatever it does not model gives NO
key, and the caller's text columns are then open (NOT_RUN / UNCHECKED[text]), the fail-closed side.

- s-1: it walks the code with comments and strings blanked (trust.scan.blank_code, the trust lexer), never raw text.
- s-2: `namespace X` and `section [X]` open a scope; `end X` must close the innermost scope and carry its name
  exactly (a bare `end` closes only an unnamed section). A mismatch, an `end` with nothing open, or a scope left open
  at the end of the file gives no key for the whole file. A section never changes the prefix. By design (bb t-2),
  `end A.B` closing `namespace A` and `namespace B` together, which Lean accepts, is a mismatch here: no key.
- s-3: a declared dotted name is appended to the open namespaces' prefix (`theorem A.B.w` inside `namespace C` is
  C.A.B.w); only a leading `_root_.` resets the prefix.
- s-4: the whole file gives no key if it holds any of GIVE_UP (commands that define syntax or run code, `export`,
  `mutual`) or an `open ... in` prefix; a `private` declaration has no key (its real name is not the dotted one).
- t-1 (bb 05b64c2a): the whole file gives no key if its code holds `#exit` (Lean stops reading there, so a
  `theorem` after it is not the module's) or a backtick directly followed by `(` (a syntax quotation, which needs
  no `macro` keyword and may hold a `theorem` line that is syntax, not a declaration).
- s-5: a key is used only when the qualified name occurs exactly once among the file's keys; the short name is never
  used for a qualified constant.
A net behind it, not the rule: where an [elab] value exists, vacuity_battery.combine_v8 turns a text/elab
disagreement into a blocking DISCREPANCY, so a wrong key often shows there too."""
from __future__ import annotations

import re

from .trust.scan import blank_code, declarations

#: s-4: any of these commands anywhere in the code gives no key for the whole file
GIVE_UP = ("macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat", "run_cmd", "initialize",
           "export", "mutual", "notation", "infix", "infixl", "infixr", "prefix", "postfix")
_W = r"(?<![\w.'«»])({})(?![\w.'!?»])"
_GIVE_UP = re.compile(_W.format("|".join(map(re.escape, GIVE_UP))))
_NOT_READ = re.compile(r"(?<![\w.'«»])#exit(?![\w.'!?»])|`\(")   # t-1: `#exit`, a syntax quotation
_OPEN_IN = re.compile(r"(?<![\w.'«»])open\b[^\n]*?\bin\b")
_NAME = r"[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*"
_SCOPE = re.compile(r"(?<![\w.'«»])(namespace|section|end)(?![\w.'!?»])[ \t]*(" + _NAME + r")?")
SENTINEL = "TelperionDoorBTarget"


def qualified_names(text: str) -> list[tuple[str, object]] | None:
    """[(fully qualified name, trust.scan.Decl)] for each named, non-private declaration of `text`, in order; None
    when the file gives no key at all (s-2, s-4)."""
    code = blank_code(text)
    if _GIVE_UP.search(code) or _OPEN_IN.search(code) or _NOT_READ.search(code):
        return None
    events = [(m.start(), "scope", m.group(1), m.group(2) or "") for m in _SCOPE.finditer(code)]
    events += [(d.pos, "decl", d, None) for d in declarations(text) if d.name]
    events.sort(key=lambda e: e[0])
    stack: list[tuple[str, str]] = []                   # (kind, name), innermost last
    out = []
    for _pos, what, a, b in events:
        if what == "scope":
            if a in ("namespace", "section"):
                if a == "namespace" and not b:
                    return None
                stack.append((a, b))
            else:                                       # `end [X]`: closes the innermost scope, by its exact name
                if not stack or stack[-1][1] != b:
                    return None
                stack.pop()
            continue
        d = a
        if "private" in d.modifiers:
            continue
        name = d.name
        if name.startswith("_root_."):
            q = name[len("_root_."):]
        else:
            prefix = ".".join(n for k, n in stack if k == "namespace")
            q = f"{prefix}.{name}" if prefix else name
        out.append((q, d))
    if stack:
        return None
    return out


def keyed_text(text: str, qualified: str) -> tuple[str, str] | None:
    """(text with the ONE declaration named `qualified` renamed to SENTINEL, SENTINEL), so that the text scans read
    exactly that declaration under a key no other has; None when there is no unique key (s-5), the file gives no key,
    or SENTINEL already occurs in it. The rest of the file (other declarations, stubs) is unchanged."""
    keys = qualified_names(text)
    if keys is None or SENTINEL in text:
        return None
    matches = [d for q, d in keys if q == qualified]
    if len(matches) != 1:
        return None
    d = matches[0]
    start = d.end - len(d.name)
    if text[start:d.end] != d.name:
        return None
    return text[:start] + SENTINEL + text[d.end:], SENTINEL
