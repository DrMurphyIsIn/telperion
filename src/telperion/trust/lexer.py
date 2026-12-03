"""The Lean lexer (K-0b C5, O2-a; KERNEL_BRIDGE_ARCH v0.3 L0, stdlib only): `lean_segments` splits Lean source in
Lean's own lexing order, and `strip_lean_comments`, `normalize_lean`, `strip_string_literals` and `blank_lean_code`
sit on top. Moved VERBATIM from scripts/guard_anchors.py, which loads THIS file by path (it stays stdlib-only and
runs without the package installed; a failed load refuses, there is no fallback copy). tests/test_trust_lexer.py
pins the source identity and the outputs."""
from __future__ import annotations

import re
from typing import List, Tuple


# ---------------------------------------------------------------------------
# Lean text lexing and normalisation: the ONE shared implementation. telperion.missions.verify and
# telperion.checks.negation_probe load and call these (they used to carry copies, which drifted).
# ---------------------------------------------------------------------------

#: A char literal: `'x'`, `'\\n'`, `'\\x41'`, `'\\u{3b1}'` (Lean's escapes). Only where a char literal can start,
#: i.e. not after an identifier character (`h'` is a name, not the start of a literal).
_CHAR_LIT_RE = re.compile(r"'(?:\\x[0-9a-fA-F]{2}|\\u\{[0-9a-fA-F]+\}|\\.|[^\\'\n])'")
_RAW_OPEN_RE = re.compile(r'r(#*)"')


def _ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?.\u00bb"


def lean_segments(text: str) -> List[Tuple[str, str]]:
    """Split Lean source into (kind, text) segments in Lean's own lexing order, one left-to-right pass:
    `comment` (`--` to the end of the line, or a NESTED `/- -/` block, doc comments included; an unterminated block
    swallows the rest, as in Lean), `string` (`"..."` with backslash escapes; an unterminated one runs to the end),
    `raw` (`r"..."`, `r#"..."#`, closed only by the same number of `#`), `char` (`'"'`, `'\\''`, ...), and `code`
    (everything else). Comment markers inside strings, raw strings and char literals are inert, and a `"` inside a
    char literal or a raw string does not open a string (the desync the final re-review demonstrated with
    `r"\\" ++ "`). Concatenating every segment gives back `text`."""
    segs: List[Tuple[str, str]] = []
    code: List[str] = []
    i, n = 0, len(text)

    def push(kind: str, j: int) -> int:
        if code:
            segs.append(("code", "".join(code)))
            code.clear()
        segs.append((kind, text[i:j]))
        return j
    while i < n:
        ch = text[i]
        prev = text[i - 1] if i else " "
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = push("comment", n if j < 0 else j)
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            i = push("comment", j)
        elif ch == "r" and not _ident_char(prev) and _RAW_OPEN_RE.match(text, i):
            hashes = _RAW_OPEN_RE.match(text, i).group(1)
            close = text.find('"' + hashes, i + 2 + len(hashes))
            i = push("raw", n if close < 0 else close + 1 + len(hashes))
        elif ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = push("string", min(n, j + 1))
        elif ch == "'" and not _ident_char(prev) and _CHAR_LIT_RE.match(text, i):
            i = push("char", _CHAR_LIT_RE.match(text, i).end())
        else:
            code.append(ch)
            i += 1
    if code:
        segs.append(("code", "".join(code)))
    return segs


def strip_lean_comments(text: str) -> str:
    """Remove `--` and nested `/- -/` comments; keep string, raw-string and char literals intact (Lean lex order)."""
    return "".join(t for k, t in lean_segments(text) if k != "comment")


def normalize_lean(text: str) -> str:
    text = strip_lean_comments(text)
    text = re.sub(r"\s+", " ", text).strip()
    text = re.sub(r":=\s*by\s+sorry$", "", text).strip()
    text = re.sub(r":=\s*sorry$", "", text).strip()
    return text


def strip_string_literals(text: str) -> str:
    """Blank string and raw-string literals to `""` (char literals and comments are kept as they are). For
    containment the contents are attacker-controlled text: a statement inside a string is not a declaration."""
    return "".join('""' if k in ("string", "raw") else t for k, t in lean_segments(text))


def blank_lean_code(text: str) -> str:
    """Code only: comments dropped, string and raw-string literals replaced by `""` and char literals by `' '`, each
    followed by the newlines it contained, so a line start in the result is a line start in the source (for
    `^namespace` / `^theorem` scans)."""
    out = []
    for k, t in lean_segments(text):
        nl = "\n" * t.count("\n")
        out.append(t if k == "code" else ('""' if k in ("string", "raw") else "' '" if k == "char" else "") + nl)
    return "".join(out)
