"""Soundness / honesty lint of emitted Lean text — the "green build != proved" gate.

This module COMPLEMENTS ``telperion.lint`` (which owns the structural failure
classes: unfilled template holes, missing provenance header, empty binders,
delimiter balance, duplicate declaration names).  It does NOT re-check any of
those.  Instead it targets the failure class where CI turns green but nothing
was actually proved:

  * ``sorry`` / ``admit``          — an incomplete proof that the kernel accepts
                                      as an axiom-like hole (ERROR).
  * ``axiom`` declarations         — smuggled axioms bypass the kernel's trust
                                      (ERROR).
  * decorative / trivial stubs     — ``theorem foo : True := trivial`` and kin,
                                      the ``Prop := True`` placeholder class from
                                      a real Lean audit where "no sorry" was
                                      misleading (WARN).
  * missing type ascription        — ``theorem foo ... := ...`` with no top-level
                                      ``:``: a value binding masquerading as a
                                      theorem, so the "statement" is whatever the
                                      body infers to (ERROR).
  * empty tactic block             — ``:= by`` with nothing after it (ERROR).

This is a PRE-CI HEURISTIC, not a Lean parser — the kernel remains the real
check.  Comments (``--`` line, ``/- -/`` block) and string literals are stripped
coarsely before scanning so a ``sorry`` in a doc comment is never flagged; the
stripping preserves line numbers so reported lines stay accurate.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from .trust.scan import declarations, refusals


@dataclass(frozen=True)
class LeanLintIssue:
    line: int
    code: str
    severity: str  # "error" | "warn"
    message: str


class LeanLintError(ValueError):
    pass


# --- coarse comment / string stripping (line-count preserving) --------------

def _strip_comments_and_strings(text: str) -> str:
    """Blank out ``--`` line comments, ``/- -/`` block comments (nestable), and
    ``"..."`` string literals, replacing their contents with spaces so that
    line and column counts — and thus reported line numbers — are preserved.
    """
    out: list[str] = []
    i, n = 0, len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        ch = text[i]
        two = text[i : i + 2]
        if ch == "\n":
            in_line_comment = False  # line comments end at newline
            out.append("\n")
            i += 1
            continue
        if in_line_comment:
            out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if two == "/-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if two == "-/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append(" ")
            i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n and text[i + 1] != "\n":
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append(" ")
            i += 1
            continue
        # not in any comment/string
        if two == "/-":
            block_depth += 1
            out.append("  ")
            i += 2
            continue
        if two == "--":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


# --- declaration scanning ---------------------------------------------------

_DECL_KINDS = ("theorem", "lemma")      # the declarations checked (K-0b C6: trust.scan finds them)
_TRIVIAL_STMT = re.compile(r":\s*(?:True|Prop)\s*(?::=|$)")
_TRIVIAL_BODY = re.compile(r":=\s*(?:by\s+)?(?:trivial|True\.intro|rfl)\s*$")


def _line_of(stripped: str, pos: int) -> int:
    return stripped.count("\n", 0, pos) + 1


def _declaration_spans(stripped: str):
    """Yield (name, start_pos, end_pos, body_text) for each theorem/lemma.

    A declaration runs from its keyword to the start of the next top-level
    declaration keyword (theorem/lemma/def/axiom/namespace/end) or EOF.
    """
    decls = declarations(stripped)
    # a declaration starts at the start of its keyword's line, as before (K-0b C6)
    starts = [
        (stripped.rfind("\n", 0, d.pos) + 1, d.name)
        for d in decls if d.kind in _DECL_KINDS
    ]
    # boundaries: any of these keywords at line start ends the previous decl
    bounds = [
        m.start()
        for m in re.finditer(
            r"^(?:noncomputable\s+)?(?:theorem|lemma|def|axiom|namespace|end|instance|example)\b",
            stripped,
            re.M,
        )
    ]
    bounds += [stripped.rfind("\n", 0, d.pos) + 1 for d in decls]   # every declaration trust.scan sees ends one
    bounds.append(len(stripped))
    bounds = sorted(set(bounds))
    for start, name in starts:
        end = next(b for b in bounds if b > start)
        yield name, start, end, stripped[start:end]


def lint_lean_text(text: str, *, path: str | None = None) -> list[LeanLintIssue]:
    issues: list[LeanLintIssue] = []
    stripped = _strip_comments_and_strings(text)

    # 1. sorry / admit (whole-word, in code only)
    for m in re.finditer(r"\b(sorry|admit)\b", stripped):
        issues.append(
            LeanLintIssue(
                line=_line_of(stripped, m.start()),
                code="SORRY",
                severity="error",
                message=(
                    f"`{m.group(1)}` — incomplete proof; the kernel accepts it as a "
                    "hole, making CI green while proving nothing"
                ),
            )
        )

    # 2. axiom declarations
    for m in re.finditer(r"^(?:noncomputable\s+)?axiom\s+([A-Za-z0-9_'.]+)", stripped, re.M):
        issues.append(
            LeanLintIssue(
                line=_line_of(stripped, m.start()),
                code="AXIOM",
                severity="error",
                message=(
                    f"`axiom {m.group(1)}` — smuggled axiom bypasses the kernel's trust"
                ),
            )
        )

    # 3/4/5. per-declaration checks
    for name, start, _end, body in _declaration_spans(stripped):
        line = _line_of(stripped, start)

        # locate the top-level `:=` (the value separator) if any: one at bracket-depth 0, so a `let x := ...`
        # inside a binder is not taken for it (Round One C-9: the empty-band theorem's hArb binder)
        assign_pos = _toplevel_assign(body)

        # 4. missing type ascription: no top-level `:` before `:=`
        head = body if assign_pos == -1 else body[:assign_pos]
        # a top-level `:` is one not inside brackets
        if _has_toplevel_colon(head):
            has_ascription = True
        else:
            has_ascription = False
        if assign_pos != -1 and not has_ascription:
            issues.append(
                LeanLintIssue(
                    line=line,
                    code="NO_ASCRIPTION",
                    severity="error",
                    message=(
                        f"theorem/lemma `{name}` has no top-level `:` type ascription "
                        "before `:=` — a value binding masquerading as a theorem"
                    ),
                )
            )

        # 5. empty tactic block: `:= by` then only whitespace to end
        if assign_pos != -1:
            tail = body[assign_pos:]
            if re.fullmatch(r":=\s*by\s*", tail):
                issues.append(
                    LeanLintIssue(
                        line=line,
                        code="EMPTY_TACTIC",
                        severity="error",
                        message=(
                            f"theorem/lemma `{name}` has an empty `:= by` tactic block"
                        ),
                    )
                )

        # 3. trivial / decorative stub (WARN)
        collapsed = " ".join(body.split())
        stmt_trivial = bool(_TRIVIAL_STMT.search(collapsed))
        body_trivial = bool(_TRIVIAL_BODY.search(collapsed))
        if stmt_trivial or body_trivial:
            issues.append(
                LeanLintIssue(
                    line=line,
                    code="TRIVIAL_STUB",
                    severity="warn",
                    message=(
                        f"theorem/lemma `{name}` is a decorative stub "
                        "(`: True`/`: Prop` statement or trivial proof) — "
                        "`no sorry` can hide a `Prop := True` placeholder here"
                    ),
                )
            )

    issues.sort(key=lambda x: (x.line, x.code))
    return issues


def _has_toplevel_colon(head: str) -> bool:
    """True if ``head`` contains a ``:`` at bracket-depth 0 (a real type
    ascription), ignoring the ``:`` inside ``:=`` (which won't appear here since
    head is sliced before ``:=``).
    """
    depth = 0
    opens = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    closers = {")", "]", "}", "⟩"}
    for ch in head:
        if ch in opens:
            depth += 1
        elif ch in closers:
            if depth > 0:
                depth -= 1
        elif ch == ":" and depth == 0:
            return True
    return False


def _toplevel_assign(body: str) -> int:
    """The offset of the first ``:=`` at bracket-depth 0 in ``body``, or -1."""
    depth = 0
    opens = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
    closers = {")", "]", "}", "⟩"}
    for i, ch in enumerate(body):
        if ch in opens:
            depth += 1
        elif ch in closers:
            if depth > 0:
                depth -= 1
        elif ch == ":" and depth == 0 and body.startswith(":=", i):
            return i
    return -1


def lint_lean_file(path) -> list[LeanLintIssue]:
    p = Path(path)
    return lint_lean_text(p.read_text(encoding="utf-8"), path=str(p))


def check_lean_text(text: str, *, path=None, strict: bool = False) -> None:
    """Raise ``LeanLintError`` if any error-severity issue exists (and any warn
    too when ``strict=True``).  The message lists every offending issue.
    """
    issues = lint_lean_text(text, path=path)
    fatal = [
        i for i in issues if i.severity == "error" or (strict and i.severity == "warn")
    ]
    if fatal:
        where = f" ({path})" if path else ""
        lines = "\n  ".join(
            f"L{i.line} [{i.code}/{i.severity}] {i.message}" for i in fatal
        )
        raise LeanLintError(f"Lean soundness lint failed{where}:\n  " + lines)


def gated_text(text: str, *, path: str | None = None) -> str:
    """The one gate for Lean text Telperion writes (Round One C-9, O12; KERNEL_BRIDGE_ARCH v0.3 line 133).

    It refuses on check_lean_text's error-severity issues (sorry/admit, an `axiom` declaration, a theorem with no
    type ascription, an empty `:= by`) and on every token `trust.scan.refusals` finds in the code (sorry, admit,
    native_decide, a refused axiom's name, an `axiom` declaration), raising ``LeanLintError`` that names each; text
    in comments and strings is not code. Otherwise it returns `text` unchanged. workflow.emit() puts its generated
    bodies and its profile prelude through it, and every side-layer writer of Lean text outside an Emitter's
    emit_body returns through it (tests/test_r1c_o12_gated_text.py holds the list).
    """
    issues = [f"L{i.line} [{i.code}/{i.severity}] {i.message}"
              for i in lint_lean_text(text, path=path) if i.severity == "error"]
    issues += [f"L{r.line} [REFUSED] `{r.what}`: {r.reason}" for r in refusals(text)]
    if issues:
        where = f" ({path})" if path else ""
        raise LeanLintError(f"Lean text refused by the gate{where}:\n  " + "\n  ".join(issues))
    return text
