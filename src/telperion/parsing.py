"""Safe expression parsing for the string-taking surfaces (CLI probe/diagnose,
MCP tools).

sympy's ``sympify``/``parse_expr`` evaluate Python under the hood — fine for
expressions you wrote, unacceptable for a tool surface an agent or remote
client feeds strings into.  ``safe_parse_expr`` accepts only the arithmetic
grammar a rational-function inequality needs: numbers, the declared symbols,
``+ - * / ** ^ ( )`` and whitespace.  Anything else — names, attributes,
brackets, quotes, lambdas — is rejected BEFORE the sympy parser ever sees it.
"""
from __future__ import annotations

import re
import tokenize

import sympy as sp

_TOKEN = re.compile(
    r"\s+|(?P<num>\d+(?:\.\d+)?)|(?P<name>[A-Za-z_][A-Za-z0-9_]*)|(?P<op>\*\*|[-+*/^()])"
)


class UnsafeExpressionError(ValueError):
    pass


def safe_parse_expr(text: str, symbols) -> sp.Expr:
    """Parse an arithmetic expression over the declared nonnegative symbols.

    Rejects any token that is not a number, a declared symbol name, or an
    arithmetic operator/parenthesis — before parsing.  '^' is accepted as
    exponentiation (Lean habit) and rewritten to '**'.
    """
    if len(text) > 20_000:
        raise UnsafeExpressionError("expression too long")
    allowed_names = {str(s) for s in symbols}
    pos = 0
    for m in _TOKEN.finditer(text):
        if m.start() != pos:
            raise UnsafeExpressionError(
                f"illegal character at position {pos}: {text[pos:pos + 10]!r}"
            )
        pos = m.end()
        name = m.group("name")
        if name is not None and name not in allowed_names:
            raise UnsafeExpressionError(
                f"unknown name {name!r} (declared symbols: {sorted(allowed_names)})"
            )
    if pos != len(text):
        raise UnsafeExpressionError(
            f"illegal character at position {pos}: {text[pos:pos + 10]!r}"
        )
    local = {str(s): s for s in symbols}
    return sp.parse_expr(text.replace("^", "**"), local_dict=local, evaluate=True)


class ExpressionRefused(ValueError):
    """`prove`'s input refused at the parse step (K4-0b): the caller makes it INPUT_REFUSED (exit 10)."""


def parse_goal(expression: str, symbols: str) -> tuple[sp.Expr, tuple]:
    """`prove`'s one parse step (K-4 K4-0b; bb d9890d2c): (expr, symbols) from the user's expression text and its
    comma-separated nonnegative symbols, or ExpressionRefused. Used by plain `prove`, `prove --kernel` and each line of
    `prove --kernel --goals` (and K4-4's MCP tool).

    The `try` covers the one call to safe_parse_expr and nothing after it. Every error raised there is refused:
    - ValueError (UnsafeExpressionError included), SyntaxError and TypeError, as before, `the expression: <msg>`;
    - tokenize.TokenError (an unbalanced or lone `(`, nesting over 200) and RecursionError (a long power chain),
      named: `the expression: <Type>: <msg>`;
    - anything else, by the one last catch at this step: `the expression could not be parsed (<Type>: <msg>)`. That
      wording is its own on purpose: if it appears, the parser has started raising something new, worth a look.
    The symbols are split as the doors did before; a bad symbol name is still validate_input's to refuse (s-2)."""
    syms = tuple(sp.Symbol(s.strip(), nonnegative=True) for s in symbols.split(","))
    try:
        expr = safe_parse_expr(expression, syms)
    except (ValueError, SyntaxError, TypeError) as exc:
        raise ExpressionRefused(f"the expression: {exc}") from None
    except (tokenize.TokenError, RecursionError) as exc:
        raise ExpressionRefused(f"the expression: {type(exc).__name__}: {exc}") from None
    except Exception as exc:                            # noqa: BLE001 -- the one last catch, at this step only
        raise ExpressionRefused(f"the expression could not be parsed ({type(exc).__name__}: {exc})"[:500]) from None
    return expr, syms
