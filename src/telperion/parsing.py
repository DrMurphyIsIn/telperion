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

import ast
import math
import numbers
import re
import tokenize

import sympy as sp

_TOKEN = re.compile(
    r"\s+|(?P<num>\d+(?:\.\d+)?)|(?P<name>[A-Za-z_][A-Za-z0-9_]*)|(?P<op>\*\*|[-+*/^()])",
    re.ASCII,                                           # B-2 pass 2 (TR-18): ASCII digits and spaces only
)
#: B-2 pass 2 (TR-6, TR-12): a floor division is not an operation on reals; refused here and by rule S
_FLOOR_DIV = "//"


class UnsafeExpressionError(ValueError):
    pass


def _check_tokens(text: str, symbols) -> None:
    """The token filter of safe_parse_expr, moved here unchanged (K4-0c) so parse_goal's size check runs after it."""
    if len(text) > 20_000:
        raise UnsafeExpressionError("expression too long")
    if _FLOOR_DIV in text:
        raise UnsafeExpressionError(f"a floor division '{_FLOOR_DIV}' is not an operation on reals")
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


def safe_parse_expr(text: str, symbols) -> sp.Expr:
    """Parse an arithmetic expression over the declared nonnegative symbols.

    Rejects any token that is not a number, a declared symbol name, or an
    arithmetic operator/parenthesis — before parsing.  '^' is accepted as
    exponentiation (Lean habit) and rewritten to '**'.

    O-14: not length-bounded and not sized, so a tower of powers hangs it, and the literal forms (0x10 with a symbol
    x10) are not checked: no door may call it. Every door parses through parse_goal or parse_expression.
    """
    _check_tokens(text, symbols)
    local = {str(s): s for s in symbols}
    return sp.parse_expr(text.replace("^", "**"), local_dict=local, evaluate=True)


class ExpressionTooLarge(UnsafeExpressionError):
    """Refused by rule S (K4-0c): the size estimate is over CONST_BITS_MAX, or the text holds a form it does not cover."""


CONST_BITS_MAX = 1_000_000          # K4-0c: no node of the expression may be estimated above this many bits
EXP_BITS_MAX = 20                   # K4-0c: a non-literal exponent may be estimated at no more than this many bits
_PLAIN_INT = re.compile(r"[0-9]+")
_PLAIN_DEC = re.compile(r"[0-9]+\.[0-9]+")
_ADD = (ast.Add, ast.Sub)
_MUL = (ast.Mult, ast.Div)                     # B-2 pass 2: no ast.FloorDiv, so `//` is a form S does not cover


def _segment(src: bytes, starts: list, node) -> str:
    """The node's source text (ast's offsets are UTF-8 bytes), for messages and the literal-form check."""
    try:
        a = starts[node.lineno - 1] + node.col_offset
        b = starts[node.end_lineno - 1] + node.end_col_offset
    except (AttributeError, IndexError, TypeError):
        return ""
    return src[a:b].decode("utf-8", "replace")


def _literal_exponent(node, src: bytes, starts: list, const_bits: int = CONST_BITS_MAX):
    """|e| for an exponent written as a literal (signs allowed): a plain int, or a plain decimal rounded up (bb h-4).
    None if the exponent is not a literal. A decimal too large to be finite is refused."""
    while isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        node = node.operand
    if not isinstance(node, ast.Constant):
        return None
    seg = _segment(src, starts, node)
    if type(node.value) is int and _PLAIN_INT.fullmatch(seg):
        return abs(node.value)
    if type(node.value) is float and _PLAIN_DEC.fullmatch(seg):
        if not math.isfinite(node.value):
            raise ExpressionTooLarge(_too_large(seg, const_bits))
        return math.ceil(abs(node.value))
    return None


def _too_large(seg: str, const_bits: int = CONST_BITS_MAX) -> str:
    return f"too large to evaluate, by an upper estimate of more than {const_bits} bits: {seg[:80]}"


def _estimate(tree, text: str, const_bits: int = CONST_BITS_MAX, exp_bits: int = EXP_BITS_MAX) -> int:
    """Rule S (K4-0c; bb g-1, h-1, h-4): an upper estimate, in bits, of the size of every constant the expression can
    produce when sympy evaluates it, computed bottom-up on Python's parse tree with an explicit stack (no recursion).
    Rows: a plain int literal, its bit length; a plain decimal, 4 bits a character; a name, 2; unary + and -, the
    operand's; + and -, the sum plus 1 (a rational's size adds under +, h-1); * and /, the sum (B-2 pass 2: a floor
    division is not a row, so it is refused as a form not covered); ** with a literal exponent e (an int, or a
    decimal rounded up), bits(base) * max(1, |e|); ** with any other exponent, bits(base) * 2^bits(exponent), refused
    at once if bits(exponent) > EXP_BITS_MAX. Any node over CONST_BITS_MAX is refused, and so is any node or literal
    form not in these rows. An upper estimate argued to be safe, not a proof."""
    src = text.encode("utf-8")
    starts, acc = [], 0
    for line in src.splitlines(keepends=True) or [b""]:
        starts.append(acc)
        acc += len(line)
    starts.append(acc)
    bits: dict = {}
    stack = [(tree.body if isinstance(tree, ast.Expression) else tree, False)]
    while stack:
        n, done = stack.pop()
        if not done:
            stack.append((n, True))
            if isinstance(n, ast.BinOp):
                stack.append((n.right, False))
                stack.append((n.left, False))
            elif isinstance(n, ast.UnaryOp):
                stack.append((n.operand, False))
            continue
        if isinstance(n, ast.Constant):
            seg = _segment(src, starts, n)
            if type(n.value) is int and _PLAIN_INT.fullmatch(seg):
                b = n.value.bit_length()
            elif type(n.value) is float and _PLAIN_DEC.fullmatch(seg):
                b = 4 * len(seg)
            else:
                b = None
        elif isinstance(n, ast.Name):
            b = 2
        elif isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.UAdd, ast.USub)):
            b = bits[id(n.operand)]
        elif isinstance(n, ast.BinOp) and isinstance(n.op, _ADD):
            b = bits[id(n.left)] + bits[id(n.right)] + 1
        elif isinstance(n, ast.BinOp) and isinstance(n.op, _MUL):
            b = bits[id(n.left)] + bits[id(n.right)]
        elif isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            e = _literal_exponent(n.right, src, starts, const_bits)
            if e is not None:
                b = bits[id(n.left)] * max(1, e)
            elif bits[id(n.right)] > exp_bits:
                raise ExpressionTooLarge(_too_large(_segment(src, starts, n), const_bits))
            else:
                b = bits[id(n.left)] * 2 ** bits[id(n.right)]
        else:
            b = None
        if b is None:
            raise ExpressionTooLarge(f"a form the size estimate does not cover: {_segment(src, starts, n)[:80]}")
        if b > const_bits:
            raise ExpressionTooLarge(_too_large(_segment(src, starts, n), const_bits))
        bits[id(n)] = b
    return bits[id(tree.body if isinstance(tree, ast.Expression) else tree)]


def check_size(text: str, const_bits: int = CONST_BITS_MAX, exp_bits: int = EXP_BITS_MAX) -> int:
    """Rule S on token-filtered text (K4-0c): Python's own parse of the text sympy will parse (ast.parse does not
    evaluate; bb g-5: on filtered text the trees agree), sized by _estimate. If ast.parse fails, its exception is NOT
    caught here (bb h-2: S never steps aside); parse_goal's try refuses it. Returns the estimate, or raises."""
    return _estimate(ast.parse(text.replace("^", "**"), mode="eval"), text.replace("^", "**"), const_bits, exp_bits)


def _literal_only(node) -> bool:
    """An exponent built only from non-negative integer literals with `+`, `*` and `**` (R2-1a a-1, v0.4 1.(b))."""
    stack = [node]
    while stack:
        n = stack.pop()
        if isinstance(n, ast.Constant) and type(n.value) is int and n.value >= 0:
            continue
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Mult, ast.Pow)):
            stack += [n.left, n.right]
            continue
        return False
    return True


def typed_operation_count(text: str) -> int:
    """R2-1a a-1 (v0.4 section 1; v0.5, bb's m-1): the operations in the TYPED text that evaluation may remove, counted
    on Python's parse of the token-filtered text (`^` as `**`; the tree the size check builds, not evaluated):
    (a) each division (`/`, `//`) whose right operand contains a name (a division by a numeral stays a rational
    coefficient, and Lean reads it the same); (b) each power whose exponent is not built only from non-negative integer
    literals with `+`, `*` and `**` (so a name, a `/`, a `-` or a decimal in the exponent counts). It is the
    `typed_operations` of a rendered provenance; compared with R2's `division_count`, greater shows that a typed
    operation is not in the statement, and at most shows nothing."""
    tree = ast.parse(text.replace("^", "**"), mode="eval")
    n = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.FloorDiv)):
            if any(isinstance(x, ast.Name) for x in ast.walk(node.right)):
                n += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if not _literal_only(node.right):
                n += 1
    return n


class ExpressionRefused(ValueError):
    """`prove`'s input refused at the parse step (K4-0b): the caller makes it INPUT_REFUSED (exit 10)."""


class NotAnExpressionError(TypeError):
    """R1C C-5 (F-1): an input refused BY TYPE, before any library call: a target that is not a sympy expression, or
    symbols that are not sympy Symbols. A TypeError and not a ValueError: the callers that catch a ValueError read it
    as a refusal of the CLAIM ("no such form"); this is a refusal of the INPUT. Its text names the type and never
    echoes the value."""


def strict_expression(value) -> sp.Expr:
    """R1C C-5 (bb's t-3 and Q-1): the ONE strict converter for a target. A sympy Expr (an expression or a sympy
    number) is returned unchanged. Everything else is refused by TYPE with NotAnExpressionError, and nothing is
    converted: no str or bytes is parsed, no container's elements are converted, a library object that is not an
    expression (a Tuple, a relation) is refused, and a plain Python number is refused with the advice to wrap it.

    sympy's own strict conversion is NOT used: its tuple and dict converters build a library container whose elements
    are converted loosely, so a string inside one is parsed. An arithmetic operator between a library expression and
    a container does the same, so this check comes before the first operator of each leaf as well as before its
    first library call."""
    if isinstance(value, sp.Expr):
        return value
    hint = ""
    if isinstance(value, numbers.Number) and not isinstance(value, bool):
        hint = "; wrap a number first (sympy.Integer, sympy.Rational)"
    raise NotAnExpressionError(f"the target must be a sympy expression, not {type(value).__name__}{hint}")


def strict_symbols(values) -> tuple:
    """R1C C-5: the strict converter for a leaf's symbols: a tuple or list whose items are each a sympy Symbol,
    returned as a tuple (an empty one is no symbols). Anything else is refused by TYPE with NotAnExpressionError: a
    str, a name given as a str, a number, any other container. A name becomes a Symbol only at a door, by
    nonnegative_symbol."""
    if not isinstance(values, (tuple, list)):
        raise NotAnExpressionError(f"the symbols must be a tuple or list of sympy Symbols, not {type(values).__name__}")
    for i, item in enumerate(values):
        if not isinstance(item, sp.Symbol):
            raise NotAnExpressionError(f"the symbols must be sympy Symbols; item {i} is {type(item).__name__}")
    return tuple(values)


def nonnegative_symbol(name: str) -> sp.Symbol:
    """R1C C-5 (bb's Q-3): the ONE constructor of a door's symbol from a checked name: the nonnegative Symbol, the same
    object whichever path the name came by (parse_goal's string, or discharge's sequence of names)."""
    return sp.Symbol(name, nonnegative=True)


#: O-14: the MCP tools' input limits, equal to mcp_kernel.MCP_LIMITS (a test pins the two equal; mcp_kernel keeps its
#: own copy, since its imports are pinned).
MCP_LIMITS = {"max_chars": 2000, "max_symbols": 8, "one_line": True, "exp_bits": 16, "const_bits": 100_000}


_NOT_NAMES = ("True", "False", "None")
#: B-2 pass 2 (TR-5; bb Q-1): every name the parser's transformations can write into the code they generate, read from
#: the pinned sympy 1.14.0's sympy/parsing/sympy_parser.py (7c03b9d1): standard_transformations (:875-877) inject
#: Lambda (:602), Symbol and Function (:571), Integer and Rational (:728, :733, :740), Integer, Float and I (:771-778),
#: factorial and factorial2 (:641-643); the module's other transformations inject Symbol (:334), Number (:421) and Eq
#: (:823), and its evaluate=False transformer Add, Mul, Pow, Or, And and Not (:1105-1115). A declared symbol with one of
#: these names would take over the parser's own call; it is refused, and a test holds the list against the parser.
SYMPY_PARSER_NAMES: tuple[str, ...] = (
    "Integer", "Float", "Rational", "I", "Symbol", "Function", "Lambda", "factorial", "factorial2",
    "Number", "Eq", "Add", "Mul", "Pow", "Or", "And", "Not",
)


def check_symbols(names) -> tuple[str, ...]:
    """K-4 K4-5c (O14_NOTE v0.2 section 2.3; bb 58ff3e9c): the one symbol-name check of every door that builds
    symbols (parse_goal, tactic._resolve_symbols, the MCP tools prove_goal and discharge_goal). Each item is a str
    (checked after .strip(), the name the Symbol gets) or a sympy Symbol (its .name, as it is); anything else, a bool
    or an int included, is refused by type. Each name passes trust.names.check_name (ASCII, components
    [A-Za-z][A-Za-z0-9_]*, no Lean keyword or term word, no __X__ placeholder, not empty), has exactly one component,
    is not True, False or None, and appears once. The names, in order; ExpressionRefused `the symbols: <reason>`
    otherwise. So no symbol text reaches an emitted binder unchecked, and a name sympy would read as a constant
    (True as 1) is refused. An empty sequence is no symbols, as before."""
    from .trust.names import check_name

    if isinstance(names, (str, bytes)):
        raise ExpressionRefused("the symbols: a sequence of names is needed, not one string")
    out: list[str] = []
    for item in names:
        if isinstance(item, sp.Symbol):
            n = item.name
        elif isinstance(item, str):
            n = item.strip()
        else:
            raise ExpressionRefused(f"the symbols: {item!r} is not a name (a str or a sympy Symbol)")
        if not n:
            raise ExpressionRefused("the symbols: an empty name")
        try:
            parts = check_name(n)
        except ValueError as exc:
            raise ExpressionRefused(f"the symbols: {exc}") from None
        if len(parts) != 1:
            raise ExpressionRefused(f"the symbols: {n!r} must be one component")
        if n in _NOT_NAMES:
            raise ExpressionRefused(f"the symbols: {n!r} is a Python constant, not a name")
        if n in SYMPY_PARSER_NAMES:                        # B-2 pass 2 (TR-5)
            raise ExpressionRefused(f"the symbols: {n!r} is a name sympy's parser writes into the code it generates")
        if n in out:
            raise ExpressionRefused(f"the symbols: {n!r} appears twice")
        out.append(n)
    return tuple(out)


def check_names(name, namespace=None) -> None:
    """B-2 (B2_DELTA_NOTE v0.2 2.2, PE-1n; bb c774cc76 Q-3, Q-4): the theorem name and the namespace at the doors
    without --kernel (CLI prove and prove --json, MCP prove_goal, discharge v1, so discharge_json and MCP
    discharge_goal), by trust.names' rule as kernel/validate's validate_input applies it: the name is one component and
    its lowercase (the emitters' theorem name) passes too; the namespace, when given, passes component by component.
    ExpressionRefused, prefixed `the theorem name: ` or `the namespace: `, otherwise."""
    from .trust.names import check_name

    try:
        check_name(name.lower())
    except (ValueError, AttributeError) as exc:
        raise ExpressionRefused(f"the theorem name: its lowercase is the emitter's theorem name: {exc}") from None
    try:
        parts = check_name(name)
    except ValueError as exc:
        raise ExpressionRefused(f"the theorem name: {exc}") from None
    if len(parts) != 1:
        raise ExpressionRefused(f"the theorem name: {name!r} must be one component")
    if namespace is not None:
        try:
            check_name(namespace)
        except ValueError as exc:
            raise ExpressionRefused(f"the namespace: {exc}") from None


def _check_lines(expression, max_chars: int, one_line: bool) -> None:
    if not isinstance(expression, str):
        raise ExpressionRefused(f"the expression: a string is needed, not a {type(expression).__name__}")
    if len(expression) > max_chars:
        raise ExpressionRefused(f"the expression: longer than {max_chars} characters")
    if one_line and ("\n" in expression or "\r" in expression):
        raise ExpressionRefused("the expression: more than one line")


def _parse_checked(expression: str, syms: tuple, const_bits: int, exp_bits: int) -> sp.Expr:
    """parse_goal's try (K4-0b, K4-0c), moved here unchanged with every message (O-14): the token filter, rule S's
    size check and the one call to safe_parse_expr, and nothing after it."""
    try:
        _check_tokens(expression, syms)
        check_size(expression, const_bits, exp_bits)
        expr = safe_parse_expr(expression, syms)
    except (ValueError, SyntaxError, TypeError) as exc:
        raise ExpressionRefused(f"the expression: {exc}") from None
    except (tokenize.TokenError, RecursionError) as exc:
        raise ExpressionRefused(f"the expression: {type(exc).__name__}: {exc}") from None
    except Exception as exc:                            # noqa: BLE001 -- the one last catch, at this step only
        raise ExpressionRefused(f"the expression could not be parsed ({type(exc).__name__}: {exc})"[:500]) from None
    return expr


#: O-14b, rule V: the values no door has an answer for (bb Q-6): complex infinity, the two infinities, NaN, and I.
_NOT_FINITE_REAL = (sp.zoo, sp.oo, sp.S.NegativeInfinity, sp.nan, sp.I)
POWERS = ("integer", "any")


def check_value(expr, powers: str = "integer") -> None:
    """O-14b, rule V, after the parse (O14_NOTE v0.3 2.6; bb Q-6 (a)). On every door: a value holding zoo, oo, -oo,
    nan or I is refused (`u/0`, `0/0`, `1/(u - u)`). With powers="integer" (the prove doors, and the doors that
    raised on such input before): any power whose exponent is not an Integer is refused, as R2, the kernel path's
    render, writes it (`u**0.5`, `u**(1/2)`, `2**u`). powers="any" keeps such powers (hunt and evolve, which answered
    them before). O-14b2 (bb g-1): with powers="integer" also any function application in the value, since sympy
    turns some roots into one (`((u - 1)**2)**(1/2)` is Abs(u - 1)), which R2 refuses too. ExpressionRefused
    `the expression: <reason>`."""
    if powers not in POWERS:
        raise ValueError(f"powers must be one of {POWERS}, not {powers!r}")
    for atom in _NOT_FINITE_REAL:
        if expr.has(atom):
            raise ExpressionRefused(f"the expression: its value is not a finite real number (it holds {atom})")
    if powers == "integer":
        for p in sorted(expr.atoms(sp.Pow), key=sp.default_sort_key):
            if not p.exp.is_Integer:
                raise ExpressionRefused(f"the expression: the power {p} has an exponent that is not an integer "
                                        f"(rule V)")
        for f in sorted(expr.atoms(sp.Function), key=sp.default_sort_key):
            raise ExpressionRefused(f"the expression: its value holds {type(f).__name__} ({f}), which is outside "
                                    f"plus, times and integer powers (rule V)")


def parse_expression(expression: str, syms, *, max_chars: int = 20_000, one_line: bool = False,
                     const_bits: int = CONST_BITS_MAX, exp_bits: int = EXP_BITS_MAX,
                     powers: str = "integer") -> sp.Expr:
    """O-14 (O14_NOTE v0.3 2.1): parse_goal's checks and parse for ready Symbols (discharge v1 given Symbol objects,
    evolve's s, formalize's tuple, psd's entries with no symbols): the length and one-line checks, then the token
    filter, rule S and the parse, with parse_goal's messages. ExpressionRefused on any refusal. The Symbols' names
    are not checked here: a caller that builds Symbols from text uses parse_goal, which checks them. O-14b: then
    rule V (check_value) with `powers`."""
    _check_lines(expression, max_chars, one_line)
    expr = _parse_checked(expression, tuple(syms), const_bits, exp_bits)
    check_value(expr, powers)
    return expr


def parse_goal(expression: str, symbols: str, *, max_chars: int = 20_000, max_symbols: int | None = None,
               one_line: bool = False, const_bits: int = CONST_BITS_MAX,
               exp_bits: int = EXP_BITS_MAX, real: bool = False,
               powers: str = "integer") -> tuple[sp.Expr, tuple]:
    """`prove`'s one parse step (K-4 K4-0b; bb d9890d2c): (expr, symbols) from the user's expression text and its
    comma-separated nonnegative symbols, or ExpressionRefused. Used by plain `prove`, `prove --kernel` and each line of
    `prove --kernel --goals` (and K4-4's MCP tool).

    The `try` covers the token filter, rule S's size check (K4-0c: check_size, before sympy evaluates anything) and
    the one call to safe_parse_expr, and nothing after it. Every error raised there is refused (S's own refusals are
    ExpressionTooLarge, a ValueError):
    - ValueError (UnsafeExpressionError included), SyntaxError and TypeError, as before, `the expression: <msg>`;
    - tokenize.TokenError (an unbalanced or lone `(`, nesting over 200) and RecursionError (a long power chain),
      named: `the expression: <Type>: <msg>`;
    - anything else, by the one last catch at this step: `the expression could not be parsed (<Type>: <msg>)`. That
      wording is its own on purpose: if it appears, the parser has started raising something new, worth a look.
    The symbols are split as the doors did before, then checked by check_symbols (K4-5c) before anything else is
    done with them; on the kernel path validate_input checks them again (c-1).
    K4-4: the keyword limits default to today's (the CLI); the MCP tool passes tighter ones (mcp_kernel.MCP_LIMITS):
    at most `max_chars` characters, at most `max_symbols` symbols, one line when `one_line`, and rule S's two bounds.
    O-14: every door that takes an expression string parses here (probe, diagnose, ties, hunt, sonc, the MCP tools,
    discharge v1). `real=True` (sonc alone; no prove door passes it) makes the Symbols real instead of nonnegative.
    O-14b: after the parse, rule V (check_value): a non-finite or non-real value is refused on every door, and with
    the default powers="integer" any power whose exponent is not an Integer; hunt passes powers="any"."""
    _check_lines(expression, max_chars, one_line)
    if not isinstance(symbols, str):
        raise ExpressionRefused(f"the symbols: a comma-separated string is needed, not a {type(symbols).__name__}")
    names = check_symbols(symbols.split(","))           # K4-5c: first, before the count and the Symbols
    if max_symbols is not None and len(names) > max_symbols:
        raise ExpressionRefused(f"the expression: more than {max_symbols} symbols")
    syms = tuple(sp.Symbol(n, real=True) if real else nonnegative_symbol(n) for n in names)
    expr = _parse_checked(expression, syms, const_bits, exp_bits)
    check_value(expr, powers)
    return expr, syms
