"""R1C untyped statements (F-1): the closed rule that reads "a numeral typed by nothing" from emitted Lean text, and
the sample statements it is applied to. Not a test file: shared by tests/test_r1c_untyped_statements.py and the
record's maker (tests/fixtures/r1c_untyped/make_typed_record.py).

THE CLOSED RULE (the note UNTYPED_NOTE v0.2, section 5.1):
1. Comments are removed. Each declaration head `theorem|lemma|example`: the name is skipped, then every balanced binder
   group `(...)`, `{...}`, `[...]`, `⦃...⦄`; the statement runs from the top-level `:` to the top-level `:=`.
2. The statement is cut into ATOMS at top-level commas (a binder's `,`) and at `∧ ∨ → ↔ ¬` (outside list brackets).
3. An atom is NUMERAL-ONLY when it holds a numeral and a relation (`≤ < ≥ > = ≠ ∣`) and every token is a numeral or
   one of `+ - * / ^ % ( ) ≤ < ≥ > = ≠ ∣`. Any identifier or any `:` (an ascription) makes it not numeral-only.
4. A text FAILS when any atom of any statement is numeral-only: Lean's default reads those numerals as natural
   numbers, whatever the claim is about.
What it cannot see: a numeral typed only by an identifier that is itself typed by nothing (`def c := 3` is ℕ); a type
that is stated but wrong; a statement assembled outside these samples."""
from __future__ import annotations

import re

_OPEN, _CLOSE = "([{⦃⟨", ")]}⦄⟩"
_HEAD = re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*"
                   r"(theorem|lemma|example)(?![\w'.])")
_REL = set("≤<≥>=≠∣")
_ALLOWED = set("+-*/^%()") | _REL


def strip_comments(text: str) -> str:
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", " ", text, flags=re.S))


def _skip_group(t: str, i: int) -> int:
    depth = 0
    while i < len(t):
        if t[i] in _OPEN:
            depth += 1
        elif t[i] in _CLOSE:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return i


def statements(text: str) -> list[tuple[str, str]]:
    """(name, statement) for each theorem, lemma and example head, by step 1."""
    t = strip_comments(text)
    n, out = len(t), []
    for m in _HEAD.finditer(t):
        i = m.end()
        while i < n and t[i].isspace():
            i += 1
        name = "example"
        if m.group(1) != "example":
            j = i
            while j < n and not t[j].isspace() and t[j] not in "({[⦃:":
                j += 1
            name, i = t[i:j], j
        while True:
            while i < n and t[i].isspace():
                i += 1
            if i < n and t[i] in "({[⦃":
                i = _skip_group(t, i)
                continue
            break
        if i >= n or t[i] != ":" or t.startswith(":=", i):
            continue
        i += 1
        depth, j = 0, i
        while j < n:
            c = t[j]
            if c in _OPEN:
                depth += 1
            elif c in _CLOSE:
                depth -= 1
            elif depth == 0 and t.startswith(":=", j):
                break
            j += 1
        out.append((name, t[i:j].strip()))
    return out


def atoms(statement: str) -> list[str]:
    """Step 2."""
    pieces, cur, depth, brack = [], "", 0, 0
    for c in statement:
        if c in _OPEN:
            depth += 1
            brack += c == "["
        elif c in _CLOSE:
            depth -= 1
            brack -= c == "]"
        if (c == "," and depth == 0) or (c in "∧∨→↔¬" and brack == 0):
            pieces.append(cur)
            cur = ""
            continue
        cur += c
    pieces.append(cur)
    return [p.strip() for p in pieces if p.strip()]


def numeral_only(atom: str) -> bool:
    """Step 3."""
    toks = re.findall(r"\d+(?:\.\d+)?|\S", atom)
    return (any(t[0].isdigit() for t in toks) and any(t in _REL for t in toks)
            and all(t[0].isdigit() or t in _ALLOWED for t in toks))


def untyped(text: str) -> list[tuple[str, str]]:
    """Step 4: (statement name, atom) for every numeral-only atom of the text."""
    return [(name, a) for name, st in statements(text) for a in atoms(st) if numeral_only(a)]


# ---------------------------------------------------------------- the samples
#: The six emitters of the note (and the seventh site), whose samples are built here (none has an adapter but the
#: identity emitter, whose sample is its adapter's).
BUILT = ("DirectPolyaEmitter", "SpacingTailBoundEmitter", "PadicValuationEmitter", "AffineLedgerEmitter",
         "FiniteDecideEmitter", "IntegralityGateEmitter")


def _one(emitter, payload_kwargs, family_kwargs=None, name="sample"):
    from telperion.negative_control_harness import emit_via_single_instance_family
    return emit_via_single_instance_family(emitter, lean_name=name, instance_kwargs=payload_kwargs,
                                           family_kwargs=family_kwargs)


def built_samples() -> dict[str, str]:
    import sympy as sp

    from telperion.certificates import polya_certify
    from telperion.emit import DirectPolyaEmitter
    from telperion.emit_finite_decide import Cmp, FiniteDecideEmitter, Lit
    from telperion.emit_integrality_gate import IntegralityGateEmitter, integrality_gate_certificate
    from telperion.emit_ns_ledger import AffineLedgerEmitter, affine_ledger_certificate
    from telperion.emit_padic import PadicValuationEmitter
    from telperion.emit_spacing_tail import SpacingTailBoundEmitter, spacing_tail_bound_certificate
    from telperion.padic import ValuationFact
    u = sp.Symbol("u", nonnegative=True)
    polya = "\n".join([
        _one(DirectPolyaEmitter(), {"corners": (polya_certify(sp.Rational(1, 2), (u,)),)}, {"symbols": (u,)},
             name="const_half"),
        _one(DirectPolyaEmitter(), {"corners": (polya_certify(sp.Integer(3), ()),)}, name="const_three"),
    ])
    gate = integrality_gate_certificate(prime=23, valuation_n=621, valuation_k=1,
                                        rows=[(64 * 243 * 23, 621 * 576 + 1), (27 * 23, 622)])
    return {
        "DirectPolyaEmitter": polya,
        "SpacingTailBoundEmitter": _one(SpacingTailBoundEmitter(),
                                        {"payload": spacing_tail_bound_certificate(0, [0, 3, -3], [1, 1, 1], 2)}),
        "PadicValuationEmitter": _one(PadicValuationEmitter(), {"valuation": (ValuationFact("v3_18", 18, 3, 2),)}),
        "AffineLedgerEmitter": _one(AffineLedgerEmitter(), {"payload": affine_ledger_certificate(
            (), (), "margin", sp.Rational(1, 2), (sp.Integer(1),), True)}),
        "FiniteDecideEmitter": _one(FiniteDecideEmitter(), {"payload": ((), Cmp("le", Lit(3), Lit(5)))}),
        "IntegralityGateEmitter": _one(IntegralityGateEmitter(), {"payload": gate}),
    }


def exception_samples() -> dict[str, str]:
    """bb's x-1 (the addendum's ruling (5)): one sample of each branch the samples above miss, whose numeral-only text
    is a TEMPLATE EXCEPTION of the row file: the root table's RAMIFIED face (X^2 + 5 at p = 2, with the split p = 3)
    and the nat-root bracket's SINGLE route, its four forms (base integer or rational, exponent sign - or +)."""
    from telperion.emit_nat_root_bracket_table import NatRootBracketTableEmitter, nat_root_bracket_certificate
    from telperion.emit_quadratic_order_root_table import (QuadraticOrderRootTableEmitter,
                                                           quadratic_order_root_table_certificate)
    out = {"ramified": _one(QuadraticOrderRootTableEmitter(),
                            {"payload": quadratic_order_root_table_certificate(0, 5, [2, 3])}, name="ram_sample")}
    for tag, base, sign in (("int_neg", 2, -1), ("int_pos", 2, 1), ("rat_neg", (3, 2), -1), ("rat_pos", (3, 2), 1)):
        out[f"single_{tag}"] = _one(NatRootBracketTableEmitter(),
                                    {"payload": nat_root_bracket_certificate(base, 1, 2, sign=sign)},
                                    name="single_sample")
    return out


def block2_samples() -> dict[str, str]:
    """The next Lean block's appendix-A rows whose NEW text no other call here makes (bb's first read of its sheet
    v0.4b, (5)), by row id: U12, a valuation of a NEGATIVE n (PadicValuationEmitter); U22, a negative literal
    (FiniteDecideEmitter); U25, the export valuation_facts_lean with its default tactic."""
    from telperion.emit_finite_decide import Cmp, FiniteDecideEmitter, Lit
    from telperion.emit_padic import PadicValuationEmitter
    from telperion.padic import ValuationFact, valuation_facts_lean
    return {
        "U12": _one(PadicValuationEmitter(), {"valuation": (ValuationFact("v3_neg18", -18, 3, 2),)}),
        "U22": _one(FiniteDecideEmitter(), {"payload": ((), Cmp("le", Lit(-3), Lit(5)))}),
        "U25": valuation_facts_lean([ValuationFact("v23_621", 621, 23, 1)]),
    }


def adapter_samples() -> dict[str, str]:
    import telperion.negctrl_adapters  # noqa: F401  (registers every adapter)
    from telperion.negative_control_harness import registered_adapters
    return {name: a.emit_call(a.make_true_cert(), "sample_true") for name, a in sorted(registered_adapters().items())}


# ---------------------------------------------------------------- the preludes (bb's ruling 1: emitted text too)
#: HOW THE ROW FINDS THEM: an AST walk over every module under src/telperion (subpackages too) for
#: (a) every top-level constant whose name holds PRELUDE or LEMMA (any case) and whose value is a string, or a tuple or
#:     list of strings (joined by newlines); other values (a dict, a tuple of names) are listed as not text;
#: (b) every top-level function whose name holds "prelude" and that takes no required argument (it is called);
#: and (c) every registered negative-control adapter's `prelude`. C-9's inventory (GATED in test_r1c_o12_gated_text.py)
#: names only the side-layer writers no emitter names, so it does not list every prelude; the walk does not use it.
#: What it cannot see: a prelude held under another name, or written inline inside emit_body.
_PRELUDE_NAME = __import__("re").compile(r"(?i)prelude|lemma")


def prelude_candidates() -> list[tuple[str, str, str]]:
    """(module, name, kind) found by the walk, kind 'const' or 'func'; no import."""
    import ast
    from pathlib import Path
    src = Path(__file__).resolve().parents[1] / "src" / "telperion"
    out = []
    for p in sorted(src.rglob("*.py")):
        mod = "telperion." + ".".join(p.relative_to(src).with_suffix("").parts)
        mod = mod[: -len(".__init__")] if mod.endswith(".__init__") else mod
        for node in ast.parse(p.read_text(encoding="utf-8")).body:
            if isinstance(node, (ast.Assign, ast.AnnAssign)):
                tgts = node.targets if isinstance(node, ast.Assign) else [node.target]
                for tg in tgts:
                    if isinstance(tg, ast.Name) and _PRELUDE_NAME.search(tg.id):
                        out.append((mod, tg.id, "const"))
            elif isinstance(node, ast.FunctionDef) and "prelude" in node.name.lower():
                a = node.args
                if not a.posonlyargs and len(a.args) == len(a.defaults) and all(
                        d is not None for d in a.kw_defaults):
                    out.append((mod, node.name, "func"))
    return out


def prelude_texts() -> tuple[dict[str, str], list[str]]:
    """({source: text}, [sources that hold no text, with the type]); source 'module:name' or 'adapter:Emitter'."""
    import importlib
    texts, not_text = {}, []
    for mod, name, kind in prelude_candidates():
        v = getattr(importlib.import_module(mod), name)
        if kind == "func":
            v = v()
        if isinstance(v, (tuple, list)) and v and all(isinstance(x, str) for x in v):
            v = "\n".join(v)
        if isinstance(v, str):
            texts[f"{mod}:{name}"] = v
        else:
            not_text.append(f"{mod}:{name} ({type(v).__name__})")
    import telperion.negctrl_adapters  # noqa: F401
    from telperion.negative_control_harness import registered_adapters
    for name, a in sorted(registered_adapters().items()):
        if a.prelude:
            texts[f"adapter:{name}"] = a.prelude
    return texts, not_text


def declaration_text(text: str, name: str) -> str | None:
    """The exact text of the declaration `name`: from the start of its head's line to the first blank line after."""
    m = _HEAD.search(text)
    while m:
        rest = text[m.end():].lstrip()
        after = rest[len(name):len(name) + 1]
        if rest.startswith(name) and not (after.isalnum() or after in ("_", "'", ".")) or rest == name:
            start = text.rfind("\n", 0, m.start()) + 1
            end = text.find("\n\n", m.end())
            return text[start: end if end >= 0 else len(text)]
        m = _HEAD.search(text, m.end())
    return None


def all_samples() -> dict[str, str]:
    out = adapter_samples()
    for name, text in built_samples().items():
        assert name not in out, name
        out[name] = text
    return out
