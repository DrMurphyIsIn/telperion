"""K-0b C2 (O3-a): the Lean name and string-literal helpers live in checks/lean_text.py; closure_audit re-exports them,
and no module under checks/ imports closure_audit any more (no behaviour change)."""
from __future__ import annotations

import ast
from pathlib import Path

import pytest

from telperion import closure_audit
from telperion.checks import lean_text

CHECKS = Path(__file__).resolve().parents[1] / "src" / "telperion" / "checks"


def test_closure_audit_reexports_the_moved_helpers():
    assert closure_audit.lean_name_literal is lean_text.lean_name_literal
    assert closure_audit.lean_string_literal is lean_text.lean_string_literal
    assert closure_audit._IDENT_COMPONENT is lean_text._IDENT_COMPONENT


@pytest.mark.parametrize("name,lit", [("Foo.bar", "`Foo.bar"), ("Foo.«a b».c", None), ("A.0x", "`A.«0x»"),
                                      ("α.β₁", "`α.β₁")])
def test_lean_name_literal_unchanged(name, lit):
    if lit is None:
        with pytest.raises(ValueError):
            lean_text.lean_name_literal(name)
    else:
        assert lean_text.lean_name_literal(name) == lit
    with pytest.raises(ValueError):
        lean_text.lean_name_literal("a..b")


def test_lean_string_literal_unchanged():
    assert lean_text.lean_string_literal('a"b\nc') == '"a\\"b\\nc"'


def test_no_checks_module_imports_closure_audit():
    bad = []
    for f in sorted(CHECKS.glob("*.py")):
        for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
            if isinstance(node, ast.ImportFrom) and node.module and node.module.split(".")[-1] == "closure_audit":
                bad.append(f"{f.name}:{node.lineno}")
            elif isinstance(node, ast.Import) and any(a.name.endswith("closure_audit") for a in node.names):
                bad.append(f"{f.name}:{node.lineno}")
    assert bad == [], bad
