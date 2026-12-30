"""Stage 1 (a)-1 (bb's r-1 at the S1A1 sheet, 90d44e36): every xfail mark in tests/ is strict and names its closer.

a-1 brings the first xfails to main: R-41's two ids in tests/test_r2_1a_a1_render.py, an OPEN gap that a-3 closes. A
strict mark turns an unexpected pass into a failure; a reason that says "closed by <step>" names who removes it. This
row is a source read over every test file (pytest.mark.xfail as a decorator, a call or a pytest.param mark). It
does not require a mark: when the last xfail goes, the row still passes (bb e-1). Its control is a planted file
whose lax marks are found and whose strict, closer-naming mark is read as such. No Lean."""
from __future__ import annotations

import ast
from pathlib import Path

TESTS = Path(__file__).resolve().parent
CLOSER = "closed by "


def _is_xfail(node) -> bool:
    f = node.func if isinstance(node, ast.Call) else node
    return (isinstance(f, ast.Attribute) and f.attr == "xfail" and isinstance(f.value, ast.Attribute)
            and f.value.attr == "mark")


def xfail_marks(files) -> list[tuple[str, int, bool, bool]]:
    """(file name, line, strict, names its closer) for every pytest.mark.xfail in `files`."""
    out = []
    for f in files:
        tree = ast.parse(Path(f).read_text(encoding="utf-8"))
        calls = {id(n.func) for n in ast.walk(tree) if isinstance(n, ast.Call)}
        for n in ast.walk(tree):
            if isinstance(n, ast.Call) and _is_xfail(n):
                kw = {k.arg: k.value for k in n.keywords}
                strict = isinstance(kw.get("strict"), ast.Constant) and kw["strict"].value is True
                reason = kw.get("reason")
                text = reason.value if isinstance(reason, ast.Constant) and isinstance(reason.value, str) else ""
                out.append((Path(f).name, n.lineno, strict, CLOSER in text))
            elif isinstance(n, ast.Attribute) and id(n) not in calls and _is_xfail(n):
                out.append((Path(f).name, n.lineno, False, False))      # a bare mark: no strict, no reason
    return sorted(out)


def test_every_xfail_in_tests_is_strict_and_names_its_closer():
    marks = xfail_marks(sorted(TESTS.rglob("*.py")))
    lax = [m for m in marks if not (m[2] and m[3])]
    assert lax == [], f"an xfail that is not strict, or names no closer: {lax}"


def test_control_a_planted_lax_xfail_is_caught(tmp_path):
    f = tmp_path / "test_planted.py"
    f.write_text("import pytest\n\n\n@pytest.mark.xfail(reason=\"later\")\ndef test_a():\n    assert False\n\n\n"
                 "@pytest.mark.xfail\ndef test_b():\n    assert False\n\n\n"
                 "@pytest.mark.xfail(strict=True, reason=\"OPEN; " + CLOSER + "a-9\")\n"
                 "def test_c():\n    assert False\n",
                 encoding="utf-8")
    assert xfail_marks([f]) == [("test_planted.py", 4, False, False), ("test_planted.py", 9, False, False),
                                ("test_planted.py", 14, True, True)]
