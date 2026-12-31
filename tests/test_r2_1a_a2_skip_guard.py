"""Stage 1 (a)-2 (bb's x-1 ruling on the S1A2 sheet, 775ec229): every registered skip mark in tests/test_*.py says
that it is registered and where it runs.

a-2 brings the first unconditional skip marks to main: six rows that are registered and not run yet, each waiting for
a later step or a Lean block. This row reads, by AST, every `pytest.mark.skip(...)` decorator, every
`pytest.mark.skipif(True, ...)` decorator (a literal True), and every module-level `pytestmark` that is or holds one.
Each mark's reason must start with "REGISTERED, NOT RUN" or "REGISTERED, NOT YET RUNNABLE", and must name a plan place
("v0.4 2.3", "entries 25, 26" or "row 12", say). A bare mark, or a reason that is not a string, is flagged. The row
prints each mark it reads, by file and line (bb's n-1), and does not require that any mark exists: it passes on a tree
with none (S1A1's e-1).

Its limits:
- tests/conftest.py builds a `pytest.mark.skip(reason="lean marker: ...")` at run time for lean-marked tests. That is
  the Lean gate, not a registered row, and this row reads tests/test_*.py only, so conftest is outside it.
- A `pytest.skip(...)` call inside a test body (such as "not a git checkout") is conditional by its nature and is not
  read.
No Lean."""
from __future__ import annotations

import ast
import re
from pathlib import Path

TESTS = Path(__file__).resolve().parent
STARTS = ("REGISTERED, NOT RUN", "REGISTERED, NOT YET RUNNABLE")
PLACE = re.compile(r"v\d+\.\d+ \d|entr(?:y|ies) \d+|row \d+")


def _mark_kind(node) -> str | None:
    """'skip' or 'skipif' for pytest.mark.skip / pytest.mark.skipif, called or bare; None otherwise."""
    f = node.func if isinstance(node, ast.Call) else node
    if isinstance(f, ast.Attribute) and f.attr in ("skip", "skipif") and isinstance(f.value, ast.Attribute) \
            and f.value.attr == "mark":
        return f.attr
    return None


def _reason(node):
    """The reason of a called mark: the `reason` keyword, else the first positional argument of a skip; None if absent
    or not a string literal."""
    if not isinstance(node, ast.Call):
        return None
    kw = {k.arg: k.value for k in node.keywords}
    r = kw.get("reason")
    if r is None and _mark_kind(node) == "skip" and node.args:
        r = node.args[0]
    return r.value if isinstance(r, ast.Constant) and isinstance(r.value, str) else None


def _registered(node) -> bool:
    """True if `node` is a mark this row reads: any skip, or a skipif whose condition is the literal True."""
    kind = _mark_kind(node)
    if kind == "skip":
        return True
    if kind == "skipif" and isinstance(node, ast.Call) and node.args:
        c = node.args[0]
        return isinstance(c, ast.Constant) and c.value is True
    return False


def registered_marks(files) -> list[tuple[str, int, str | None, bool]]:
    """(file name, line, reason, conforms) for every mark this row reads in `files`, sorted by file and line."""
    out = []
    for f in files:
        tree = ast.parse(Path(f).read_text(encoding="utf-8"))
        nodes = []
        for n in ast.walk(tree):
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                nodes += n.decorator_list
        for n in tree.body:
            if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "pytestmark" for t in n.targets):
                v = n.value
                nodes += list(v.elts) if isinstance(v, (ast.List, ast.Tuple)) else [v]
        for n in nodes:
            if _registered(n):
                r = _reason(n)
                ok = r is not None and r.startswith(STARTS) and PLACE.search(r) is not None
                out.append((Path(f).name, n.lineno, r, ok))
    return sorted(out, key=lambda m: (m[0], m[1]))


def test_every_registered_skip_names_itself_and_its_place():
    marks = registered_marks(sorted(TESTS.glob("test_*.py")))
    for name, line, reason, _ok in marks:
        print(f"{name}:{line} {(reason or '<no reason>')[:40]}")
    bad = [(n, ln) for n, ln, _r, ok in marks if not ok]
    assert bad == [], f"a skip mark that is not REGISTERED with a plan place: {bad}"


def _planted(tmp_path, body: str) -> Path:
    f = tmp_path / "test_planted.py"
    f.write_text("import pytest\n\n\n" + body + "def test_x():\n    pass\n", encoding="utf-8")
    return f


def test_control_a_bare_skip_is_flagged(tmp_path):
    assert registered_marks([_planted(tmp_path, "@pytest.mark.skip\n")]) == [("test_planted.py", 4, None, False)]


def test_control_registered_with_no_place_is_flagged(tmp_path):
    f = _planted(tmp_path, '@pytest.mark.skip(reason="REGISTERED, NOT RUN: later")\n')
    assert registered_marks([f]) == [("test_planted.py", 4, "REGISTERED, NOT RUN: later", False)]


def test_control_a_constant_true_skipif_is_flagged(tmp_path):
    f = _planted(tmp_path, '@pytest.mark.skipif(True, reason="later")\n')
    assert registered_marks([f]) == [("test_planted.py", 4, "later", False)]


def test_control_a_conforming_mark_passes(tmp_path):
    reason = "REGISTERED, NOT RUN (v0.4 2.3): a Lean block"
    f = _planted(tmp_path, f'@pytest.mark.skip(reason="{reason}")\n')
    assert registered_marks([f]) == [("test_planted.py", 4, reason, True)]
