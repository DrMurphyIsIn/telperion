"""K-0b C5 (O2-a): the guard_anchors Lean lexer lives in src/telperion/trust/lexer.py, moved VERBATIM; the script
loads it by file path and stays stdlib-only; a failed load REFUSES (bb G-5), with no fallback copy.

Pinned here: the moved definitions have the same ast as the pre-move reference (tests/fixtures/
k0b_guard_anchors_lexer_premove.py, the block as it stood at 45533c3e); their output equals the reference's on every
tracked .lean file and on K-0a's golden Lean texts; guard_anchors' names ARE the shared lexer's; a missing lexer makes
guard_anchors (and missions.judge._guard_anchors) refuse. tests/test_guard_anchors.py runs unchanged."""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from telperion.trust import lexer

ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / "tests" / "fixtures" / "k0b_guard_anchors_lexer_premove.py"
REF_MD5 = "42d6cfb541214b7cc7fbb31934a27d53"
MOVED = ("_CHAR_LIT_RE", "_RAW_OPEN_RE", "_ident_char", "lean_segments", "strip_lean_comments", "normalize_lean",
         "strip_string_literals", "blank_lean_code")
FUNCS = ("lean_segments", "strip_lean_comments", "normalize_lean", "strip_string_literals", "blank_lean_code")


def _load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.modules.pop(name, None)
    return mod


def _defs(path: Path) -> dict[str, str]:
    """name -> ast.dump of each top-level def / assignment in `path`."""
    out = {}
    for node in ast.parse(path.read_text(encoding="utf-8")).body:
        if isinstance(node, ast.FunctionDef):
            out[node.name] = ast.dump(node)
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            out[node.targets[0].id] = ast.dump(node)
    return out


def test_reference_is_the_pinned_pre_move_block():
    assert hashlib.md5(REF.read_bytes()).hexdigest() == REF_MD5


@pytest.mark.parametrize("name", MOVED)
def test_moved_source_is_identical(name):
    ref, new = _defs(REF), _defs(ROOT / "src" / "telperion" / "trust" / "lexer.py")
    assert new[name] == ref[name], name


def _lean_texts():
    files = subprocess.run(["git", "ls-files", "*.lean"], cwd=ROOT, capture_output=True, text=True,
                           check=True).stdout.split()
    for f in files:
        yield f, (ROOT / f).read_text(encoding="utf-8")
    golden = json.loads((ROOT / "tests" / "fixtures" / "k0a_prove_golden.json").read_text(encoding="utf-8"))
    for g in golden["goals"]:
        if g["prove"]["lean"]:
            yield f"k0a_golden:{g['id']}", g["prove"]["lean"]


def test_outputs_byte_equal_on_every_tracked_lean_file_and_the_goldens():
    ref = _load(REF, "_k0b_lexer_ref")
    n = 0
    for name, text in _lean_texts():
        for fn in FUNCS:
            assert getattr(lexer, fn)(text) == getattr(ref, fn)(text), (name, fn)
        n += 1
    assert n >= 11 + 5


def test_guard_anchors_uses_the_shared_lexer_and_defines_no_copy():
    ga_path = ROOT / "scripts" / "guard_anchors.py"
    ga_defs = {n.name for n in ast.parse(ga_path.read_text(encoding="utf-8")).body if isinstance(n, ast.FunctionDef)}
    assert not (set(FUNCS) | {"_ident_char"}) & ga_defs
    ga = _load(ga_path, "_k0b_ga_shared")
    for fn in FUNCS:
        assert getattr(ga, fn).__code__.co_filename == str(ga_path.parents[1] / "src" / "telperion" / "trust" / "lexer.py")
    assert ga.blank_lean_code('a -- c\n"s"') == lexer.blank_lean_code('a -- c\n"s"')


def test_a_failed_load_refuses(tmp_path):
    (tmp_path / "scripts").mkdir()
    shutil.copy(ROOT / "scripts" / "guard_anchors.py", tmp_path / "scripts" / "guard_anchors.py")
    with pytest.raises(ImportError, match="refusing"):
        _load(tmp_path / "scripts" / "guard_anchors.py", "_k0b_ga_missing_lexer")


def test_judge_loader_does_not_keep_a_half_loaded_module(tmp_path, monkeypatch):
    from telperion.missions import judge
    monkeypatch.delitem(sys.modules, "guard_anchors", raising=False)
    fake = tmp_path / "src" / "telperion" / "missions"
    fake.mkdir(parents=True)
    (tmp_path / "scripts").mkdir()
    shutil.copy(ROOT / "scripts" / "guard_anchors.py", tmp_path / "scripts" / "guard_anchors.py")
    monkeypatch.setattr(judge, "__file__", str(fake / "judge.py"))
    with pytest.raises(ImportError, match="refusing"):
        judge._guard_anchors()
    assert "guard_anchors" not in sys.modules
