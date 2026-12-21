"""R1C C-2b: certify's dispatch goes through routing; certify imports no emit_* module (O6's second half).

The note: arch/r2/r1c/C2B_DISPATCH_NOTE_v0.1_scratch.md (e7dcbf19). bb's FIT: REVIEW_R1C_C2B_NOTE_v0.1_bb.md (18413e27),
Q-1 to Q-5 and c2b-1 to c2b-4; bb's ruling on the lane's c2b-1 STOP (WORD R1C-A14): the one rebind, emit_algebraic_
bracket.py:198 (script-only, never executed), is the registration Q-5 replaces. Base: C-2's commit 88facf89.

The structural rows (they read no retired file):
- c2b-1: certify's _SPECIAL_KINDS, _SPECIAL_DISPATCH and emitter_for ARE routing's objects.
- c2b-2: no kind is in both of routing's tables; emitter_for on an unknown kind is a KeyError.
- The layer rows: certify reaches no emit_* module, statically or by string (the only row that sees import_module),
  with four planted controls that must be CAUGHT (c2b-3) and a clean control; certify imports routing at module level
  (Q-2); routing's tables name only modules on disk (c2b-3); emit_algebraic_bracket holds no import_module and no
  assignment to a certify attribute, and its __main__ block asserts routing carries the entry (Q-5).
- w-3 (bb's RULING_R1C_C2B_STOP_WORD_ROWS_bb.md 24d9429e): each new phrase of the eight word rows that follow the
  moved text (S-14a..d, W-28, W-49, W-69, W-74) occurs exactly once across src/telperion, in routing.py, read as its
  row reads a file, and the row names routing.py (w-1).

RETIRED (bb's c2b-4 and R-295, C-2b's retirement note C2B_RETIRE_NOTE_v0.1_scratch.md): the identity against a
pinned, never-executed copy of certify.py at 88facf89 (tests/fixtures/r1c_c2b_premove/certify_at_88facf89.py) was
shown on main and is retired with the copy: I-1's five copy rows, I-2's per-kind rows (157 + 157 + 92), c2b-2's three
error-text rows and w-2's two table-source rows, 416 ids in all.

Note: `from telperion import certify` gives the FUNCTION (the package exports it); the module is
importlib.import_module("telperion.certify")."""
from __future__ import annotations

import ast
import importlib
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
UNKNOWN = "no_such_kind_r1c_c2b"
NAMES = ("_SPECIAL_KINDS", "_SPECIAL_DISPATCH", "emitter_for")


def certify_mod():
    return importlib.import_module("telperion.certify")


def routing_mod():
    return importlib.import_module("telperion.routing")


# ---------------------------------------------------------------- c2b-1: one object


@pytest.mark.parametrize("name", NAMES)
def test_I1_c2b1_certify_and_routing_hold_one_object(name):
    assert getattr(certify_mod(), name) is getattr(routing_mod(), name)


# ---------------------------------------------------------------- c2b-2 precedence
def test_c2b2_no_kind_is_in_both_tables():
    r = routing_mod()
    assert set(r._BESPOKE_ARMS) & set(r._SPECIAL_DISPATCH) == set()


def test_c2b2_emitter_for_unknown_kind_is_a_keyerror():
    with pytest.raises(KeyError) as e:
        certify_mod().emitter_for(UNKNOWN)
    assert e.value.args == (UNKNOWN,)


# ---------------------------------------------------------------- the layer rows (c2b-3)
_EMIT_STR = re.compile(r"\.?emit(_[a-z0-9_]+)?")


def certify_problems(path: Path) -> list[str]:
    """Every way `path` (a certify.py in package telperion) reaches an emit_* module: a static import (any depth,
    relative resolved), import_module / __import__ calls, any import of importlib, or an emit module-name string."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    out = []
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom):
            full = ("telperion." + (n.module or "")) if n.level == 1 else (n.module or "")
            names = [full] + [f"{full}.{a.name}".replace("telperion..", "telperion.") for a in n.names]
            if any(re.fullmatch(r"telperion\.?\.?emit(_[a-z0-9_]+)?", m) for m in names) or full == "importlib":
                out.append(f":{n.lineno} from-import {ast.unparse(n)}")
        elif isinstance(n, ast.Import):
            for a in n.names:
                if a.name == "importlib" or a.name.startswith("importlib.") or re.fullmatch(r"telperion\.emit(_[a-z0-9_]+)?", a.name):
                    out.append(f":{n.lineno} import {a.name}")
        elif isinstance(n, ast.Call):
            f = n.func
            name = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else ""
            if name in ("import_module", "__import__"):
                out.append(f":{n.lineno} call {name}")
        elif isinstance(n, ast.Constant) and isinstance(n.value, str) and _EMIT_STR.fullmatch(n.value):
            out.append(f":{n.lineno} string {n.value!r}")
    return out


def test_L_certify_reaches_no_emit_module_statically_or_by_string():
    assert certify_problems(SRC / "certify.py") == []


CLEAN = "from __future__ import annotations\n\nfrom . import routing as _routing\n\n\ndef f():\n    return _routing\n"
PLANTS = {"static-import": "\n\ndef g():\n    from .emit_cone import certify_cone_point\n    return certify_cone_point\n",
          "import_module": "\n\ndef g():\n    import importlib\n    return importlib.import_module('.emit_cone', __package__)\n",
          "dunder-import": "\n\ndef g():\n    return __import__('telperion.emit_cone')\n",
          "bare-string": "\n\nARM = 'emit_cone'\n"}


def test_L_control_a_clean_certify_passes(tmp_path):
    (tmp_path / "certify.py").write_text(CLEAN)
    assert certify_problems(tmp_path / "certify.py") == []


@pytest.mark.parametrize("plant", sorted(PLANTS))
def test_L_control_a_planted_reach_is_caught(tmp_path, plant):
    (tmp_path / "certify.py").write_text(CLEAN + PLANTS[plant])
    assert certify_problems(tmp_path / "certify.py") != []


def test_L_certify_imports_routing_at_module_level():
    tree = ast.parse((SRC / "certify.py").read_text(encoding="utf-8"))
    assert any(isinstance(n, ast.ImportFrom) and n.level == 1 and n.module is None
               and any(a.name == "routing" for a in n.names) for n in tree.body)


def test_L_routing_tables_name_only_modules_on_disk():
    r = routing_mod()
    mods = {v[0] for v in r._SPECIAL_DISPATCH.values()} | {v[0] for v in r._BESPOKE_ARMS.values()}
    assert [m for m in sorted(mods) if not (SRC / f"{m}.py").is_file()] == [] and len(mods) == 156


def test_L_emit_algebraic_bracket_no_import_module_no_certify_assignment():
    tree = ast.parse((SRC / "emit_algebraic_bracket.py").read_text(encoding="utf-8"))
    bad = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Call) and getattr(n.func, "attr", getattr(n.func, "id", "")) in ("import_module", "__import__"):
            bad.append(f":{n.lineno} {ast.unparse(n)}")
        if isinstance(n, (ast.Assign, ast.AugAssign)):
            for t in (n.targets if isinstance(n, ast.Assign) else [n.target]):
                base = t.value if isinstance(t, ast.Subscript) else t
                if isinstance(base, ast.Attribute) and base.attr in NAMES[:2]:
                    bad.append(f":{n.lineno} {ast.unparse(t)} =")
    assert bad == []


def test_Q5_main_block_asserts_routing_carries_the_entry():
    tree = ast.parse((SRC / "emit_algebraic_bracket.py").read_text(encoding="utf-8"))
    main = next(n for n in tree.body if isinstance(n, ast.If) and "__main__" in ast.unparse(n.test))
    asserts = [ast.unparse(n) for n in ast.walk(main) if isinstance(n, ast.Assert)]
    assert any("routing" in a and "_SPECIAL_DISPATCH" in a and "algebraic_bracket" in a for a in asserts), asserts


# ---------------------------------------------------------------- w-3: the eight word rows follow the moved text
EIGHT = ("S-14a", "S-14b", "S-14c", "S-14d", "W-28", "W-49", "W-69", "W-74")


def _word_row(rid: str):
    """(module, rel, new phrases) of one of the eight rows, from test_b4_words / test_b4b_words themselves."""
    import test_b4_words as b4
    import test_b4b_words as b4b
    for mod, rows in ((b4, b4.SRC), (b4b, b4b.SRC)):
        for r in rows:
            if r[0] == rid:
                news = [r[3]] if mod is b4 else [b4b._resolve(x) for x in r[3]]
                return mod, r[1], news
    raise LookupError(rid)


@pytest.mark.parametrize("rid", EIGHT)
def test_w3_each_new_phrase_occurs_once_across_src_in_routing(rid):
    """Measured before the rows changed (the GREEN console): every phrase was in routing.py once and nowhere else."""
    import test_b4_words as b4
    import test_b4b_words as b4b
    mod, rel, news = _word_row(rid)
    assert rel == "src/telperion/routing.py", rel                             # w-1
    for new in news:
        where = {}
        for f in sorted(SRC.rglob("*.py")):
            r = str(f.relative_to(ROOT))
            text = b4._comments(r) if mod is b4 else b4b._src_text(r)
            c = mod._norm(text).count(mod._norm(new))
            if c:
                where[r] = c
        assert where == {"src/telperion/routing.py": 1}, (new[:60], where)
