"""R1C C-2b: certify's dispatch goes through routing; certify imports no emit_* module (O6's second half).

The note: arch/r2/r1c/C2B_DISPATCH_NOTE_v0.1_scratch.md (e7dcbf19). bb's FIT: REVIEW_R1C_C2B_NOTE_v0.1_bb.md (18413e27),
Q-1 to Q-5 and c2b-1 to c2b-4; bb's ruling on the lane's c2b-1 STOP (WORD R1C-A14): the one rebind, emit_algebraic_
bracket.py:198 (script-only, never executed), is the registration Q-5 replaces. Base: C-2's commit 88facf89.

The identity (Q-3), against tests/fixtures/r1c_c2b_premove/certify_at_88facf89.py, md5-pinned and NEVER executed (its
tables, its bespoke imports and its error texts are read by ast):
- I-1 data: routing's _SPECIAL_KINDS and _SPECIAL_DISPATCH equal the copy's literals (keys, tuples, order); routing's
  _BESPOKE_ARMS equals the copy's three static imports in _certify_special_point; c2b-1: certify's three names ARE
  routing's objects.
- I-2 resolution, per kind (157): routing.certify_arm(kind) is the arm the copy names; certify._certify_special_point
  calls exactly that arm (a stand-in planted on the arm's module records the call; holds before and after); emitter_for
  gives the copy's class for each kind that has one.
- c2b-2: no kind in both tables; the unknown-kind ValueError text, and emitter_for's KeyError and ValueError texts, are
  the copy's.
- The layer rows: certify reaches no emit_* module, statically or by string (the only row that sees import_module),
  with four planted controls that must be CAUGHT (c2b-3) and a clean control; certify imports routing at module level
  (Q-2); routing's tables name only modules on disk (c2b-3: also run at the merged tree); emit_algebraic_bracket holds
  no import_module and no assignment to a certify attribute, and its __main__ block asserts routing carries the entry
  (Q-5).
- I-3, the dependents (the 249 files of the note's four channels, plus the always-in and the glob readers), runs
  before and after outside this file, compared id by id by script.
- w-2 and w-3 (bb's RULING_R1C_C2B_STOP_WORD_ROWS_bb.md 24d9429e, after the lane's STOP on eight B-4/B-4b word rows):
  each moved table, from the first line of its leading comment block to the end of its assignment, is byte-equal in
  the copy and in routing.py (the comments moved with the values); and each new phrase of the eight word rows that
  follow the moved text (S-14a..d, W-28, W-49, W-69, W-74) occurs exactly once across src/telperion, in routing.py,
  read as its row reads a file, and the row names routing.py (w-1).

LIFETIME (bb's c2b-4): the pinned copy and I-1's copy-reading rows retire in the one named commit that retires C-2's
two legs, after C-2 and C-2b are both on main; I-2 and the layer rows stay.

Note: `from telperion import certify` gives the FUNCTION (the package exports it); the module is
importlib.import_module("telperion.certify")."""
from __future__ import annotations

import ast
import hashlib
import importlib
import re
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
COPY = ROOT / "tests" / "fixtures" / "r1c_c2b_premove" / "certify_at_88facf89.py"
COPY_MD5 = "ae9bae184e4a2557d384b398ec3a844b"          # git show 88facf89:src/telperion/certify.py | md5
UNKNOWN = "no_such_kind_r1c_c2b"
NAMES = ("_SPECIAL_KINDS", "_SPECIAL_DISPATCH", "emitter_for")


def certify_mod():
    return importlib.import_module("telperion.certify")


def routing_mod():
    return importlib.import_module("telperion.routing")


# ---------------------------------------------------------------- the copy, read by ast only
def _copy_tree() -> ast.Module:
    return ast.parse(COPY.read_text(encoding="utf-8"))


def _copy_literal(name: str):
    for n in _copy_tree().body:
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in n.targets):
            return ast.literal_eval(n.value)
    raise LookupError(name)


def _copy_fn(name: str) -> ast.FunctionDef:
    return next(n for n in _copy_tree().body if isinstance(n, ast.FunctionDef) and n.name == name)


def _copy_bespoke() -> dict:
    """{kind: (module, function)} from the copy's `if kind == "<k>": from .<module> import <fn> as _cp` chain."""
    out = {}
    for n in ast.walk(_copy_fn("_certify_special_point")):
        if isinstance(n, ast.If) and isinstance(n.test, ast.Compare) and isinstance(n.test.comparators[0], ast.Constant):
            imp = n.body[0]
            if isinstance(imp, ast.ImportFrom) and isinstance(n.test.ops[0], ast.Eq):
                out[n.test.comparators[0].value] = (imp.module, imp.names[0].name)
    return out


def _render(js: ast.JoinedStr, kind: str) -> str:
    """The text an f-string of the copy gives for `kind` (constants, and {kind} or {kind!r} only)."""
    parts = []
    for v in js.values:
        if isinstance(v, ast.Constant):
            parts.append(v.value)
        else:
            assert isinstance(v, ast.FormattedValue) and isinstance(v.value, ast.Name) and v.value.id == "kind", v
            parts.append(repr(kind) if v.conversion == ord("r") else str(kind))
    return "".join(parts)


def _copy_error_texts(fn: str, kind: str) -> list[str]:
    """The ValueError messages the copy's function `fn` raises, rendered for `kind` (adjacent f-strings joined)."""
    out = []
    for n in ast.walk(_copy_fn(fn)):
        if isinstance(n, ast.Raise) and isinstance(n.exc, ast.Call) and getattr(n.exc.func, "id", "") == "ValueError":
            arg = n.exc.args[0]
            out.append(_render(arg, kind) if isinstance(arg, ast.JoinedStr) else ast.literal_eval(arg))
    return out


def _copy_arms() -> dict:
    arms = {k: v[:2] for k, v in _copy_literal("_SPECIAL_DISPATCH").items()}
    arms.update(_copy_bespoke())
    return arms


KINDS = list(ast.literal_eval(next(n.value for n in ast.parse(COPY.read_text(encoding="utf-8")).body
                                   if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == "_SPECIAL_KINDS")))
WITH_CLASS = [k for k, v in _copy_literal("_SPECIAL_DISPATCH").items() if len(v) >= 3 and v[2]]
NO_CLASS = [k for k, v in _copy_literal("_SPECIAL_DISPATCH").items() if not (len(v) >= 3 and v[2])]


# ---------------------------------------------------------------- I-1 data
def test_I1_the_premove_copy_is_pinned():
    assert hashlib.md5(COPY.read_bytes()).hexdigest() == COPY_MD5


def test_I1_the_copy_reads_as_the_note_counts():
    assert (len(KINDS), len(_copy_literal("_SPECIAL_DISPATCH")), len(WITH_CLASS), len(NO_CLASS)) == (157, 154, 92, 62)
    assert _copy_bespoke() == {"sos": ("emit_sos", "certify_sos_point"), "bracket": ("emit_bracket",
                               "certify_bracket_point"), "valuation": ("emit_padic", "certify_valuation_point")}


def test_I1_routing_kinds_are_the_copys_verbatim():
    assert routing_mod()._SPECIAL_KINDS == tuple(KINDS)


def test_I1_routing_dispatch_is_the_copys_verbatim():
    assert list(routing_mod()._SPECIAL_DISPATCH.items()) == list(_copy_literal("_SPECIAL_DISPATCH").items())


def test_I1_routing_bespoke_arms_are_the_copys_three_imports():
    assert routing_mod()._BESPOKE_ARMS == _copy_bespoke()


@pytest.mark.parametrize("name", NAMES)
def test_I1_c2b1_certify_and_routing_hold_one_object(name):
    assert getattr(certify_mod(), name) is getattr(routing_mod(), name)


# ---------------------------------------------------------------- I-2 resolution, per kind
@pytest.mark.parametrize("kind", KINDS)
def test_I2_routing_resolves_the_copys_arm(kind):
    module, fn = _copy_arms()[kind]
    assert routing_mod().certify_arm(kind) is getattr(importlib.import_module(f"telperion.{module}"), fn)


@pytest.mark.parametrize("kind", KINDS)
def test_I2_certify_calls_exactly_that_arm(monkeypatch, kind):
    module, fn = _copy_arms()[kind]
    calls = []
    monkeypatch.setattr(importlib.import_module(f"telperion.{module}"), fn,
                        lambda family, pt, name: calls.append((family, pt, name)) or ("inst", 1))
    stub, pt = SimpleNamespace(kind=kind), {"p": 1}
    assert certify_mod()._certify_special_point(stub, pt, "n") == ("inst", 1)
    assert calls == [(stub, pt, "n")]


@pytest.mark.parametrize("kind", WITH_CLASS)
def test_I2_emitter_for_gives_the_copys_class(kind):
    module, _fn, cls = _copy_literal("_SPECIAL_DISPATCH")[kind][:3]
    named = getattr(importlib.import_module(f"telperion.{module}"), cls)
    # the named object is a class, or a factory returning the emitter (turing_band's TuringBandEmitter): emitter_for
    # calls it either way
    assert type(certify_mod().emitter_for(kind)) is (named if isinstance(named, type) else type(named()))


# ---------------------------------------------------------------- c2b-2 precedence and the error texts
def test_c2b2_no_kind_is_in_both_tables():
    r = routing_mod()
    assert set(r._BESPOKE_ARMS) & set(r._SPECIAL_DISPATCH) == set()


def test_c2b2_certify_arm_on_an_unknown_kind_raises_the_copys_text():
    want = _copy_error_texts("_certify_special_point", UNKNOWN)
    with pytest.raises(ValueError) as e:
        routing_mod().certify_arm(UNKNOWN)
    assert [str(e.value)] == want


def test_c2b2_certify_on_an_unknown_kind_raises_the_copys_text():
    want = _copy_error_texts("_certify_special_point", UNKNOWN)
    with pytest.raises(ValueError) as e:
        certify_mod()._certify_special_point(SimpleNamespace(kind=UNKNOWN), {}, "n")
    assert [str(e.value)] == want


def test_c2b2_emitter_for_unknown_kind_is_a_keyerror():
    with pytest.raises(KeyError) as e:
        certify_mod().emitter_for(UNKNOWN)
    assert e.value.args == (UNKNOWN,)


def test_c2b2_emitter_for_a_kind_with_no_class_raises_the_copys_text():
    kind = NO_CLASS[0]
    want = _copy_error_texts("emitter_for", kind)
    with pytest.raises(ValueError) as e:
        certify_mod().emitter_for(kind)
    assert [str(e.value)] == want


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


# ---------------------------------------------------------------- w-2: the comments moved with the tables
def table_source(text: str, name: str) -> str:
    """The source of the module-level assignment to `name`, from the first line of the comment block directly above
    it to the assignment's last line."""
    lines = text.split("\n")
    node = next(n for n in ast.parse(text).body if isinstance(n, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == name for t in n.targets))
    first = node.lineno - 1
    while first > 0 and lines[first - 1].lstrip().startswith("#"):
        first -= 1
    return "\n".join(lines[first:node.end_lineno])


@pytest.mark.parametrize("name", NAMES[:2])
def test_w2_the_moved_table_with_its_comments_is_byte_equal(name):
    want = table_source(COPY.read_text(encoding="utf-8"), name)
    got = table_source((SRC / "routing.py").read_text(encoding="utf-8"), name)
    assert want.startswith("#") and got == want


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
