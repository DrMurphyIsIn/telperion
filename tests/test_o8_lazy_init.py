"""O8 (C-4, KERNEL_BRIDGE_ARCH v0.3 line 129): a lazy package init (PEP 562) and __version__ from package metadata.

The ARCH's control: every old export still importable. The list is pinned from main 2fabd91a's EAGER init
(tests/fixtures/o8_export_pin.json, made once by tests/fixtures/make_o8_export_pin.py) and never regenerated.
Each row that reads `import telperion` runs in a fresh interpreter, so the suite's own imports cannot hide a change.
"""
from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
PIN = json.loads((ROOT / "tests" / "fixtures" / "o8_export_pin.json").read_text(encoding="utf-8"))
HEAVY = ("sympy", "mpmath", "flint")
IMPORTABLE = [m for m in PIN["modules"] if m not in PIN["not_importable"]]


def _child(code: str) -> dict:
    """Run `code` in a fresh interpreter on src/; it prints one JSON value as its last line."""
    r = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True, timeout=300,
                       env={**os.environ, "PYTHONPATH": str(SRC), "PYTHONDONTWRITEBYTECODE": "1"})
    assert r.returncode == 0, r.stderr[-3000:]
    return json.loads(r.stdout.strip().splitlines()[-1])


def _same_object_code(first: list[str]) -> str:
    """Child code: import `first` (in order), then check every pinned name by `from telperion import X` and by
    attribute access, each against its source object."""
    return (
        "import importlib, json, sys\n"
        f"PIN = json.loads({json.dumps(json.dumps({k: PIN[k] for k in ('exports', 'module_attrs', 'submodules')}))})\n"
        f"for m in {first!r}:\n"
        "    importlib.import_module(m)\n"
        "import telperion\n"
        "bad = []\n"
        "for name, (m, a) in PIN['exports'].items():\n"
        "    ns = {}\n"
        "    exec(f'from telperion import {name} as v', ns)\n"
        "    got, got2 = ns['v'], getattr(telperion, name)\n"
        "    want = getattr(importlib.import_module('telperion.' + m), a)\n"
        "    if got is not want or got2 is not want:\n"
        "        bad.append(name)\n"
        "for name in sorted(set(PIN['module_attrs']) | set(PIN['submodules'])):\n"
        "    if name in PIN['exports']:\n"
        "        continue\n"
        "    ns = {}\n"
        "    exec(f'from telperion import {name} as v', ns)\n"
        "    if ns['v'] is not sys.modules['telperion.' + name]:\n"
        "        bad.append(name)\n"
        "for name in PIN['module_attrs']:\n"
        "    if name not in PIN['exports'] and getattr(telperion, name) is not sys.modules['telperion.' + name]:\n"
        "        bad.append(name)\n"
        "print(json.dumps(sorted(set(bad))))\n"
    )


def test_R1a_every_pinned_name_is_the_same_object_after_import_telperion_alone():
    """Every export (925), every submodule bound at main (227) and every first-level submodule (305): importable by
    `from telperion import X` and (for the names main bound) by attribute access, and the same object as main's."""
    assert len(PIN["exports"]) == 925 and len(PIN["module_attrs"]) == 227 and len(PIN["submodules"]) == 305
    assert _child(_same_object_code([])) == []


def test_R1b_every_pinned_name_is_the_same_object_after_every_module_is_imported_first():
    """The order that loads each submodule BEFORE its export is read: the four names that are both an export and a
    submodule (certify, emit, formalize, limit_probe) must still give the export, as main does."""
    assert sorted(set(PIN["exports"]) & set(PIN["submodules"])) == ["certify", "emit", "formalize", "limit_probe"]
    assert _child(_same_object_code(IMPORTABLE)) == []


def test_R2_import_telperion_loads_no_submodule_and_no_heavy_module():
    """`import telperion` imports no telperion submodule (negative_control_harness and negctrl_adapters included)
    and none of sympy, mpmath, flint."""
    out = _child("import json, sys, telperion\n"
                 "print(json.dumps(sorted(m for m in sys.modules if m.startswith('telperion.')"
                 f" or m.split('.')[0] in {HEAVY!r})))\n")
    assert out == []


def _pyproject_version() -> str:
    return tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]


def test_R3a_version_equals_pyprojects():
    out = _child("import json, telperion; print(json.dumps(telperion.__version__))")
    assert out == _pyproject_version() == "0.2.0.dev0"


def test_R3b_version_comes_from_package_metadata_first():
    """With importlib.metadata answering (an install), __version__ is metadata's answer."""
    out = _child("import importlib.metadata as md, json\n"
                 "md.version = lambda name: '9.9.9+' + name\n"
                 "import telperion; print(json.dumps(telperion.__version__))")
    assert out == "9.9.9+telperion"


def test_R3c_the_stamp_stays_0_1_6():
    """The header and hash stamp of every emitted file (provenance, cache) is STAMP_VERSION, unchanged."""
    out = _child("import json, telperion; print(json.dumps(telperion.STAMP_VERSION))")
    assert out == PIN["version"]["__version__"] == "0.1.6"


def test_R3d_no_module_but_the_init_reads_version():
    """provenance.py and cache.py read STAMP_VERSION; no other module of src/telperion names __version__."""
    hits, stamp = [], []
    for f in sorted((SRC / "telperion").rglob("*.py")):
        if f == SRC / "telperion" / "__init__.py":
            continue
        for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
            if isinstance(node, ast.ImportFrom):
                hits += [f.name for a in node.names if a.name == "__version__"]
                stamp += [f.name for a in node.names if a.name == "STAMP_VERSION"]
            elif isinstance(node, ast.Name) and node.id == "__version__":
                hits.append(f.name)
    assert hits == [] and sorted(set(stamp)) == ["cache.py", "provenance.py"], (hits, stamp)


def test_R4_the_registry_is_full_after_importing_the_harness_alone():
    """bb's c4-3: the registry's ORDERED keys equal main's in each of three entry orders (R4, R4b, R4c)."""
    out = _child("import json\n"
                 "from telperion.negative_control_harness import registered_adapters\n"
                 "print(json.dumps(list(registered_adapters())))")
    assert out == PIN["registry"] and len(out) == 58


def test_R4b_the_registry_order_after_import_telperion_then_the_harness():
    out = _child("import json, telperion\n"
                 "from telperion.negative_control_harness import registered_adapters\n"
                 "print(json.dumps(list(registered_adapters())))")
    assert out == PIN["registry"]


def test_R4c_the_registry_order_when_an_adapter_module_is_imported_first():
    """The last adapter of negctrl_adapters' list, imported first: the package's own init still runs first, so the
    order is main's."""
    out = _child("import json\n"
                 "import telperion.negctrl_adapters.adapter_zero_sum_majorant\n"
                 "from telperion.negative_control_harness import registered_adapters\n"
                 "print(json.dumps(list(registered_adapters())))")
    assert out == PIN["registry"]


def test_R5_dir_lists_every_pinned_name_and_no_submodule_main_left_unloaded():
    """dir(telperion) holds every export, every submodule main had bound, and the versions; and (v3, from bb's n-1)
    NO submodule main had left unloaded (mcp_server, the labs, ...): inspect.getmembers and pydoc walk dir() and get
    each name, which would import such a module (mcp_server exits when mcp is missing)."""
    out = set(_child("import json, telperion; print(json.dumps(dir(telperion)))"))
    want = set(PIN["exports"]) | set(PIN["module_attrs"]) | {"__version__", "STAMP_VERSION"}
    unloaded_at_main = set(PIN["submodules"]) - set(PIN["module_attrs"]) - set(PIN["exports"])
    assert sorted(want - out) == [] and sorted(out & unloaded_at_main) == []


def _alone(mod: str) -> str | None:
    r = subprocess.run([sys.executable, "-B", "-c", f"import importlib; importlib.import_module({mod!r})"],
                       capture_output=True, text=True, timeout=300,
                       env={**os.environ, "PYTHONPATH": str(SRC), "PYTHONDONTWRITEBYTECODE": "1"})
    return None if r.returncode == 0 else f"{mod}: {(r.stderr.strip().splitlines() or ['?'])[-1]}"


def test_R6_every_module_imports_alone_in_a_fresh_interpreter():
    """A lazy init changes import order (a module no longer runs after the whole package): no cycle may break.
    424 modules (the tree but __main__), each first in its own interpreter."""
    assert len(IMPORTABLE) == 424
    with ThreadPoolExecutor(8) as ex:
        bad = [b for b in ex.map(_alone, IMPORTABLE) if b]
    assert bad == []


def test_R7_the_guarded_names_are_the_exports_named_like_a_submodule():
    """The package refuses to let a submodule's import rebind an export of the same name; the guarded set is read
    against the init's own export table and the submodules on disk, so a new such name cannot be missed."""
    out = _child("import json, pkgutil, telperion\n"
                 "subs = {m.name for m in pkgutil.iter_modules(telperion.__path__)}\n"
                 "print(json.dumps([sorted(telperion._GUARDED), sorted(set(telperion._export_table()) & subs)]))")
    assert out[0] == out[1] == ["certify", "emit", "formalize", "limit_probe"]


# bb's r-4: the pin is main's export set and is never regenerated. A later item that ADDS an export names it here; a
# removal fails R8 (and R1a, R1b).
ADDED_SINCE_PIN: list[str] = []


def test_R8_the_export_table_is_the_type_checking_block_and_holds_the_pin():
    """The init's one source of names: its `if TYPE_CHECKING:` block of `from .m import a` lines, which static
    tools and the import-graph helpers read. Every pinned name is in the table with the same module and attribute,
    and the table's other names are exactly ADDED_SINCE_PIN (bb's r-4)."""
    table = _child("import json, telperion; print(json.dumps(telperion._export_table()))")
    out = {k: list(v) for k, v in table.items()}
    assert {k: out.get(k) for k in PIN["exports"]} == PIN["exports"]
    assert sorted(set(out) - set(PIN["exports"])) == sorted(ADDED_SINCE_PIN)


def test_R9_emitter_discovery_sees_mains_emitters_without_import_telperion():
    """emitter_sensitivity's completeness and stray gates walk Emitter.__subclasses__(), which sees only emitters
    already imported. At main the eager init imported them all; the lazy init must not shrink what the gates see:
    in a fresh interpreter that imports only telperion.emitter_sensitivity, discovery equals main's (170 emitters,
    no unclassified, no stray)."""
    out = _child("import json; from telperion.emitter_sensitivity import discover_emitters, unclassified_emitters, "
                 "stray_registry_entries; print(json.dumps({'discovered': sorted(c.__name__ for c in "
                 "discover_emitters()), 'unclassified': unclassified_emitters(), 'stray': stray_registry_entries()}))")
    assert out == PIN["emitters"] and len(out["discovered"]) == 170


# bb's rows c4-1 to c4-4 (the review of the C-4 note), added before GREEN.

def _version_in(tmp_path: Path, files: dict[str, str]) -> str:
    """A planted tree: <tmp>/src/telperion/__init__.py (this package's init alone) beside the given files; the
    version read with importlib.metadata answering 'not installed'."""
    pkg = tmp_path / "src" / "telperion"
    pkg.mkdir(parents=True)
    (pkg / "__init__.py").write_bytes((SRC / "telperion" / "__init__.py").read_bytes())
    for rel, text in files.items():
        (tmp_path / rel).write_text(text, encoding="utf-8")
    code = ("import importlib.metadata as md, json\n"
            "def _absent(name):\n"
            "    raise md.PackageNotFoundError(name)\n"
            "md.version = _absent\n"
            "import telperion; print(json.dumps([telperion.__file__, telperion.__version__]))")
    r = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True, timeout=120,
                       env={**os.environ, "PYTHONPATH": str(tmp_path / "src"), "PYTHONDONTWRITEBYTECODE": "1"})
    assert r.returncode == 0, r.stderr[-2000:]
    where, version = json.loads(r.stdout.strip().splitlines()[-1])
    assert Path(where).resolve().parent == pkg.resolve()
    return version


@pytest.mark.parametrize("files, want", [
    ({"pyproject.toml": '[project]\nname = "telperion"\nversion = "7.7.7"\n'}, "7.7.7"),
    ({"pyproject.toml": '[project]\nname = "not-telperion"\nversion = "7.7.7"\n'}, "0.0.0+unknown"),
    ({}, "0.0.0+unknown"),
    ({"src/pyproject.toml": '[project]\nname = "telperion"\nversion = "6.6.6"\n'}, "0.0.0+unknown"),
    ({"pyproject.toml": "[project\nname = "}, "0.0.0+unknown"),
], ids=["named", "planted-foreign", "absent", "not-parents2", "broken"])
def test_R10_the_source_checkout_fallback_reads_only_the_named_pyproject(tmp_path, files, want):
    """bb's c4-1: with no installed distribution, __version__ is read from parents[2]/pyproject.toml by tomllib, and
    only when its [project].name is "telperion"; a foreign, absent, misplaced or broken file gives 0.0.0+unknown.
    (c4-1's second row, no reader of __version__ left in provenance.py or cache.py, is R3d.)"""
    assert _version_in(tmp_path, files) == want


def test_R11a_the_package_is_a_module():
    """bb's c4-2: the package object, its class swapped for the guard, is still a types.ModuleType."""
    assert _child("import json, types, telperion; print(json.dumps(isinstance(telperion, types.ModuleType)))") is True


def test_R11b_the_guard_blocks_only_the_four_names():
    """bb's c4-2: binding each first-level submodule onto the package by setattr succeeds for every name but the
    four (certify, emit, formalize, limit_probe), and a planted fifth module name binds normally."""
    out = _child("import importlib, json, types, telperion\n"
                 f"subs = {PIN['submodules']!r}\n"
                 "refused = []\n"
                 "for n in subs:\n"
                 "    m = importlib.import_module('telperion.' + n)\n"
                 "    setattr(telperion, n, m)\n"
                 "    if getattr(telperion, n) is not m:\n"
                 "        refused.append(n)\n"
                 "fifth = types.ModuleType('telperion.zz_planted_fifth')\n"
                 "telperion.zz_planted_fifth = fifth\n"
                 "print(json.dumps([refused, telperion.zz_planted_fifth is fifth]))")
    assert out == [["certify", "emit", "formalize", "limit_probe"], True]


@pytest.mark.parametrize("first", ["", "telperion.certify", "import telperion.certify"],
                         ids=["fresh", "export-read-first", "submodule-loaded-first"])
def test_R11c_mock_patch_patches_the_export_as_today(first):
    """bb's c4-2: unittest.mock.patch("telperion.certify") replaces the exported object inside the block and puts the
    function back after it, whatever was read or imported before."""
    pre = first if first.startswith("import") else (f"_ = {first}" if first else "")
    out = _child("import json, telperion\n"
                 "from unittest import mock\n"
                 f"{pre}\n"
                 "with mock.patch('telperion.certify') as m:\n"
                 "    inside = telperion.certify is m\n"
                 "    from telperion import certify as c\n"
                 "    inside2 = c is m\n"
                 "from telperion.certify import certify as f\n"
                 "from telperion import certify as after\n"
                 "print(json.dumps([inside, inside2, telperion.certify is f, after is f]))")
    assert out == [True, True, True, True]


SETTERS = {"set_int_max_str_digits", "setrecursionlimit", "setcontext", "filterwarnings", "simplefilter",
           "resetwarnings", "seterr", "set_printoptions", "init_printing", "setlocale", "basicConfig", "setattr"}


def _import_time_statements(body, ctx=""):
    """(statement, context) for the statements that run when the module is imported: module level, into if/try/
    with/for/while and class bodies, not into functions, and not into `if __name__ == "__main__":` (script only).
    The context is "fallback" inside `except ImportError` / `except ModuleNotFoundError` after a `try:` that holds a
    relative import: the "run directly" fallback, which runs only when the package import fails."""
    for st in body:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        if isinstance(st, ast.If) and ast.unparse(st.test).replace("'", '"') == '__name__ == "__main__"':
            continue
        yield st, ctx
        if isinstance(st, ast.Try):
            relative = any(isinstance(n, ast.ImportFrom) and n.level for n in ast.walk(ast.Module(st.body, [])))
            yield from _import_time_statements(st.body, ctx)
            for h in st.handlers:
                names = {ast.unparse(h.type)} if h.type is not None and not isinstance(h.type, ast.Tuple) else \
                    {ast.unparse(e) for e in getattr(h.type, "elts", [])}
                fb = relative and names & {"ImportError", "ModuleNotFoundError"}
                yield from _import_time_statements(h.body, "fallback" if fb else ctx)
            yield from _import_time_statements(st.orelse, ctx)
            yield from _import_time_statements(st.finalbody, ctx)
        elif isinstance(st, ast.ClassDef):
            yield from _import_time_statements(st.body, ctx)
        else:
            for field in ("body", "orelse"):
                yield from _import_time_statements(getattr(st, field, []) or [], ctx)


def _root(node):
    while isinstance(node, (ast.Attribute, ast.Subscript, ast.Call)):
        node = node.func if isinstance(node, ast.Call) else node.value
    return node.id if isinstance(node, ast.Name) else None


def _own_module(node, sys_names) -> bool:
    """The chain passes through sys.modules[__name__]: the module's own object, a telperion global."""
    while isinstance(node, (ast.Attribute, ast.Subscript, ast.Call)):
        if (isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Name) and node.slice.id == "__name__"
                and isinstance(node.value, ast.Attribute) and node.value.attr == "modules"
                and isinstance(node.value.value, ast.Name) and node.value.value.id in sys_names):
            return True
        node = node.func if isinstance(node, ast.Call) else node.value
    return False


def foreign_setters(pkg: Path) -> list[tuple[str, int, str, str]]:
    """(file, line, what, context) for each import-time statement of a module under `pkg` that assigns an attribute
    or item of a non-telperion import, calls a method of one as a statement, or calls a named global setter."""
    hits = []
    for f in sorted(pkg.rglob("*.py")):
        stmts = list(_import_time_statements(ast.parse(f.read_text(encoding="utf-8")).body))
        foreign, sys_names = set(), set()
        for st, _ in stmts:
            if isinstance(st, ast.Import):
                for a in st.names:
                    if a.name.split(".")[0] != "telperion":
                        foreign.add(a.asname or a.name.split(".")[0])
                        if a.name == "sys":
                            sys_names.add(a.asname or "sys")
            elif isinstance(st, ast.ImportFrom) and st.level == 0 and (st.module or "").split(".")[0] != "telperion":
                foreign.update(a.asname or a.name for a in st.names)
        rel = f.relative_to(pkg.parent).as_posix()
        for st, ctx in stmts:
            targets = st.targets if isinstance(st, ast.Assign) else \
                [st.target] if isinstance(st, (ast.AugAssign, ast.AnnAssign)) else []
            for t in [e for t in targets for e in (t.elts if isinstance(t, (ast.Tuple, ast.List)) else [t])]:
                if isinstance(t, (ast.Attribute, ast.Subscript)) and _root(t) in foreign \
                        and not _own_module(t, sys_names):
                    hits.append((rel, st.lineno, "assigns " + ast.unparse(t), ctx))
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Call) and _root(st.value.func) in foreign \
                    and not _own_module(st.value.func, sys_names):
                hits.append((rel, st.lineno, "calls " + ast.unparse(st.value.func), ctx))
            if not isinstance(st, (ast.ClassDef, ast.If, ast.Try, ast.With, ast.For, ast.While)):
                for node in ast.walk(st):
                    if isinstance(node, ast.Call):
                        name = node.func.attr if isinstance(node.func, ast.Attribute) else getattr(node.func, "id", "")
                        if name in SETTERS:
                            hits.append((rel, st.lineno, "calls the setter " + ast.unparse(node.func), ctx))
    return sorted(set(hits))


def test_R12_no_import_time_statement_sets_a_global_outside_telperion():
    """bb's c4-4: a lazy init changes WHEN a module's import-time statements run, so none may set a global outside
    telperion (mpmath's dps or prec, a flint context, set_int_max_str_digits, setrecursionlimit, a decimal context,
    warnings filters, ...). The one reasoned exception is the "run directly" fallback, `sys.path.insert(...)` inside
    `except ImportError` after a `try:` of relative imports: it runs only when the package import fails, that is when
    the file is executed as a script. signature_gate.py's (bb's n-2) is one of them; the row names it."""
    hits = foreign_setters(SRC / "telperion")
    fallbacks = [h for h in hits if h[3] == "fallback"]
    assert [h for h in hits if h[3] != "fallback"] == []
    assert {h[2] for h in fallbacks} == {"calls sys.path.insert"}, sorted({h[2] for h in fallbacks})
    assert ("telperion/signature_gate.py", "calls sys.path.insert") in {(h[0], h[2]) for h in fallbacks}


# v3: bb's review of v2 (r-1, r-2, r-3 and n-1).

TRIAGE_PIN = json.loads((ROOT / "tests" / "fixtures" / "o8_triage_pin.json").read_text(encoding="utf-8"))


def test_R9b_triage_registry_equals_mains_without_import_telperion():
    """bb's r-1: prove2me.triage's registry_class_names walks Emitter.__subclasses__(); at main the eager init had
    loaded every module first. In a fresh interpreter, the walk and coverage_report()'s two lists equal main's
    (tests/fixtures/o8_triage_pin.json, made from main's tree). triage's call to telperion._load_all_exports() guards
    a gap that is latent today: every Emitter subclass outside the emit* modules is in tails, dichotomy or varmap,
    which EXTRA_EMITTER_MODULES lists, so removing the call alone fails nothing. The plant that shows this row's teeth
    removes the call and EXTRA_EMITTER_MODULES together (P-r1b)."""
    out = _child("import json; from telperion.prove2me.triage import registry_class_names, coverage_report\n"
                 "rep = coverage_report()\n"
                 "print(json.dumps([sorted(registry_class_names()), rep['unknown_rule_classes'],\n"
                 "                  rep['unmatched_registry_classes']]))")
    assert out == [TRIAGE_PIN["registry_class_names"], TRIAGE_PIN["unknown_rule_classes"],
                   TRIAGE_PIN["unmatched_registry_classes"]]
    assert len(out[0]) == 169


def test_R13_a_sourceless_install_is_a_named_import_error():
    """bb's r-2: the export table is read from the init's own source. With no source (the loader's get_source gives
    None), the first lazy name raises an ImportError that says so, not a TypeError from ast."""
    out = _child("import json, telperion\n"
                 "telperion.__spec__.loader.get_source = lambda name: None\n"
                 "try:\n"
                 "    telperion.safe_parse_expr\n"
                 "    print(json.dumps(['no error', '']))\n"
                 "except Exception as e:\n"
                 "    print(json.dumps([type(e).__name__, str(e)]))")
    assert out[0] == "ImportError" and "source" in out[1], out


def test_R14_a_star_import_binds_every_pinned_export_as_the_same_object():
    """bb's r-3: `from telperion import *` binds every export as main's star import did (main had no __all__ and
    bound every public name); the bound submodules too."""
    out = _child("import importlib, json, sys\n"
                 "ns = {}\n"
                 "exec('from telperion import *', ns)\n"
                 f"exports = {PIN['exports']!r}\n"
                 f"mods = {PIN['module_attrs']!r}\n"
                 "bad = [n for n, (m, a) in exports.items()\n"
                 "       if n not in ns or ns[n] is not getattr(importlib.import_module('telperion.' + m), a)]\n"
                 "bad += [n for n in mods if n not in exports and ns.get(n) is not sys.modules.get('telperion.' + n)]\n"
                 "print(json.dumps(sorted(bad)))")
    assert out == []


@pytest.mark.parametrize("blocked", [True, False], ids=["mcp-blocked", "mcp-as-installed"])
def test_R15a_hasattr_is_false_for_a_submodule_not_imported(blocked):
    """bb's r-5 (v4): attribute access imports only the submodules main's eager import had BOUND. So, as on main,
    hasattr(telperion, "mcp_server") is False when it was not imported, whether mcp is blocked or installed, and
    mcp_server is not imported. (v3 imported it: with mcp blocked its own guard raised SystemExit, which hasattr does
    not catch.)"""
    out = _child("import json, sys\n"
                 + ("sys.modules['mcp'] = None\n" if blocked else "")
                 + "import telperion\n"
                 "try:\n"
                 "    r = ['returned', hasattr(telperion, 'mcp_server')]\n"
                 "except BaseException as e:\n"
                 "    r = [type(e).__name__, str(e)[:200]]\n"
                 "print(json.dumps(r + ['telperion.mcp_server' in sys.modules]))")
    assert out == ["returned", False, False], out


def test_R15b_getmembers_does_not_touch_a_submodule_main_left_unloaded():
    """With mcp blocked, inspect.getmembers(telperion) (it walks dir() and gets each name) completes and imports
    neither telperion.mcp_server nor any other submodule main left unloaded."""
    out = _child("import inspect, json, sys\n"
                 "sys.modules['mcp'] = None\n"
                 "import telperion\n"
                 "n = len(inspect.getmembers(telperion))\n"
                 f"unloaded = {sorted(set(PIN['submodules']) - set(PIN['module_attrs']) - set(PIN['exports']))!r}\n"
                 "print(json.dumps([n > 0, [u for u in unloaded if 'telperion.' + u in sys.modules]]))")
    assert out == [True, []]


# v4: bb's r-5 (the review of v3).

def test_R16_the_block_names_exactly_the_submodules_main_bound():
    """r-5: the init's block names, by its `from .m import` and `from . import m` lines, every first-level submodule
    main's eager import bound as an attribute (the pin's 227 module_attrs), plus the four guarded names (bound to
    their exports), and no other."""
    out = _child("import json, telperion\n"
                 "telperion._load_all_exports()\n"
                 "mods = sorted(m for m in telperion._MODULES if '.' not in m)\n"
                 "print(json.dumps([mods, sorted(telperion._GUARDED)]))")
    modules, guarded = out
    assert sorted(set(modules) - set(guarded)) == sorted(PIN["module_attrs"])
    assert set(guarded) <= set(modules)


def test_R16b_attribute_access_imports_no_submodule_main_left_unloaded():
    """r-5: for each of the submodules main left unloaded (on disk, neither bound nor an export), hasattr is False and
    nothing is imported, with mcp blocked (mcp_server would end the process if it were imported)."""
    unloaded = sorted(set(PIN["submodules"]) - set(PIN["module_attrs"]) - set(PIN["exports"]))
    out = _child("import json, sys\n"
                 "sys.modules['mcp'] = None\n"
                 "import telperion\n"
                 f"names = {unloaded!r}\n"
                 "bad = []\n"
                 "for n in names:\n"
                 "    try:\n"
                 "        if hasattr(telperion, n) or 'telperion.' + n in sys.modules:\n"
                 "            bad.append(n)\n"
                 "    except BaseException as e:\n"
                 "        bad.append(n + ': ' + type(e).__name__)\n"
                 "print(json.dumps(bad))")
    assert len(unloaded) == 74 and out == [], out
