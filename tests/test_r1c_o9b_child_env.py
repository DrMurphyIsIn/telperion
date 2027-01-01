"""Round One C-5b (bb R-85 (b); C5B_CHILD_ENV_NOTE v0.1 1378aad6; bb's FIT REVIEW_R1C_C5B_NOTE_v0.1_bb 38b7ee99): a
test's child process builds its environment from the parent's. PYTHONPATH is src/ FIRST, then the inherited value,
never replaced, so whatever the parent's environment holds (a blocker first on PYTHONPATH, the suite's guard) reaches
the child. No Lean; every row reads source or calls the helper.

- R-6 (static): every PYTHONPATH write under tests/ (any depth; tests/fixtures/ left out: byte copies pinned by md5,
  never run) takes its value from tests/child_env.py's child_pythonpath(). The write forms read (bb Q-5): a dict key,
  a keyword in a call (`dict(os.environ, PYTHONPATH=...)`), a subscript assignment, and monkeypatch.setenv. REMOVAL is
  a write too (bb b-1): pop, del, monkeypatch.delenv and a comprehension that filters the key out.
- R-6i: a child Python run isolated (an argv holding sys.executable and -I, -E or -S: PYTHONPATH and the site are
  ignored) or with an environment built from nothing (a dict literal with no ** of os.environ) is named in EXCEPTIONS
  (bb Q-4, b-2), one line per entry: why; whether it can import an optional package; if it can, the row checks that
  its code blocks the package itself.
- The helper's own rows: src first, then the inherited value; an empty inherited value adds no empty entry.

The scan's limits: it reads each file's ast; a PYTHONPATH key built at run time (a computed string) is not seen."""
from __future__ import annotations

import ast
import os
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"
SRC = ROOT / "src"
KEY = "PYTHONPATH"
ISOLATING = ("-I", "-E", "-S")
#: Left out of the scan, with the reason.
SKIP_DIRS = {"fixtures": "byte copies of old source pinned by md5 (read as text, never run)"}
HELPER = "child_env.py"

#: bb b-2: (file, function, kind) -> (why; can it import an optional package). Exact: each entry is found by the scan.
EXCEPTIONS = {
    ("tests/test_hardening2.py", "test_init_scaffold_generates_and_checks", "built_from_nothing"): (
        "a scaffolded project's generate step runs with nothing inherited (PATH /usr/bin:/bin keeps toolchains off "
        "it); its PYTHONPATH still comes from child_pythonpath() (bb Q-2)",
        "no: the scaffold imports telperion's core"),
    ("tests/test_o8_lazy_init.py", "_version_in", "pythonpath_write"): (
        "C-4's sourceless-install row: the child must import a TEMPORARY copy of the package (tmp/src), so its "
        "PYTHONPATH is that copy's src on purpose, not this tree's", "no: the copy holds telperion/__init__.py only"),
    ("tests/test_r2_1a_a2_registry.py", "_probe", "isolated"): (
        "A2-21 and A2-23's installed-copy probe: the child imports an installed-layout copy of the package (a tmp "
        "site, given as its argument) and nothing of this tree, so it runs -I on purpose",
        "no: the modules the copy loads import only the standard library and each other"),
    ("tests/test_tb3_backend.py", "_link_plan", "built_from_nothing"): (
        "B-3 m-1's two rows: a Plan's environment for build_argv, which is pure; no child process is started",
        "no: nothing is run"),
    ("tests/test_tb3_controls.py", "test_b2a_h2_the_built_search_path_equals_lakes_for_an_env_with_no_package",
     "built_from_nothing"): (
        "B-2a v-2's equality row: lake build and lake env on an env of ours, with an environment built from "
        "nothing so nothing of the runner's reaches lake; in the sandbox-controls job only",
        "no: lake needs nothing of this tree"),
}
OPTIONAL = ("mcp", "anyio")


def _files(tests_dir: Path):
    for p in sorted(tests_dir.rglob("*.py")):
        rel = p.relative_to(tests_dir)
        if rel.parts[0] in SKIP_DIRS or "__pycache__" in rel.parts or rel.as_posix() == HELPER:
            continue
        yield p


def _is_key(node) -> bool:
    return isinstance(node, ast.Constant) and node.value == KEY


def _helper_value(node) -> bool:
    return isinstance(node, ast.Call) and ast.unparse(node.func).split(".")[-1] == "child_pythonpath"


def _functions(tree):
    """(function name, node) for every def; module level as "<module>"."""
    out = [("<module>", tree)]
    out += [(n.name, n) for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    return out


def _innermost(tree):
    owner = {}
    for name, fn in sorted(_functions(tree), key=lambda x: 0 if x[0] == "<module>" else 1):
        for n in ast.walk(fn):
            owner[id(n)] = name
    return owner


def scan(tests_dir: Path = TESTS) -> list[tuple[str, str, str, int]]:
    """(file, function, kind, line) for every site the rule reads. kind: "pythonpath_write" (a write whose value is
    not child_pythonpath(), or a removal), "isolated", "built_from_nothing"."""
    root = tests_dir.parent
    out = []
    for p in _files(tests_dir):
        rel = p.relative_to(root).as_posix()
        tree = ast.parse(p.read_text(encoding="utf-8"))
        owner = _innermost(tree)

        def add(kind, node):
            out.append((rel, owner.get(id(node), "<module>"), kind, node.lineno))

        for n in ast.walk(tree):
            if isinstance(n, ast.Dict):                                   # {..., "PYTHONPATH": v}
                for k, v in zip(n.keys, n.values):
                    if _is_key(k) and not _helper_value(v):
                        add("pythonpath_write", n)
            elif isinstance(n, ast.Call):
                f = ast.unparse(n.func)
                for kw in n.keywords:                                     # dict(os.environ, PYTHONPATH=v)
                    if kw.arg == KEY and not _helper_value(kw.value):
                        add("pythonpath_write", n)
                if f.endswith("setenv") and n.args and _is_key(n.args[0]) and not (
                        len(n.args) > 1 and _helper_value(n.args[1])):
                    add("pythonpath_write", n)                            # monkeypatch.setenv("PYTHONPATH", v)
                if (f.endswith(".pop") or f.endswith("delenv")) and n.args and _is_key(n.args[0]):
                    add("pythonpath_write", n)                            # removal: pop / delenv
                env = next((kw.value for kw in n.keywords if kw.arg == "env"), None)
                if isinstance(env, ast.Name):
                    fn = next((f2 for name, f2 in _functions(tree) if name == owner.get(id(n))), tree)
                    env = next((a.value for a in ast.walk(fn) if isinstance(a, ast.Assign) and any(
                        isinstance(t, ast.Name) and t.id == env.id for t in a.targets)), None)
                if isinstance(env, ast.Dict) and None not in env.keys:   # no ** of anything: built from nothing
                    add("built_from_nothing", n)
            elif isinstance(n, (ast.Assign, ast.AugAssign)):              # x["PYTHONPATH"] = v
                targets = n.targets if isinstance(n, ast.Assign) else [n.target]
                if any(isinstance(t, ast.Subscript) and _is_key(t.slice) for t in targets) and \
                        not _helper_value(n.value):
                    add("pythonpath_write", n)
            elif isinstance(n, ast.Delete):                               # del x["PYTHONPATH"]
                if any(isinstance(t, ast.Subscript) and _is_key(t.slice) for t in n.targets):
                    add("pythonpath_write", n)
            elif isinstance(n, (ast.DictComp, ast.ListComp, ast.SetComp, ast.GeneratorExp)):
                if any(_is_key(c) for g in n.generators for cond in g.ifs for c in ast.walk(cond)):
                    add("pythonpath_write", n)                            # a comprehension filtering the key out
            if isinstance(n, (ast.List, ast.Tuple)):                      # [sys.executable, "-I", ...]
                if any(ast.unparse(e) == "sys.executable" for e in n.elts) and any(
                        isinstance(e, ast.Constant) and e.value in ISOLATING for e in n.elts):
                    add("isolated", n)
    return out


def _tabled(site) -> bool:
    return (site[0], site[1], site[2]) in EXCEPTIONS


# ---------------------------------------------------------------- R-6, R-6i
def test_R6_every_pythonpath_write_takes_the_helpers_value():
    bad = sorted(f"{f}:{ln} {fn}" for f, fn, k, ln in scan() if k == "pythonpath_write" and not _tabled((f, fn, k)))
    assert bad == [], f"{len(bad)} PYTHONPATH write(s) or removal(s) not from child_pythonpath(): {bad}"


def test_R6i_every_isolated_or_built_from_nothing_child_is_tabled():
    bad = sorted(f"{f}:{ln} {fn} ({k})" for f, fn, k, ln in scan()
                 if k in ("isolated", "built_from_nothing") and not _tabled((f, fn, k)))
    assert bad == [], f"{len(bad)} child(ren) isolated or built from nothing and not in EXCEPTIONS: {bad}"


def test_R6i_the_exception_table_is_exact():
    found = {(f, fn, k) for f, fn, k, _ in scan()}
    assert set(EXCEPTIONS) - found == set(), sorted(set(EXCEPTIONS) - found)
    assert all(why and optional for why, optional in EXCEPTIONS.values())


def test_R6i_a_tabled_child_that_can_import_an_optional_package_blocks_it_itself():
    """bb b-2: for an entry whose child can import an optional package, its function's code sets
    sys.modules[<package>] = None (C-4's form). No entry says so today."""
    missing = []
    for (f, fn, _kind), (_why, optional) in EXCEPTIONS.items():
        if optional.startswith("no"):
            continue
        text = ast.unparse(next(n for n in ast.walk(ast.parse((ROOT / f).read_text(encoding="utf-8")))
                                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name == fn))
        missing += [f"{f}::{fn} {pkg}" for pkg in OPTIONAL
                    if pkg in optional and f"sys.modules['{pkg}'] = None" not in text]
    assert missing == [], missing


# ---------------------------------------------------------------- the helper (tests/child_env.py)
def _helper():
    sys.path.insert(0, str(TESTS))
    import child_env
    return child_env


def test_the_helper_puts_src_first_then_the_inherited_value(monkeypatch):
    ce = _helper()
    monkeypatch.setenv(KEY, os.pathsep.join(["/a", "/b"]))
    assert ce.child_pythonpath() == os.pathsep.join([str(SRC), "/a", "/b"])
    env = ce.child_env(EXTRA="1")
    assert env[KEY] == ce.child_pythonpath() and env["EXTRA"] == "1" and env["PATH"] == os.environ["PATH"]


def test_an_empty_inherited_value_adds_no_empty_entry(monkeypatch):
    ce = _helper()
    monkeypatch.setenv(KEY, "")
    assert ce.child_pythonpath() == str(SRC)
    monkeypatch.delenv(KEY)
    assert ce.child_pythonpath() == str(SRC)


# ---------------------------------------------------------------- plants, as rows (a temporary test tree)
PLANTS = {
    "dict": ('import os\ndef test_x():\n    env = {**os.environ, "PYTHONPATH": "src"}\n', "pythonpath_write"),
    "keyword": ('import os\ndef test_x():\n    env = dict(os.environ, PYTHONPATH="src")\n', "pythonpath_write"),
    "subscript": ('import os\ndef test_x():\n    env = dict(os.environ)\n    env["PYTHONPATH"] = "src"\n',
                  "pythonpath_write"),
    "setenv": ('def test_x(monkeypatch):\n    monkeypatch.setenv("PYTHONPATH", "src")\n', "pythonpath_write"),
    "pop": ('import os\ndef test_x():\n    env = dict(os.environ)\n    env.pop("PYTHONPATH", None)\n',
            "pythonpath_write"),
    "del": ('import os\ndef test_x():\n    env = dict(os.environ)\n    del env["PYTHONPATH"]\n', "pythonpath_write"),
    "delenv": ('def test_x(monkeypatch):\n    monkeypatch.delenv("PYTHONPATH")\n', "pythonpath_write"),
    "comprehension": ('import os\ndef test_x():\n'
                      '    env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}\n', "pythonpath_write"),
    "isolated": ('import subprocess, sys\ndef test_x():\n    subprocess.run([sys.executable, "-I", "-c", "1"])\n',
                 "isolated"),
    "built_from_nothing": ('import subprocess, sys\ndef test_x():\n    subprocess.run([sys.executable, "-c", "1"], '
                           'env={"PATH": "/usr/bin"})\n', "built_from_nothing"),
}


@pytest.mark.parametrize("name", sorted(PLANTS))
def test_R6_control_a_planted_site_is_found(tmp_path, name):
    text, kind = PLANTS[name]
    d = tmp_path / "tests"
    d.mkdir()
    (d / "test_planted.py").write_text(text, encoding="utf-8")
    assert [(f, fn, k) for f, fn, k, _ in scan(d)] == [("tests/test_planted.py", "test_x", kind)]


def test_R6_control_the_helpers_value_and_inherited_children_are_not_sites(tmp_path):
    d = tmp_path / "tests"
    d.mkdir()
    (d / "test_ok.py").write_text(
        "import os, subprocess, sys\nfrom child_env import child_env, child_pythonpath\n"
        "def test_x(monkeypatch):\n    monkeypatch.setenv('PYTHONPATH', child_pythonpath())\n"
        "    env = {**os.environ, 'PYTHONPATH': child_pythonpath()}\n"
        "    subprocess.run([sys.executable, '-B', '-c', '1'], env=child_env())\n", encoding="utf-8")
    (d / "fixtures").mkdir()
    (d / "fixtures" / "old.py").write_text("env = {'PYTHONPATH': 'x'}\n", encoding="utf-8")
    assert scan(d) == []
