"""Make tests/fixtures/o8_export_pin.json: what `telperion` exposed at main 2fabd91a, before O8's lazy init (C-4).

Run ONCE, at main 2fabd91a (the eager package init), with the suite's interpreter, from the repository root:
    PYTHONPATH=src python -B tests/fixtures/make_o8_export_pin.py
The pin is main's, and it is never regenerated from a later tree: tests/test_o8_lazy_init.py holds the lazy init to it.
It records, from the EAGER init:
  exports       every object the init binds by `from .m import a [as b]`: b -> [m, a], each checked to be the same
                object as getattr(telperion.m, a) in a live import;
  module_attrs  the submodules bound as package attributes after `import telperion` (a side effect of the imports);
  submodules    every first-level submodule on disk (pkgutil), except __main__ (importing it runs the CLI);
  modules       every module of the package tree (pkgutil.walk_packages) except the __main__ modules, and, in
                not_importable, those that fail to import in a fresh interpreter, with the exception's class;
  registry      the negative-control adapters registered after `import telperion`, in order;
  emitters      emitter_sensitivity's discovery (discover_emitters, unclassified_emitters, stray_registry_entries) in
                a fresh interpreter that imports only telperion.emitter_sensitivity;
  version       __version__ and pyproject.toml's version, as they read at main.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import pkgutil
import subprocess
import sys
import tomllib
import types
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "src"
INIT = SRC / "telperion" / "__init__.py"
OUT = Path(__file__).with_name("o8_export_pin.json")


def _fresh_import(mod: str) -> str | None:
    code = f"import importlib; importlib.import_module({mod!r})"
    r = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True,
                       env={**os.environ, "PYTHONPATH": str(SRC), "PYTHONDONTWRITEBYTECODE": "1"})
    if r.returncode == 0:
        return None
    last = (r.stderr.strip().splitlines() or ["?"])[-1]
    return last.split(":", 1)[0]


def _discovery() -> dict:
    code = ("import json; from telperion.emitter_sensitivity import discover_emitters, unclassified_emitters, "
            "stray_registry_entries; print(json.dumps({'discovered': sorted(c.__name__ for c in discover_emitters()), "
            "'unclassified': unclassified_emitters(), 'stray': stray_registry_entries()}))")
    r = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True, check=True,
                       env={**os.environ, "PYTHONPATH": str(SRC), "PYTHONDONTWRITEBYTECODE": "1"})
    return json.loads(r.stdout.strip().splitlines()[-1])


def main() -> None:
    import telperion
    from telperion.negative_control_harness import registered_adapters
    tree = ast.parse(INIT.read_text(encoding="utf-8"))
    exports: dict[str, list[str]] = {}
    for node in tree.body:
        if isinstance(node, ast.ImportFrom) and node.level == 1 and node.module:
            for a in node.names:
                exports[a.asname or a.name] = [node.module, a.name]
    for name, (m, a) in exports.items():
        assert getattr(telperion, name) is getattr(sys.modules[f"telperion.{m}"], a), name
    module_attrs = sorted(n for n, v in vars(telperion).items()
                          if isinstance(v, types.ModuleType) and not n.startswith("__"))
    submodules = sorted(m.name for m in pkgutil.iter_modules(telperion.__path__) if not m.name.startswith("__"))
    modules = sorted(m.name for m in pkgutil.walk_packages(telperion.__path__, "telperion.")
                     if m.name.rsplit(".", 1)[-1] != "__main__")
    with ThreadPoolExecutor(8) as ex:
        fails = dict(zip(modules, ex.map(_fresh_import, modules)))
    pin = {
        "generated_at_commit": subprocess.run(["git", "--no-optional-locks", "rev-parse", "HEAD"], cwd=ROOT,
                                              capture_output=True, text=True, check=True).stdout.strip(),
        "init_md5": hashlib.md5(INIT.read_bytes()).hexdigest(),
        "python": sys.version.split()[0],
        "exports": dict(sorted(exports.items())),
        "module_attrs": module_attrs,
        "submodules": submodules,
        "modules": modules,
        "not_importable": {m: e for m, e in sorted(fails.items()) if e},
        "registry": list(registered_adapters()),
        "emitters": _discovery(),
        "version": {"__version__": telperion.__version__,
                    "pyproject": tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"]
                    ["version"]},
    }
    OUT.write_text(json.dumps(pin, indent=1) + "\n", encoding="utf-8")
    print(f"{OUT.name}: {len(exports)} exports, {len(module_attrs)} module attrs, {len(submodules)} submodules, "
          f"{len(modules)} modules ({len(pin['not_importable'])} not importable), {len(pin['registry'])} adapters, "
          f"{len(pin['emitters']['discovered'])} emitters discovered")


if __name__ == "__main__":
    main()
