"""Make tests/fixtures/r1c_emitter_fingerprints.json: every emitter class's code fingerprint at main ed8aee9b.

Run ONCE, from a checkout of this tree, against a DETACHED tree at main ed8aee9b, with the suite's interpreter:
    python -B tests/fixtures/make_r1c_emitter_fingerprints.py --tree <detached tree at ed8aee9b> \\
        --head ed8aee9be6d887a56ed15ca261bf542bb6b85ff1 --out tests/fixtures/r1c_emitter_fingerprints.json
It REFUSES (exit 2, nothing written) when the tree's HEAD is not --head, when `git status` shows any change under the
tree's src/, or when --out already exists. The record is main's and is never regenerated from a later tree:
tests/test_r1c_emitter_fingerprints.py holds every later tree to it.

What it records, from a fresh interpreter whose PYTHONPATH is the tree's src/ (compute(), shared with the test):
  fingerprints   for every subclass of telperion.workflow.Emitter defined in the telperion package, keyed
                 "module:qualname": the value of the product's own Emitter.code_fingerprint() (the part of the header's
                 input-hash that covers emission code), called on an instance made by cls.__new__(cls) (the method
                 reads only type(self).__mro__, so no constructor runs);
  registry       emitter_sensitivity.discover_emitters() (the registry's own discovery) and its count;
  not_read       each class or module that could not be read, with the reason: a module that does not import, a class
                 with no instance, or a class in the MRO whose source inspect cannot read (code_fingerprint then uses
                 the empty-source hash for it, silently);
  python         the interpreter's version.
The classes are found by the registry's discovery AND by a walk of every module under src/telperion whose syntax tree
defines a class with a base named ...Emitter (that module is imported, so Emitter.__subclasses__() sees it).
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

CODE = r'''
import ast, importlib, inspect, json, sys
from pathlib import Path
import telperion
from telperion.workflow import Emitter
from telperion.emitter_sensitivity import discover_emitters
registry = discover_emitters()
pkg = Path(telperion.__file__).resolve().parent
not_read = {}
for p in sorted(pkg.rglob("*.py")):
    rel = p.relative_to(pkg).with_suffix("")
    mod = ".".join(("telperion",) + rel.parts)
    if mod.endswith(".__init__"):
        mod = mod[: -len(".__init__")]
    if mod.endswith(".__main__"):
        continue
    try:
        tree = ast.parse(p.read_text(encoding="utf-8"))
    except SyntaxError as e:
        not_read[mod] = "does not parse: " + str(e.msg)
        continue
    if any(isinstance(n, ast.ClassDef) and any(ast.unparse(b).rsplit(".", 1)[-1].endswith("Emitter") for b in n.bases)
           for n in ast.walk(tree)):
        try:
            importlib.import_module(mod)
        except BaseException as e:  # SystemExit included: a module that exits without an optional package
            not_read[mod] = "does not import: " + type(e).__name__
seen = {}
def walk(c):
    for s in c.__subclasses__():
        if s.__module__.startswith("telperion."):
            seen[s.__module__ + ":" + s.__qualname__] = s
        walk(s)
walk(Emitter)
fps = {}
for key, cls in sorted(seen.items()):
    for k in cls.__mro__:
        if (getattr(k, "__module__", "") or "").startswith("telperion"):
            try:
                inspect.getsource(k)
            except (OSError, TypeError) as e:
                not_read[key] = ("the source of " + k.__qualname__ + " is not readable (" + type(e).__name__
                                 + "): its part is the empty-source hash")
    try:
        inst = cls.__new__(cls)
    except Exception as e:
        not_read[key] = "no instance by cls.__new__(cls): " + type(e).__name__
        continue
    fps[key] = inst.code_fingerprint()
print(json.dumps({"registry": sorted(c.__module__ + ":" + c.__qualname__ for c in registry),
                  "registry_count": len(registry), "fingerprints": fps, "not_read": not_read,
                  "python": sys.version.split()[0]}))
'''


def compute(env: dict) -> dict:
    """Run CODE in a fresh interpreter with `env` (its PYTHONPATH names the src/ to read) and return its record."""
    r = subprocess.run([sys.executable, "-B", "-c", CODE], capture_output=True, text=True, env=env, timeout=600)
    if r.returncode != 0:
        raise RuntimeError(f"the fingerprint child failed (rc {r.returncode}): {r.stderr.strip()[-2000:]}")
    return json.loads(r.stdout.strip().splitlines()[-1])


def _git(tree: Path, *args: str) -> str:
    return subprocess.run(["git", "--no-optional-locks", "-C", str(tree), *args], capture_output=True, text=True,
                          check=True).stdout


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--tree", required=True)
    ap.add_argument("--head", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    tree, out = Path(a.tree).resolve(), Path(a.out)
    head = _git(tree, "rev-parse", "HEAD").strip()
    if head != a.head:
        print(f"REFUSED: the tree's HEAD is {head}, not {a.head}; nothing written")
        return 2
    dirty = _git(tree, "status", "--porcelain", "--", "src")
    if dirty.strip():
        print(f"REFUSED: the tree's src/ is not clean ({len(dirty.splitlines())} entries); nothing written")
        return 2
    if out.exists():
        print(f"REFUSED: {out} exists; a record is never overwritten; nothing written")
        return 2
    rec = compute({**os.environ, "PYTHONPATH": str(tree / "src"), "PYTHONDONTWRITEBYTECODE": "1"})
    rec = {"made_at": head, "maker": "tests/fixtures/make_r1c_emitter_fingerprints.py", **rec}
    out.write_text(json.dumps(rec, indent=1, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"wrote {out}: {len(rec['fingerprints'])} classes, registry {rec['registry_count']}, "
          f"not read {len(rec['not_read'])}, python {rec['python']}, made at {head}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
