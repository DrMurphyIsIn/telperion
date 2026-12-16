"""R1C C-2 (O6), bb's c2-1: the BEFORE leg, run as ONE fresh subprocess by tests/test_r1c_o6_routing.py.

Not a test file: nothing here is collected. Usage (the test builds this command line):

    python -I -B tests/r1c_o6_before_leg.py OUT.json PROVE_COPY TACTIC_COPY [ROW_ID ...]

Before `import telperion`, a meta-path finder maps `telperion.prove` and `telperion.tactic` to the two given files
(the md5-pinned pre-move copies, or a planted scratch copy for the control), so every import of either, at any depth,
gets the copy: telperion/__init__ (:667, :681), tactic's own `from .prove import prove_goal`, cli's and the MCP
tools' lazy imports. Then r1c_o6_corpus.run_all() runs every row (or only the named ones) and OUT.json gets the
results, the timings, and a report of the modules that ran: each one's __file__ and md5, and telperion's __file__.
-I: no PYTHON* variables and no user site; this script puts the worktree's src and tests first on sys.path. -B: no
bytecode is written beside the copies."""
from __future__ import annotations

import hashlib
import importlib.abc
import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class PreMoveFinder(importlib.abc.MetaPathFinder):
    """Maps exact module names to files; every other name falls through to the normal finders."""

    def __init__(self, mapping: dict[str, Path]):
        self.mapping = {k: Path(v) for k, v in mapping.items()}

    def find_spec(self, fullname, path=None, target=None):
        p = self.mapping.get(fullname)
        return None if p is None else importlib.util.spec_from_file_location(fullname, p)


def main(argv) -> int:
    out, prove_copy, tactic_copy, *only = argv[1:]
    sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
    assert "telperion" not in sys.modules
    sys.meta_path.insert(0, PreMoveFinder({"telperion.prove": prove_copy, "telperion.tactic": tactic_copy}))
    import telperion  # noqa: F401  (after the finder: its own imports of prove and tactic get the copies)
    import r1c_o6_corpus
    res = r1c_o6_corpus.run_all(parts=("api", "cli", "kernel", "discharge", "gate"),
                                only=set(only) if only else None, leg="before",
                                ma=False)   # bb's Q-A: the M-A 65 rows' BEFORE leg is the recorded golden
    mods = {}
    for name in ("telperion.prove", "telperion.tactic"):
        f = Path(sys.modules[name].__file__)
        mods[name] = {"file": str(f), "md5": hashlib.md5(f.read_bytes()).hexdigest()}
    res["modules"] = mods
    res["telperion_file"] = str(Path(sys.modules["telperion"].__file__))
    Path(out).write_text(json.dumps(res), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
