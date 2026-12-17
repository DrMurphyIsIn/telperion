"""R1C C-2 (O6), bb's Q-A (WORD R1C-A9): records the M-A corpus's 65 rows' BEFORE leg as a golden.

Run once, at main ee7b0873 (before any src change), from the worktree root, as a fresh process:

    python -I -B tests/fixtures/r1c_o6_premove/make_ma_golden.py

It installs tests/r1c_o6_before_leg.py's meta-path finder onto the md5-pinned pre-move copies of prove.py and
tactic.py BEFORE `import telperion`, exactly as the before leg does, runs r1c_o6_corpus's API rows for the 65 ids
`ma:01`..`ma:65`, and writes tests/fixtures/r1c_o6_premove/ma_golden_at_ee7b0873.json: {"made_at", "keys": {<key>:
{"python", "sympy", "cvxpy", "rows": {id: {"result", "events", "facts"}}}}}, sorted, one indent. A key already in the
file is refused (a golden is recorded once); another key is added beside it. The key is r1c_o6_corpus.env_key():
Python major.minor and sympy's version. The test pins the file's md5."""
from __future__ import annotations

import hashlib
import importlib.metadata
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MADE_AT = "ee7b087379f4b947e3ffb350ad7dc32652c7becf"


def main() -> int:
    sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
    head = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain", "--", "src"], capture_output=True,
                           text=True).stdout.strip()
    if head != MADE_AT or dirty:
        print(f"refused: the golden is recorded at {MADE_AT} with src unchanged (HEAD {head}, src changes: "
              f"{bool(dirty)})", file=sys.stderr)
        return 2
    from r1c_o6_before_leg import PreMoveFinder
    import r1c_o6_corpus as C
    for mod, p in C.PREMOVE.items():
        if hashlib.md5(p.read_bytes()).hexdigest() != C.PREMOVE_MD5[mod]:
            print(f"refused: {p.name} is not the pinned copy", file=sys.stderr)
            return 2
    assert "telperion" not in sys.modules
    sys.meta_path.insert(0, PreMoveFinder(C.PREMOVE))
    import telperion  # noqa: F401
    ids = {rid for rid, _g, _s in C.ma_rows()}
    rows = C._api(only=ids)
    for mod, p in C.PREMOVE.items():
        assert Path(sys.modules[mod].__file__) == p, (mod, sys.modules[mod].__file__)
    key = C.env_key()
    doc = json.loads(C.MA_GOLDEN.read_text(encoding="utf-8")) if C.MA_GOLDEN.exists() else {"made_at": MADE_AT,
                                                                                               "keys": {}}
    if key in doc["keys"]:
        print(f"refused: the golden already holds the key {key}", file=sys.stderr)
        return 2
    try:
        cvx = importlib.metadata.version("cvxpy")
    except importlib.metadata.PackageNotFoundError:
        cvx = None
    import sympy
    doc["keys"][key] = {"python": ".".join(map(str, sys.version_info[:3])), "sympy": sympy.__version__, "cvxpy": cvx,
                        "rows": rows}
    C.MA_GOLDEN.write_text(json.dumps(doc, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {C.MA_GOLDEN.name}: key {key}, {len(rows)} rows, md5 {hashlib.md5(C.MA_GOLDEN.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
