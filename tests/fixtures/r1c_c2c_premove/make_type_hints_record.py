"""R1C C-2c (bb's c2c-1): records typing.get_type_hints of the four dataclasses C-2c moves, ON THE PRE-MOVE TREE.

Run once at C-9's tip 0fb53118 (src unchanged; the maker refuses otherwise), from the worktree root:

    python -I -B tests/fixtures/r1c_c2c_premove/make_type_hints_record.py

It imports telperion.certify (the pre-move home), renders each class's hints by tests/r1c_c2c_hints.py, and writes
tests/fixtures/r1c_c2c_premove/type_hints_at_0fb53118.json, sorted, one indent. The test pins the file's md5.
Retaken at this base by bb's ruling on the retake list (e889bd47); the b35a1155 record is superseded."""
from __future__ import annotations

import hashlib
import importlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MADE_AT = "0fb531188e6907b032845f5146dfa15755017190"
OUT = Path(__file__).resolve().parent / "type_hints_at_0fb53118.json"


def main() -> int:
    head = subprocess.run(["git", "--no-optional-locks", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True,
                          text=True).stdout.strip()
    dirty = subprocess.run(["git", "--no-optional-locks", "-C", str(ROOT), "status", "--porcelain", "--", "src"],
                           capture_output=True, text=True).stdout.strip()
    if head != MADE_AT or dirty or (ROOT / "src" / "telperion" / "certificates.py").exists():
        print(f"refused: the record is taken at {MADE_AT} with src unchanged", file=sys.stderr)
        return 2
    if OUT.exists():
        print("refused: the record exists (taken once)", file=sys.stderr)
        return 2
    sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
    import r1c_c2c_hints as H
    cert = importlib.import_module("telperion.certify")
    rec = {"made_at": MADE_AT, "from": "telperion.certify",
           "hints": {name: H.hints(getattr(cert, name)) for name in H.DATACLASSES}}
    OUT.write_text(json.dumps(rec, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {OUT.name}: md5 {hashlib.md5(OUT.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
