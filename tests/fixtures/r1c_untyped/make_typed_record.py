"""R1C untyped statements (t-3, t-2): records, ON THE BASE TREE, every sample's statements (tests/r1c_untyped_samples.py)
and which of them the closed rule flags as typed by nothing.

Run once at C-2c's tip 6bf69b75 (src unchanged; the maker refuses otherwise), from the worktree root:

    python -I -B tests/fixtures/r1c_untyped/make_typed_record.py

It imports the package (the samples are rendered by the emitters) and writes
tests/fixtures/r1c_untyped/statements_at_6bf69b75.json, sorted, one indent. The row file pins its md5. t-3: a
statement recorded as typed stays byte-equal; t-2: a statement recorded as untyped gains its emitter's type."""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MADE_AT = "6bf69b7524a3ae9b52efdf644d24b4ab7bb8653f"
OUT = Path(__file__).resolve().parent / "statements_at_6bf69b75.json"


def main() -> int:
    head = subprocess.run(["git", "--no-optional-locks", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True,
                          text=True).stdout.strip()
    dirty = subprocess.run(["git", "--no-optional-locks", "-C", str(ROOT), "status", "--porcelain", "--", "src"],
                           capture_output=True, text=True).stdout.strip()
    if head != MADE_AT or dirty:
        print(f"refused: the record is taken at {MADE_AT} with src unchanged", file=sys.stderr)
        return 2
    if OUT.exists():
        print("refused: the record exists (taken once)", file=sys.stderr)
        return 2
    sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
    import r1c_untyped_samples as S
    rec = {"made_at": MADE_AT, "statements": {}}
    for emitter, text in S.all_samples().items():
        rec["statements"][emitter] = [
            {"name": name, "statement": st, "untyped": any(S.numeral_only(a) for a in S.atoms(st))}
            for name, st in S.statements(text)]
    with open(OUT, "x", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, sort_keys=True, indent=1, ensure_ascii=False) + "\n")
    print(f"wrote {OUT.name}: md5 {hashlib.md5(OUT.read_bytes()).hexdigest()}; emitters {len(rec['statements'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
