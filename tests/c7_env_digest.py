"""Round One C-7 (bb R-301 c-1, R-307 k-1): the pinned environment's path-free CONTENT digest.

The trusted manifest's file md5 cannot be equal on two machines: it holds absolute paths (its `lean`, its `prefixes`,
and its `files`, keyed by path). This digest is made by one fixed rule, the same in the workflow and on the machine
that built the local pinned env, so that the two can be compared:

1. Of the manifest's `files`, keep those under the env's own `.lake/packages/`. Key each by its path RELATIVE to the
   env folder (`.lake/packages/mathlib/...`) and keep the manifest's hash for it unchanged.
2. Leave out the toolchain's own files (the `lean` binary, its `lib/lean`). Those are built per platform, so their
   bytes differ between macOS and Linux by nature. The toolchain enters by its string instead (the manifest's
   `toolchain`, e.g. `leanprover/lean4:v4.35.0`).
3. The digest is the md5 of these lines, joined by "\\n":
   - `toolchain <string>`;
   - `mathlib <rev from the env's lake-manifest.json>`;
   - `lake-manifest <md5 of the env's lake-manifest.json>`;
   - then, sorted, one line per kept file: `<relative path> <hash>`.

Usage: python tests/c7_env_digest.py ENV_DIR MANIFEST [EXPECTED [LEAN_COMMIT]]. It prints one line:
`C-7 ENV toolchain ... | mathlib rev ... | lake-manifest md5 ... | env files N (toolchain files left out M) |
content digest D | manifest file md5 F (information only)`. With EXPECTED, it exits 1 unless D equals it.
bb R-312 (2): the toolchain's files are left out of D, so with LEAN_COMMIT it also runs the manifest's own `lean`
with `--version` (one call, nothing built), prints `C-7 LEAN <its line>`, and exits 1 unless the line is
"Lean (version <the toolchain's version>, <platform>, commit LEAN_COMMIT, Release)"; the platform differs by nature.
Without LEAN_COMMIT nothing is run: it reads two JSON files and the manifest's recorded hashes.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path


def digest(env_dir: Path, manifest: Path) -> dict:
    """The rule above. Returns the printed fields."""
    env = Path(os.path.realpath(env_dir))
    m = json.loads(manifest.read_text(encoding="utf-8"))
    lm_path = env / "lake-manifest.json"
    lm = json.loads(lm_path.read_text(encoding="utf-8"))
    rev = next((p.get("rev") for p in lm.get("packages", []) if p.get("name") == "mathlib"), None)
    pk = str(env / ".lake" / "packages") + os.sep
    kept, left = [], 0
    for path, h in m["files"].items():
        real = os.path.realpath(path)
        if real.startswith(pk):
            kept.append(f"{os.path.relpath(real, env)} {h}")
        else:
            left += 1
    lines = [f"toolchain {m['toolchain']}", f"mathlib {rev}",
             f"lake-manifest {hashlib.md5(lm_path.read_bytes()).hexdigest()}", *sorted(kept)]
    return {"toolchain": m["toolchain"], "mathlib": rev, "lake_manifest": hashlib.md5(lm_path.read_bytes()).hexdigest(),
            "kept": len(kept), "left": left, "digest": hashlib.md5("\n".join(lines).encode("utf-8")).hexdigest(),
            "manifest_md5": hashlib.md5(manifest.read_bytes()).hexdigest()}


def line(d: dict) -> str:
    return (f"C-7 ENV toolchain {d['toolchain']} | mathlib rev {d['mathlib']} | lake-manifest md5 {d['lake_manifest']} "
            f"| env files {d['kept']} (toolchain files left out {d['left']}) | content digest {d['digest']} | "
            f"manifest file md5 {d['manifest_md5']} (information only)")


def lean_version(manifest: Path) -> str:
    """R-312 (2): the first line of the manifest's own `lean --version`."""
    lean = json.loads(manifest.read_text(encoding="utf-8"))["lean"]
    p = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=120)
    return (p.stdout.strip().splitlines() or [""])[0]


def version_ok(version_line: str, toolchain: str, commit: str) -> bool:
    """The line names the toolchain's version and exactly `commit`."""
    v = toolchain.rsplit(":v", 1)[-1]
    return re.fullmatch(rf"Lean \(version {re.escape(v)}, [^,]+, commit {re.escape(commit)}, Release\)",
                        version_line) is not None


def main(argv) -> int:
    if len(argv) not in (3, 4, 5):
        print(__doc__.split("\n\n")[0])
        return 2
    d = digest(Path(argv[1]), Path(argv[2]))
    print(line(d), flush=True)
    rc = 0
    if len(argv) >= 4 and d["digest"] != argv[3]:
        print(f"C-7 ENV STOP: the content digest {d['digest']} is not the pinned env's {argv[3]}", flush=True)
        rc = 1
    if len(argv) == 5:
        v = lean_version(Path(argv[2]))
        print(f"C-7 LEAN {v}", flush=True)
        if not version_ok(v, d["toolchain"], argv[4]):
            print(f"C-7 LEAN STOP: not version {d['toolchain']} at commit {argv[4]}", flush=True)
            rc = 1
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
