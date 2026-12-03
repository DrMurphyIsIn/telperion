"""Build one Lean module from text with the pinned `lean` (K-0b C8; moved here from kernel/build.py by K-0b C11, bb P-1,
so that checks/fingerprint (L1) calls it without importing L2; kernel/build.py re-exports it).

`build_module` is checks/fingerprint._compile_body generalized: the same command, byte for byte (an optional wrapper
`prefix`, then `env LEAN_PATH=<search> <lean> [--memory=<n>] -R <workdir>/src -o <workdir>/build/<module>.olean
<workdir>/src/<module>.lean`), the same environment with every `LEAN*` variable scrubbed, NO lake (so no fetch path),
and process-group reaping through checks/lean_run. It returns a BuildResult instead of raising, so the kernel pipeline
can map a failed build to its own verdict; fingerprint._compile_body keeps its ValueErrors on top of it."""
from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Sequence

from .lean_run import run_lean


@dataclass(frozen=True)
class BuildResult:
    ok: bool          # exit 0 and the olean written
    rc: int
    olean: Path
    output: str


def build_module(text: str, module: str, *, workdir: Path, search: Sequence[str], prefix: Sequence[str], lean: str,
                 timeout: int, memory_mb: int | None = None, runner: Callable | None = None) -> BuildResult:
    """Compile `text` as `module` into `workdir/build` (sources in `workdir/src`, both created here) with the pinned
    `lean` and LEAN_PATH = `search`; no lake. OSError and subprocess.TimeoutExpired from the run propagate.
    `runner` (default checks/lean_run.run_lean) is the process runner; a caller passes its own module's name for it so
    that its existing seam (e.g. tests patching fingerprint.run_lean) still governs the build."""
    (workdir / "src").mkdir()
    (workdir / "build").mkdir()
    src = workdir / "src" / f"{module}.lean"
    src.write_text(text, encoding="utf-8")
    olean = workdir / "build" / f"{module}.olean"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    mem = [f"--memory={int(memory_mb)}"] if memory_mb else []
    rc, out = (runner or run_lean)([*prefix, "env", f"LEAN_PATH={os.pathsep.join(search)}", lean, *mem, "-R",
                        str(workdir / "src"), "-o", str(olean), str(src)], workdir, timeout, env=env)
    return BuildResult(ok=rc == 0 and olean.is_file(), rc=rc, olean=olean, output=out)
