"""The emitter-kernel-2 job's own helpers (EK2 item; bb's h-1: one home for them, so tests/c7_census.py is imported and
never edited for an EK2 row, and an edit here starts only the EK2 job). No Lean is run by importing this module.

- base_problems / write_base / BASE_HEAD: the job's base row, the census's SOS pair built again in this job (Q-E2):
  the same texts as the census (held by md5 against the L1 record in the test file), judged by the census's rules.
- ek2_out(): the folder the job's tables and raw outputs go to: $EK2_OUT, else a temp dir, never the checkout. The
  one read of EK2_OUT; nothing here reads the census's own folder or the run labels.
- pinned_builder(): one Lean build per call in the pinned env, the census's call (bb t-1, for the rows that follow).
"""
from __future__ import annotations

import os
import tempfile
import time
from pathlib import Path

import c7_census as C

BASE_HEAD = "row\temitter\tkind\ttext_md5\toutcome\tclaim\twall_s"


def base_problems(true_outcome: str, forged_outcome: str, at_claim) -> list[str]:
    """The pair rule on the base row: the true twin BUILT; the forged twin NOT BUILT, at its claim. [] passes."""
    out = []
    if true_outcome != "BUILT":
        out.append(f"the true twin {true_outcome}")
    if forged_outcome == "BUILT":
        out.append("VOID: the forged twin BUILT")
    elif not at_claim:
        out.append("VOID: the forged twin fails NOT at its claim")
    return out


def write_base(out: Path, rows: list[dict]) -> Path:
    """out/base_readings.tsv: BASE_HEAD, then one line per row (its BASE_HEAD fields), in order."""
    p = Path(out) / "base_readings.tsv"
    cols = BASE_HEAD.split("\t")
    p.write_text("\n".join([BASE_HEAD, *("\t".join(str(r[c]) for c in cols) for r in rows)]) + "\n", encoding="utf-8")
    return p


def ek2_out() -> Path:
    """$EK2_OUT when set, else a fresh temp dir (never inside the checkout)."""
    v = os.environ.get("EK2_OUT")
    out = Path(v) if v else Path(tempfile.mkdtemp(prefix="ek2-out-"))
    out.mkdir(parents=True, exist_ok=True)
    return out


def pinned_builder(lean_env: str, out: Path, *, cap_s: int = 900):
    """build(text, module, against=None) -> (outcome, first_error, raw, wall_s), one Lean process per call in the
    pinned env: the census's build_module call (its wrapper, its cap). Each module gets a fresh work dir, kept in
    build.wds; `against` adds that earlier module's build folder to the search path. Each raw output goes to
    out/raw/<module>.out as "exit <rc>" then the output. BUILT iff the build succeeded with no first error."""
    from telperion.checks import lean_replay
    from telperion.checks.build import build_module
    pinned = lean_replay.pinned_env(lean_env)
    (Path(out) / "raw").mkdir(parents=True, exist_ok=True)
    wds: dict = {}

    def build(text: str, module: str, against: str | None = None):
        wd = Path(tempfile.mkdtemp(prefix=f"ek2_{module}_"))
        wds[module] = wd
        search = list(pinned.entries) + ([str(wds[against] / "build")] if against else [])
        t0 = time.time()
        res = build_module(text, module, workdir=wd, search=search, prefix=lean_replay.default_wrapper(),
                           lean=pinned.lean, timeout=cap_s)
        wall = round(time.time() - t0, 2)
        raw = res.output or ""
        (Path(out) / "raw" / f"{module}.out").write_text(f"exit {res.rc}\n{raw}", encoding="utf-8")
        fe = C.first_error(raw)
        return ("BUILT" if res.ok and not fe else "NOT BUILT"), fe, raw, wall

    build.wds = wds
    build.out = Path(out)
    return build
