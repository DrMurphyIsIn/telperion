"""Round One C-10 (O13; bb R-708 Q-A, Q-C): the dev loop on real Lean, in the emitter-kernel job's pinned env, LAST.

The workflow .github/workflows/emitter-kernel.yml runs this file after the two C-7 files, with TELPERION_LEAN_ENV
set to the pinned env (R-301 as it stands: the env digest step before the tests, each text's md5 beside its outcome
on a `C-10 TEXT` line in pytest.out, and the raw outputs uploaded).

- V-1: verify_lean on a true one-line theorem is okay, with its axioms checked and clean.
- V-2: the false twin is not okay, with at least one error.
- V-3: measure_heartbeats returns a number (bb Q-1).
- V-4 (c10-1's listing, bb Q-4, Q-C): a pass-through spy on subprocess.run lists the env's root at each of the three
  calls (V-1 to V-3's texts again). A walk of the WHOLE env as (path, size, mtime_ns) is taken before and after each
  call, and each walk's wall time is printed. The row asserts that no `tmp*.lean` stood at the root during a call, and
  that every walk equals the one before it. A walk over 60 s fails the row: bb's Q-C makes that a STOP and a read,
  never a reason to narrow the walk.
- V-0, no Lean: the spy and the walk see a file planted at a fake env's root, and a size change below it.

Without TELPERION_LEAN_ENV (and under tests/conftest.py's no-lake guard) the lean-marked rows skip. V-0 always runs.
"""
from __future__ import annotations

import hashlib
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest
from telperion.confine import InputKind  # B-2a: the kind of each call's text (RED v0.4 section 3)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
needs_env = pytest.mark.skipif(not LEAN_ENV, reason="TELPERION_LEAN_ENV not set (built Mathlib project)")
WALK_LIMIT_S = 60.0
TRUE_TEXT = "import Mathlib\ntheorem c10_true : (1:Real) = 1 := by norm_num\n"
FALSE_TEXT = "import Mathlib\ntheorem c10_false : (1:Real) = 2 := by norm_num\n"
HEART_TEXT = "theorem c10_heart : (2:Real) + 2 = 4 := by norm_num\n"


def _md5(text: str) -> str:
    return hashlib.md5(text.encode("utf-8")).hexdigest()


def _line(text: str, outcome: str) -> None:
    print(f"C-10 TEXT {_md5(text)} | {outcome}", flush=True)


def walk(root: Path) -> tuple[dict, float]:
    """The whole tree under `root` as {relative path: (size, mtime_ns)} (lstat; links not followed), and the seconds
    the walk took."""
    t0 = time.monotonic()
    out = {}
    for d, _dirs, files in os.walk(root):
        for name in files:
            p = os.path.join(d, name)
            st = os.lstat(p)
            out[os.path.relpath(p, root)] = (st.st_size, st.st_mtime_ns)
    return out, time.monotonic() - t0


def diff(a: dict, b: dict) -> list[str]:
    return sorted([f"gone {k}" for k in a.keys() - b.keys()] + [f"new {k}" for k in b.keys() - a.keys()]
                  + [f"changed {k}" for k in a.keys() & b.keys() if a[k] != b[k]])


class Spy:
    """Pass-through: list `root` at each call, then run the real subprocess.run."""

    def __init__(self, root: Path, real):
        self.root, self.real, self.seen = Path(root), real, []

    def __call__(self, cmd, **kwargs):
        self.seen.append(sorted(n for n in os.listdir(self.root) if n.startswith("tmp") and n.endswith(".lean")))
        return self.real(cmd, **kwargs)


def test_V0_control_the_spy_and_the_walk_see_a_planted_root_file(tmp_path):
    root = tmp_path / "env"
    (root / ".lake").mkdir(parents=True)
    (root / ".lake" / "x").write_text("a")
    before, s = walk(root)
    planted = root / "tmpabc.lean"
    planted.write_text("x")
    spy = Spy(root, lambda cmd, **k: subprocess.CompletedProcess(cmd, 0, "", ""))
    spy(["true"])
    (root / ".lake" / "x").write_text("bb")
    after, _ = walk(root)
    assert spy.seen == [["tmpabc.lean"]]
    assert diff(before, after) == ["changed .lake/x", "new tmpabc.lean"]
    assert s < WALK_LIMIT_S


@pytest.mark.lean
@needs_env
def test_V1_verify_lean_true_text_is_okay_and_clean():
    from telperion.verify import verify_lean
    r = verify_lean(TRUE_TEXT, env_dir=LEAN_ENV, decls=["c10_true"], input_kind=InputKind.OWN)
    _line(TRUE_TEXT + "#print axioms c10_true\n", r.summary())
    assert r.okay and r.axioms_checked and r.axioms_clean, r.summary() + "\n" + r.raw


@pytest.mark.lean
@needs_env
def test_V2_verify_lean_false_twin_is_not_okay():
    from telperion.verify import verify_lean
    r = verify_lean(FALSE_TEXT, env_dir=LEAN_ENV, decls=["c10_false"], input_kind=InputKind.OWN)
    _line(FALSE_TEXT + "#print axioms c10_false\n", r.summary())
    assert r.okay is False and len(r.errors) >= 1, r.summary() + "\n" + r.raw


@pytest.mark.lean
@needs_env
def test_V3_measure_heartbeats_returns_a_number():
    from telperion.cert_meta import measure_heartbeats
    n = measure_heartbeats(HEART_TEXT, env_dir=LEAN_ENV, name="c10_heart", input_kind=InputKind.OWN)
    _line("import Mathlib\n#count_heartbeats in\n" + HEART_TEXT, f"heartbeats {n}")
    assert isinstance(n, int) and n > 0, n


@pytest.mark.lean
@needs_env
def test_V4_no_file_under_the_env_during_or_after_each_call():
    from telperion import cert_meta, verify
    assert verify.subprocess is cert_meta.subprocess is subprocess          # one module: one spy covers both
    root = Path(LEAN_ENV)
    calls = (("verify_lean true", lambda: verify.verify_lean(TRUE_TEXT, env_dir=root, decls=["c10_true"],
                                                                input_kind=InputKind.OWN)),
             ("verify_lean false", lambda: verify.verify_lean(FALSE_TEXT, env_dir=root, decls=["c10_false"],
                                                                 input_kind=InputKind.OWN)),
             ("measure_heartbeats", lambda: cert_meta.measure_heartbeats(HEART_TEXT, env_dir=root, name="c10_heart",
                                                                        input_kind=InputKind.OWN)))
    prev, s = walk(root)
    print(f"C-10 WALK before: {len(prev)} files in {s:.2f} s", flush=True)
    walks, found, changed = [s], [], []
    real = subprocess.run
    for what, call in calls:
        spy = Spy(root, real)
        subprocess.run = spy
        try:
            call()
        finally:
            subprocess.run = real
        seen = spy.seen
        assert seen, f"{what}: no subprocess call was seen"
        now, s = walk(root)
        walks.append(s)
        d = diff(prev, now)
        print(f"C-10 WALK after {what}: {len(now)} files in {s:.2f} s; root tmp*.lean at the call: {seen}; "
              f"differences: {d[:20]}", flush=True)
        found += [(what, x) for x in seen if x]
        changed += [(what, x) for x in d]
        prev = now
    assert max(walks) < WALK_LIMIT_S, walks
    assert found == [] and changed == [], (found, changed)
