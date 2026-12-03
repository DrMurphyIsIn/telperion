"""CI fix sheet v0.2 F-2 (bb C-2): the memory-abort control. LOCAL ONLY: never in a CI shard (it can exhaust a hosted
runner), and it runs only inside an OKed Lean block that sets TELPERION_MEMORY_CONTROL=1 (besides --lean-block and
TELPERION_LEAN_ENV), so a plain `--lean-block` run of the whole suite does not start it.

The blow-up is planted AFTER the import: the timeout control's statement `TpRed.slowv` (tests/test_negation_probe.py),
whose reducing check whnf's `slow 40 0` (about 2^40 closed terms), at the full per-check budget. On the hosted runner
that check hit Lean's --memory bound first (run 46967517648: `lean::memory_exception`, lean exited -6). The control
asserts what the sheet registers: verdict ERROR with "lean exited" in the detail, from a process ended by a signal
(rc < 0, or 128 + N through a wrapper such as leanlock.sh, which ends `"$@"; exit $?`), never PROBE_ONLY, VACUOUS,
REFUTED or WITNESSED, within a wall-clock timeout. Whether the abort happens on macOS at the default bound is what the
block measures; MEMORY_CONTROL_MB is its placeholder.
"""
import os
import re
import sys
from pathlib import Path

import pytest

from telperion.checks import lean_replay
from telperion.checks.negation_probe import ProbeSpec, run_probe

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_env import session_trusted_manifest  # noqa: E402
from test_negation_probe import C2R_DEFS, PAD, _build_module, _remove_module  # noqa: E402

LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
# PLACEHOLDER: the --memory bound (MB) the control runs under. The product default until the local Lean block
# measures whether it trips on this machine; a different value is registered by the lead and bb before it is used.
MEMORY_CONTROL_MB: int | None = lean_replay.DEFAULT_MEMORY_MB
# The replay's wall-clock bound (seconds) for the control; run_probe reports a run that does not finish as ERROR
# ("did not finish"), which the control does NOT accept.
MEMORY_CONTROL_TIMEOUT = 1800

# A process ended by signal N: `lean exited -N`, or `lean exited 128+N` through a shell wrapper.
_SIGNAL_EXIT = re.compile(r"lean exited (-[1-9][0-9]?|1(29|[3-8][0-9]|9[0-2]))\b")


def test_signal_exit_pattern():
    for rc in (-6, -9, 134, 137):
        assert _SIGNAL_EXIT.search(f"probe did not run: lean exited {rc}: 'x'"), rc
    for rc in (0, 1, 2, 127, 128, 193, 255, -0):
        assert not _SIGNAL_EXIT.search(f"probe did not run: lean exited {rc}: 'x'"), rc


@pytest.mark.lean
@pytest.mark.skipif(not (LEAN_ENV and os.environ.get("TELPERION_MEMORY_CONTROL") == "1"),
                    reason="the memory-abort control runs only in an OKed local Lean block (TELPERION_MEMORY_CONTROL=1)")
def test_lean_memory_abort_is_error_never_a_verdict():                    # MUST-FAIL control (F-2)
    session_trusted_manifest(LEAN_ENV)
    built = _build_module(Path(LEAN_ENV), C2R_DEFS)
    try:
        r = run_probe(ProbeSpec(built.name, "TpRed.slowv", PAD), untrusted_paths=[built.lib],
                      memory_mb=MEMORY_CONTROL_MB, timeout=MEMORY_CONTROL_TIMEOUT)
    finally:
        _remove_module(built)
    print(f"F-2 memory control (memory_mb={MEMORY_CONTROL_MB}): {r.verdict} -- {r.detail}")
    assert r.verdict not in ("PROBE_ONLY", "VACUOUS", "REFUTED", "WITNESSED"), r.detail
    assert r.verdict == "ERROR" and "lean exited" in r.detail, r.detail
    assert _SIGNAL_EXIT.search(r.detail), r.detail
