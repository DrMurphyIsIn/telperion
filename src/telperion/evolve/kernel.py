from __future__ import annotations

import contextlib
import io

from .. import DirectPolyaEmitter, LeanProfile, ValidationReport, certify, emit
from .. import lean_lint
from ..confine import InputKind
from ..verify import verify_lean


def kernel_check_family(family, lean_project: str, namespace=("ProbeEvolve",)):
    """Certify a family, emit via DirectPolyaEmitter, check the text with Lean, return green status.

    B-2c1 (P15): the text is Telperion's own, rendered whole by the emitter from a certified family (the family is
    the proposal, the text is not). It goes through lean_lint.gated_text first (a refusal raises LeanLintError, fail
    closed), then to verify_lean(..., input_kind=InputKind.OWN) with env_dir=lean_project, which writes the text in a
    private temp dir, never into lean_project.

    Args:
        family: InequalityFamily to check.
        lean_project: Path to Lean project with prebuilt Mathlib.
        namespace: Tuple of namespace names for the emitted Lean.

    Returns:
        Tuple (green: bool, artifacts: dict with 'lean' and 'stderr' keys).
        green is the VerifyResult's okay (no Lean error and exit 0); "stderr" is its raw output's first 400
        characters (Lean's stdout and stderr together).
    """
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        cert = certify(family)
        res = emit(cert, LeanProfile(namespace=tuple(namespace)),
                   [DirectPolyaEmitter()], ValidationReport(checks=(("spot", True),)))
    src = next(iter(res.files.values()))
    lean_lint.gated_text(src)                         # B-2c1: the writer gate first; a refusal propagates
    r = verify_lean(src, env_dir=lean_project, input_kind=InputKind.OWN)
    return r.okay, {"lean": src, "stderr": r.raw[:400]}
