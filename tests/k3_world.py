"""K-3 K3-5b: VacuityWorld, the K2-8 fakes (test_k2_pipeline_prove.World) for a --kernel run WITH the vacuity stage
(K3-5b note v0.2 section 2; bb: x4 reaches 14r through the real door with the real vacuity function).

Its plan is the real five-section plan (AUDIT, TIE, FP, S3, TELE); its replay answers the composite with K-2's
AUDIT, TIE and FP output plus an S3 and a TELE slice for TpK_<r>.main in K3-3's registered shape for a one-symbol R2
goal, and answers the witnessed S3 replay with the same S3 lines plus a checked witness, at the composite's
digests. These are hand-written fakes in the registered shape: they show the Python path, not Lean's output (bb s-2;
the block measures the real lines). Not a test file: nothing here is collected. The K3-7 runner's dry run reuses
these builders (bb s-2: one fake, not two)."""
from __future__ import annotations

import re

from telperion.checks.lean_replay import ReplayResult
from telperion.kernel import pipeline as P
from telperion.kernel import prove_plan

from test_k2_pipeline_prove import ANONCE, FNONCE, World, composite_output

TAG = "TR" + "0" * 32
S3_LINES = ("PREMISES 1", "FALSE FAILED linarith failed", "NEGATION NO_TESTABLE", "ELAB PASS", "TRIV NONE",
            "HEAD OK LE.le", "V8 PASS", "V5 DONE empty= unknown= skipped=")
WITNESS_LINES = ("WITNESS PROVED axioms=[propext]", "REDUCED PROVED axioms=[propext]", "ALLOW OK")


def tele_lines(rand: str, false: str = "FAILED") -> list[str]:
    main = f"TpK_{rand}.main"
    return [f"TELE COUNTS {main} 1 0 1 2", f"TELE FALSE {main} {false}", f"TELE TRIV {main} NONE",
            f"TELE V5 {main} DONE self= hyp= unknown= skipped=", f"TELE INNER {main} 0 0 0 0 NONE"]   # G7-2


def _replay(rows: list[str], like: ReplayResult) -> ReplayResult:
    output = "\n".join(rows) + "\n"
    tagged = [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", output)][1:-1]
    r = ReplayResult("OK", "x", tagged, output, list(like.axioms), [], like.olean_sha256, like.olean_closure,
                     like.trusted_env_sha256)
    r.tag = TAG
    return r


def composite_output_k3(rand: str, tele_false: str = "FAILED", s3_raised: str | None = None) -> ReplayResult:
    """K-2's composite (AUDIT 0, TIE 1, FP 2) with an S3 slice (3) and a TELE slice (4) before its DONE. K3-6:
    `tele_false` "PROVED CLEAN" makes V3FULL VACUOUS."""
    base = composite_output(rand)
    rows = base.output.rstrip("\n").split("\n")
    assert rows[-1] == f"{TAG}-DONE"
    raised = [f"{TAG}-SEC S3 3 RAISED {s3_raised}"] if s3_raised else []          # K3-6b: row 13v
    extra = [f"{TAG}-SEC S3 3 BEGIN", *[f"{TAG}-{ln}" for ln in S3_LINES], *raised, f"{TAG}-SEC S3 3 END",
             f"{TAG}-SEC TELE 4 BEGIN", *[f"{TAG}-{ln}" for ln in tele_lines(rand, tele_false)],
             f"{TAG}-SEC TELE 4 END"]
    return _replay(rows[:-1] + extra + [rows[-1]], base)


def witnessed_output(rand: str, witness_line: str = WITNESS_LINES[0]) -> ReplayResult:
    """The stand-alone witnessed S3 run: the same S3 lines plus a checked witness, at the composite's digests. K3-6:
    `witness_line` "WITNESS TIMEOUT x" makes V4 PROBE_ONLY (an OPEN label)."""
    base = composite_output(rand)
    rows = [f"{TAG}-REPLAY OK modules=[] constants=9 declared=[] axioms=[propext]",
            *[f"{TAG}-{ln}" for ln in (*S3_LINES, witness_line, *WITNESS_LINES[1:])], f"{TAG}-DONE"]
    return _replay(rows, base)


class VacuityWorld(World):
    """World with the vacuity plan and a replay that answers by callback (composite or witnessed)."""

    def __init__(self, monkeypatch, tmp_path, *, tele_false: str = "FAILED", witness_line: str = WITNESS_LINES[0],
                 s3_raised: str | None = None):
        super().__init__(monkeypatch, tmp_path)
        self.tele_false, self.witness_line, self.s3_raised = tele_false, witness_line, s3_raised
        monkeypatch.setattr(P, "prove_sections", lambda rand, vacuity=False: prove_plan.prove_sections(
            rand, audit_nonce=ANONCE, fp_nonce=FNONCE, vacuity=vacuity))

    def replay(self, targets, callback_src, **kw):
        self.log.append("replay")
        self.replays.append({"targets": list(targets), "src": callback_src, **kw})
        rand = re.fullmatch(r"TpK_([0-9a-f]{16})_Stmt", targets[0]).group(1)
        if "TelperionK.runSection" in callback_src:
            return composite_output_k3(rand, self.tele_false, self.s3_raised)
        return witnessed_output(rand, self.witness_line)
