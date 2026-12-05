"""The vacuity stage of `prove --kernel`: the battery Row and label v3 for R2's statement (K-3 K3-5; K3_5_SHEET_NOTE
v0.2; bb p-1..p-4, q-1..q-4, w-1..w-3, n-a, n-k).

It sits above the kernel layer (kernel/ may not import vacuity_battery or vacuity_probes, tests/test_layers.py) and is
injected by the --kernel door into kernel.pipeline, which calls it only after the composite passed every row through
13 and 13v, and reads its result as a field (RungFacts.vacuity, a kernel.verdict.VacuityOutcome).

- w-1, n-a: the composite's S3 result is the ONE source for shape, HEAD and every column, with TELE's full columns;
  only V4 is read from the witnessed replay.
- w-2: the witnessed replay must be about the same statement: the pipeline checks its status and digests
  (`witness_problem`); here its non-V4 S3 columns must equal the composite's. Any failure is V4 = ERROR(...), which
  label v3 makes outcome 1 under author R2 (p-1). Never a choice, never a silent PROBE_ONLY.
- w-3, n-k, p-2: under R2 the counts are n/0/n/2n for n = len(stmt.symbols) of the same RenderedStmt; with n = 0
  there is no witness and V4 is NO_WITNESS_V4, only when TELE counted no hypothesis.
- p-4: the Row is battery_row on `theorem main : <prop> := sorry` (never built; q-4: the `sorry` moves no column),
  with V2 and V9 from statement_authors' R2 entry only, and V4 replaced as above."""
from __future__ import annotations

from dataclasses import replace

from . import vacuity_battery as vb
from . import vacuity_probes as vp
from .checks.vacuity_sections import S3Columns
from .kernel import telescope as T
from .kernel.render_ref import r2_witness
from .kernel.verdict import VacuityOutcome
from .statement_authors import STATEMENT_AUTHORS

R2 = STATEMENT_AUTHORS["R2"]
NO_WITNESS_V4 = "N/A(no hypotheses: no symbol, no witness)"
#: w-2: the witnessed replay's columns that must equal the composite's (all but V4)
TIE_COLUMNS = ("F", "V3", "V1elab", "V6", "HEAD", "PREMISES", "V5elab", "V8elab")


def row_text(prop: str) -> str:
    """The text the Row's text columns (V1, V5[text], V8[text]) read: R2's prop as `main`, never built."""
    return f"theorem main : {prop} := sorry\n"


def _bracket(why: str) -> str:
    return why.replace("(", "[").replace(")", "]")


def _error(why: str) -> VacuityOutcome:
    return VacuityOutcome("ERROR", f"ERROR | {why} | {R2.v9}", why)


def _kind(label: str) -> str:
    """The outcome kind of a label v3 text. FULL only for the full label; any text label v3 does not give under R2
    (a refutation shape's label, a CONDITIONAL one, anything unrecognised) is ERROR: fail closed (bb r-1)."""
    if label.startswith("ERROR"):
        return "ERROR"
    if label.startswith("FALSE (refuted)"):
        return "REFUTED"
    if label.startswith("INCONSISTENT"):
        return "INCONSISTENT"
    if label.startswith("VACUOUS"):
        return "VACUOUS"
    if label.startswith("kernel-checked; open"):
        return "OPEN"
    if label.startswith("verified, non-vacuous"):
        return "FULL"
    return "ERROR"


def _v4(n: int, full, s3: S3Columns, shape: str, witness: S3Columns | None, witness_problem: str | None) -> str:
    """V4 for R2's statement (w-1..w-3, p-2)."""
    if n == 0:
        return NO_WITNESS_V4 if full.examined_full == "N/A(no hypotheses)" else \
            "ERROR(no symbol, but TELE counted a hypothesis)"
    if witness_problem is not None:
        return f"ERROR(witnessed replay: {_bracket(witness_problem)})"
    if witness is None:
        return "ERROR(witnessed replay: missing)"
    for col in TIE_COLUMNS:
        a, b = getattr(s3, col), getattr(witness, col)
        if a != b:
            return f"ERROR(witnessed replay: {col} {_bracket(str(a))} vs {_bracket(str(b))})"
    return vb.derive_v4(shape, witness.V4)


def vacuity_outcome(*, theorem: str, stmt, s3, tele, witness=None, witness_problem=None) -> VacuityOutcome:
    """Label v3's outcome for R2's statement `stmt` checked as `theorem` (module docstring)."""
    if not isinstance(s3, S3Columns) or not isinstance(tele, T.TeleResult):
        return _error(f"the composite's S3 or TELE result is missing: S3 {type(s3).__name__}, "
                      f"TELE {type(tele).__name__}")
    n = len(stmt.symbols)
    if tele.status == "COUNTS" and (tele.p, tele.k, tele.n, tele.m) != (n, 0, n, 2 * n):
        return _error(f"R2 counts p/k/n/m {tele.p}/{tele.k}/{tele.n}/{tele.m} differ from {n}/0/{n}/{2 * n}")
    full = T.full_columns(tele, s3)
    examined = T.examined_of(tele, s3)
    row = vp.battery_row("main", s3, row_text(stmt.prop), V2=R2.v2, V9=R2.v9)
    v4 = _v4(n, full, s3, row.shape, witness, witness_problem)
    row = replace(row, V4=v4)
    label = vb.label_v3(vb.LabelV3Input(row=row, examined=examined, full=full, same=T.same_telescope(tele, s3),
                                        head=s3.HEAD, author="R2"))
    kind = _kind(label)
    detail = label
    counterexample = None
    if kind == "ERROR" and not label.startswith("ERROR"):
        detail = f"the vacuity label is not one label v3 gives under R2: {label}"[:1500]
        label = f"ERROR | {detail} | {R2.v9}"
    elif kind == "REFUTED":                             # bb r-2: S3's own note line (seed and counterexample)
        counterexample = next((n for n in s3.notes if n.startswith("plausible found a counterexample")), None)
        detail = (f"the evaluator and the kernel disagree: F={row.F}; "
                  + (counterexample or "no counterexample note was printed"))
    elif kind == "VACUOUS":
        detail = label.split(" | ")[1]
    elif kind == "OPEN":
        detail = label[len("kernel-checked; open: "):].split(" | ")[0]
    columns = {c: getattr(row, c) for c in vb.COLUMNS} | {"V3FULL": full.V3FULL, "V3FULL[probe]": full.V3FULL_probe,
                                                          "V6FULL": full.V6FULL, "V5FULL": full.V5FULL}
    facts = {"label_version": "v3", "examined": examined, "V3FULL": full.V3FULL, "V6FULL": full.V6FULL,
             "V5FULL": full.V5FULL, "V4": v4, "witness": r2_witness(n), "theorem": theorem,
             "columns": columns,                        # K3-6 (bb Q-1): every column label v3 read, from the one Row
             "counterexample": counterexample}
    return VacuityOutcome(kind, label, detail, facts)
