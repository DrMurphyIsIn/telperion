"""K-5 K5-2 (K5_NOTE v0.4 section 3.2; bb 19ca77b1 G-a, G-b, G-c; ea9b655d): the vacuity facts of ONE theorem checked by
Door B (`telperion check-built`), from the composite's S3 and TELE results, label v3 under author None.

It sits above the kernel layer, as kernel_vacuity does for the --kernel path (kernel/ may not import vacuity_battery
or vacuity_probes), and check_built calls it as the injected `vacuity` function.

- The Row (G-a): vacuity_probes.battery_row on the S3 columns, with V2 = NOT_APPLICABLE(no certificate) (what label
  v3 allows under author None with no emitter), V9 = UNDECLARED, no emitter and no K3 records, so a refutation shape
  is OPEN(no kernel record), never FULL.
- The text columns (V1[text], V5[text], V8[text], a-2) are about the FILE given with --file. door_b_names.keyed_text
  picks the one declaration that is the checked theorem's fully qualified name; with no unique key (or no text) the
  columns stay open (NOT_RUN / UNCHECKED[text]): fail closed. The file is bound to the checked olean only by its sha
  (Ruling 12) and its age. The [elab] columns are about the checked constant itself, and where an [elab] value exists
  the Row prefers it (combine_v5, combine_v8), as today.
- A witness (G-b): its columns come from the separate witnessed S3 replay, bound to the composite by the three
  digests; its V4 enters the Row only after kernel_vacuity's TIE_COLUMNS check against the composite's own S3
  columns. A mismatch, or a witnessed run that was not bound, is ERROR: never a fallback to the composite's values.
- The facts carry label v3 (the printed string), its kind, `examined` (the probe's count, as the label prints it),
  `examined_full` (every hypothesis that the full telescope reaches, n/n), V3FULL and `open_columns`: label v3's own
  list of open columns (vacuity_battery.label_v3_parts), or None when the label is not the ordinary rule's (G-c,
  c-1).

K-5 (C) (bb 7305c96e c-2): The vacuity label examines the hypotheses it reaches by unfolding the module's own
definitions at the head and opening the statement's binders, and, where the INNER reading was made, inside the
conclusion: it opens implications and for-alls, the fields of a one-constructor structure (a user structure, an and, an
iff, an exists) and library definitions one step at a time, except the relations it reads whole (LE.le, LT.lt, GE.ge,
GT.gt, Eq, HEq, Dvd.dvd, and membership outside a Set), whose arguments it reads in depth. It does not open, and reports
UNREACHED: an or and any other inductive with more than one constructor, a proposition the module itself declares,
unless it is a structure or a definition, a head that is a projection of a structure term or any other term that is not
a constant or a variable, a variable inside the conclusion whose type Lean cannot show inhabited, a subset of two sets,
a predicate or a set passed as an argument, a proposition or a predicate anywhere inside a relation's arguments (an if's
condition: such a statement reads UNREACHED even when the condition can hold, so UNREACHED is not read as 'suspect'; a
decide; a filter's test) or a constant of the module's own there or in its instance, a proof field that a later field
depends on, more than 16 hypothesis groups, and anything deeper than 64 steps. It reads as nothing inside, and does not
examine: a relation whose meaning comes from a library instance (the order on functions over an empty index, a finite
subset over an empty element type, a limit along the bottom filter), a value that is junk by convention (division by
zero, truncated subtraction), functions, finite sets and sums over an empty index, and a statement true for a trivial
reason. It notes, and does not examine, the outer instance arguments and types that V5 skips, so an instance argument
whose class cannot hold is not seen. A hypothesis group the tactic does not refute is not shown to be satisfiable, and
an iff with an unsatisfiable side reads vacuous. The read-back is the control."""
from __future__ import annotations

from dataclasses import replace

from . import vacuity_battery as vb
from . import vacuity_probes as vp
from .checks.vacuity_sections import S3Columns
from .door_b_names import keyed_text
from .kernel import telescope as T
from .kernel_vacuity import TIE_COLUMNS, _kind

V2_DOOR_B = "NOT_APPLICABLE(no certificate)"
V9_DOOR_B = "UNDECLARED"


def _error(why: str) -> dict:
    return {"label_v3": f"ERROR | {why} | {V9_DOOR_B}"[:1500], "label_kind": "ERROR", "examined": "ERROR",
            "examined_full": "ERROR", "V3FULL": "ERROR", "open_columns": None, "V1elab": "ERROR",
            "inner": "ERROR", "S3_HEAD": None}                     # G7-3


def door_b_vacuity(*, theorem: str, s3, tele, witness=None, witness_problem: str | None = None,
                   text: str | None = None) -> dict:
    """The facts of `theorem` (module docstring); an ERROR label when an input is missing or not tied."""
    if not isinstance(s3, S3Columns) or not isinstance(tele, T.TeleResult):
        return _error(f"the composite's S3 or TELE result is missing: S3 {type(s3).__name__}, "
                      f"TELE {type(tele).__name__}")
    if witness_problem is not None:
        return _error(f"the witnessed replay: {witness_problem}")
    keyed = keyed_text(text, theorem) if text else None
    src, key = keyed if keyed is not None else ("", theorem)
    row = vp.battery_row(key, s3, src, V2=V2_DOOR_B, V9=V9_DOOR_B)
    row = replace(row, theorem=theorem)
    if witness is not None:
        if not isinstance(witness, S3Columns):
            return _error(f"the witnessed replay gave no columns: {type(witness).__name__}")
        for col in TIE_COLUMNS:
            if getattr(s3, col) != getattr(witness, col):
                return _error(f"the witnessed replay is not tied: {col} {getattr(s3, col)} vs {getattr(witness, col)}")
        row = replace(row, V4=vb.derive_v4(row.shape, witness.V4))
    full = T.full_columns(tele, s3)
    examined = T.examined_of(tele, s3)
    label, open_cols = vb.label_v3_parts(vb.LabelV3Input(row=row, examined=examined, full=full,
                                                         same=T.same_telescope(tele, s3), head=s3.HEAD, author=None))
    return {"label_v3": label, "label_kind": _kind(label), "examined": examined,
            "examined_full": full.examined_full, "V3FULL": full.V3FULL, "open_columns": open_cols,
            "V1elab": s3.V1elab,
            # G7-3 (G7_3_NOTE v0.1 section 2): the INNER reading, and S3's HEAD as information
            "inner": T.inner_value(tele), "S3_HEAD": s3.HEAD if isinstance(s3.HEAD, str) and s3.HEAD else None}
