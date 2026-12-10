"""K-5 K5-3a (K5_NOTE v0.4 sections 3.3 and 3.4; K5_3a_NOTE v0.1; bb n-2, e-3, w-1, w-2, w-3): what `mission
checks-record --check-json` reads from a `telperion.check/1` object beyond its strict key read, and the pass table
of a [checks] record of source "check-built".

The JSON is a file a caller can write. Nothing here trusts a value that can be recomputed from another: `passing`
is recomputed from `verdict` (check_built's table: only WITNESSED passes), `label_kind` from `label_v3` (the same
function that wrote it), and the open-columns list must agree with the label's text. Row 5 is read from the list
AND the text, never from a boolean: a label that is not the ordinary rule's has a null list (w-3), and a
refutation shape's label can read like the ordinary rule's."""
from __future__ import annotations

import re

from ..kernel.check_json import CheckJsonRefused
from ..kernel_vacuity import _kind
from .schema import PROBE_VERDICTS

#: the six label kinds (kernel_vacuity._kind)
LABEL_KINDS = ("FULL", "OPEN", "VACUOUS", "REFUTED", "INCONSISTENT", "ERROR")
#: pass table row 2: a label of one of these kinds fails, whatever the old verdict says
FAILING_KINDS = ("VACUOUS", "REFUTED", "INCONSISTENT", "ERROR")
#: pass table row 3: an old (probe) verdict that fails
FAILING_PROBE = ("VACUOUS", "REFUTED", "ERROR")
#: row 5's open columns, exactly
ROW5_OPEN = ("V9=UNDECLARED",)
_OPEN_PREFIX = "kernel-checked; open: "
#: composite verdicts that make a record (K5_3a_NOTE 3, Q-a); AUDIT_FAIL is recorded with closure FAIL
RECORDED = ("WITNESSED", "PROBE_ONLY", "VACUOUS", "REFUTED")
_HEX64 = re.compile(r"[0-9a-f]{64}")
_N_OF_N = re.compile(r"([1-9][0-9]*)/([1-9][0-9]*)")
NO_HYPOTHESES = "N/A(no hypotheses)"
#: x-2 (bb 6e92b655): the forms examined_full is registered to take on this path (kernel.telescope.full_columns:
#: n/n or N/A(no hypotheses) by construction; ERROR(<why>, no parentheses inside) from its ties; door_b_vacuity's
#: bare ERROR). Any other value is refused at the strict read. G7-1: UNREACHED(<why>), the descent into the
#: conclusion's form when a head was not opened or INNER did not finish: neither n/n nor N/A, so never row 5 or 5n.
_EXAMINED_FORMS = re.compile(r"([1-9][0-9]*)/\1|N/A\(no hypotheses\)|ERROR|ERROR\([^()]*\)|UNREACHED\([^()]*\)")
#: D-K5-5 (the user's decision of 12-09; bb 054d3c2d Q-1): row 5n's open columns, exactly a subset of these with V9
#: among them. With no hypotheses there is nothing to witness, so V4 can only be PROBE_ONLY.
ROW5N_OPEN = ("V4=PROBE_ONLY", "V9=UNDECLARED")
#: K-5 (C) (bb c53943d7, 7305c96e): what the vacuity label examines, said where a person reads it (the record's help,
#: check-built's and probe-negation's help, label v3's documentation, the island side). It replaces D-K5-5's k-1
#: sentence, which the K-5 v5 block's K2a and K2b showed wrong (K5_DK55_K2B_NOTE v0.1).
LABEL_LIMIT = ("The vacuity label examines the hypotheses it reaches by unfolding the module's own definitions at the "
               "head and opening the statement's binders, and, where the INNER reading was made, inside the "
               "conclusion: it opens implications and for-alls, the fields of a one-constructor structure (a user "
               "structure, an and, an iff, an exists) and library definitions one step at a time, except the relations "
               "it reads whole (LE.le, LT.lt, GE.ge, GT.gt, Eq, HEq, Dvd.dvd, and membership outside a Set), whose "
               "arguments it reads in depth. It does not open, and reports UNREACHED: an or and any other inductive "
               "with more than one constructor, a proposition the module itself declares, unless it is a structure or "
               "a definition, a head that is a projection of a structure term or any other term that is not a constant "
               "or a variable, a variable inside the conclusion whose type Lean cannot show inhabited, a subset of two "
               "sets, a predicate or a set passed as an argument, a proposition or a predicate anywhere inside a "
               "relation's arguments (an if's condition: such a statement reads UNREACHED even when the condition can "
               "hold, so UNREACHED is not read as 'suspect'; a decide; a filter's test) or a constant of the module's "
               "own there or in its instance, a proof field that a later field depends on, more than 16 hypothesis "
               "groups, and anything deeper than 64 steps. It reads as nothing inside, and does not examine: a "
               "relation whose meaning comes from a library instance (the order on functions over an empty index, a "
               "finite subset over an empty element type, a limit along the bottom filter), a value that is junk by "
               "convention (division by zero, truncated subtraction), functions, finite sets and sums over an empty "
               "index, and a statement true for a trivial reason. It notes, and does not examine, the outer instance "
               "arguments and types that V5 skips, so an instance argument whose class cannot hold is not seen. A "
               "hypothesis group the tactic does not refute is not shown to be satisfiable, and an iff with an "
               "unsatisfiable side reads vacuous. The read-back is the control.")
#: K-5 (C) (the user's choice of 12-09; bb e397825e, 7305c96e c-1): the one rule row 6 states. G7-4 (bb 0ef80a83 Q-3):
#: made true after G-7's code: the INNER reading is recorded and shown, and the rule stands until the user changes it.
#: G7-8g2 (bb's ruling (A), 55ece604): a mission record's reading is compared with nothing; equality with a registered
#: reading is the island table's (islands.ISLAND_LIMIT says it there).
G7_RULE = ("every check-built mission record needs a signoff ('signoff: <who>' in the [checks] note); the INNER "
           "reading is recorded and shown")
#: G7-4 (G7_4_NOTE v0.1, bb 0ef80a83): the INNER reading "measured, nothing inside" (g = q = u = r = 0)
INNER_NOTHING = "0/0/0/0/NONE"


#: G7-3 (bb n-2): the two spellings of "not measured": NOT_MEASURED (copied from a /1 check JSON) and "" (a [checks]
#: record written before G7-3). Every reader asks inner_measured / inner_shown, never the raw value.
INNER_NOT_MEASURED = ("", "NOT_MEASURED")


def inner_measured(inner: str) -> bool:
    """G7-3 (bb n-2): False for both spellings of "not measured"; True for any other value."""
    return inner not in INNER_NOT_MEASURED


def inner_shown(inner: str) -> str:
    """G7-3: the INNER reading as a message shows it: "not measured" for both spellings, else the value."""
    return inner if inner_measured(inner) else "not measured"


def _cut(value, n: int = 80) -> str:
    """K5-4b: a value from a file a caller can write, quoted and cut, so that an odd value never floods a message."""
    r = repr(value)
    return r if len(r) <= n else r[:n] + f"...({len(r)} chars)"


def label_kind(label: str) -> str:
    return _kind(label)


def open_columns_problem(label: str, open_columns) -> str:
    """"" when `open_columns` agrees with `label` (or is null: a label that is not the ordinary rule's)."""
    if open_columns is None:
        return ""
    cols = list(open_columns)
    if cols:
        want = _OPEN_PREFIX + ", ".join(cols) + " | "
        if not label.startswith(want):
            return f"open_columns {cols} disagree with label_v3 {label[:120]!r}"
        return ""
    if label_kind(label) != "FULL" and not label.startswith("verified; non-vacuity CONDITIONAL"):
        return f"open_columns [] disagree with label_v3 {label[:120]!r}"
    return ""


def examined_all(examined_full: str) -> bool:
    """Row 5's "examined n of n": the full telescope's count, n/n with n >= 1 (w-1; Q-c: N/A(no hypotheses) is
    not n of n)."""
    m = _N_OF_N.fullmatch(examined_full or "")
    return m is not None and m.group(1) == m.group(2)


def target_entry(doc: dict, target: str) -> dict:
    """The target's entry of a check JSON that `kernel.check_json.read_check_json` has already read, after the
    checks a record needs (n-2, e-3, w-2, w-3); CheckJsonRefused on the first miss."""
    if target not in doc["theorems"]:
        raise CheckJsonRefused(f"the check JSON has no theorem {target!r}, the node's registered theorem (has "
                               f"{_cut(sorted(doc['theorems']), 200)})")
    e = doc["theorems"][target]
    for name, value in (("olean_sha256", doc["olean_sha256"]), ("trusted_env_sha256", doc["trusted_env_sha256"]),
                        ("source_sha256", doc["source_sha256"]), (f"{target}'s fingerprint", e["fingerprint"])):
        if value is None:                               # K5-3b (cleanup M6's rule): say MISSING, never "None"
            raise CheckJsonRefused(f"{name} is missing" + ("; re-run check-built with --file <the artifact>"
                                                           if name == "source_sha256" else ""))
        if type(value) is not str or not _HEX64.fullmatch(value):
            raise CheckJsonRefused(f"{name} is not 64 lowercase hex characters: {_cut(value)}")
    if e["passing"] is not (e["verdict"] == "WITNESSED"):
        raise CheckJsonRefused(f"{target}: passing {e['passing']} disagrees with verdict {_cut(e['verdict'])}")
    if e["probe_verdict"] not in PROBE_VERDICTS:
        raise CheckJsonRefused(f"{target}: probe_verdict {_cut(e['probe_verdict'])} is not one of {PROBE_VERDICTS}")
    if e["label_kind"] not in LABEL_KINDS:
        raise CheckJsonRefused(f"{target}: label_kind {_cut(e['label_kind'])} is not one of {LABEL_KINDS}")
    if e["label_kind"] != label_kind(e["label_v3"]):
        raise CheckJsonRefused(f"{target}: label_kind {_cut(e['label_kind'])} disagrees with label_v3, whose kind is "
                               f"{label_kind(e['label_v3'])!r}")
    p = open_columns_problem(e["label_v3"], e["open_columns"])
    if p:
        raise CheckJsonRefused(f"{target}: {p}")
    if e["verdict"] in RECORDED + ("AUDIT_FAIL",) and doc["replay_status"] != "OK":
        # y-1 (bb 63399a9f): check_built gives a recordable verdict only when the composite ended OK
        # (kernel/pipeline.py _verdict, rows 1-3b)
        raise CheckJsonRefused(f"{target}: verdict {_cut(e['verdict'])} beside replay_status {_cut(doc['replay_status'])}: a "
                               "recordable verdict comes only from a replay that ended OK")
    if e["verdict"] in RECORDED and (type(e["audit_kind"]) is not str or e["audit_kind"] == "missing"
                                     or e["audit_axioms"] is None):
        # K5-3b (m-2): a recorded verdict past check_built's audit row needs the target closure-audited
        raise CheckJsonRefused(f"{target}: verdict {_cut(e['verdict'])} but the target was not closure audited "
                               f"(audit_kind {_cut(e['audit_kind'])})")
    if not _EXAMINED_FORMS.fullmatch(e["examined_full"]):
        raise CheckJsonRefused(f"{target}: examined_full {_cut(e['examined_full'])} is none of the registered forms "
                               "(n/n, N/A(no hypotheses), ERROR, ERROR(<why>), UNREACHED(<why>))")
    return e


def rows_1_to_3(k) -> str:
    """Pass table rows 1-3 for a record `k` of source check-built: why it fails, or ""."""
    if not k.label_v3 or not k.examined_full:
        return "the check-built [checks] record has no label_v3 or examined_full (row 1)"
    p = open_columns_problem(k.label_v3, k.open_columns)
    if p:
        return f"the check-built [checks] record's {p} (row 1)"
    kind = label_kind(k.label_v3)
    if kind in FAILING_KINDS:
        return f"vacuity label v3 is {kind}: {k.label_v3[:300]} (recorded {k.date}; row 2)"
    if k.probe_verdict in FAILING_PROBE:
        return f"negation probe verdict is {k.probe_verdict} (recorded {k.date}; row 3)"
    return ""


def is_row_5(k) -> bool:
    return (k.probe_verdict == "WITNESSED" and label_kind(k.label_v3) == "OPEN"
            and k.open_columns is not None and tuple(k.open_columns) == ROW5_OPEN
            and k.label_v3.startswith(_OPEN_PREFIX + ROW5_OPEN[0] + " | ") and examined_all(k.examined_full))


def is_row_5n(k) -> bool:
    """Row 5n (D-K5-5, decided 12-09; bb 054d3c2d Q-1, Q-2): a theorem with no hypotheses. examined_full
    N/A(no hypotheses), label OPEN, the open columns a subset of ROW5N_OPEN with V9=UNDECLARED among them, by the list
    AND the label's text (row 5's rule, w-3), and the old verdict PROBE_ONLY or WITNESSED. Any other open column (no
    text key, a falsifier column) keeps the record in row 6. K-5 (C): the shape is read to name the record in row 6's
    message; it does not pass a record (rows_5_6)."""
    cols = tuple(k.open_columns) if k.open_columns is not None else None
    return (k.probe_verdict in ("PROBE_ONLY", "WITNESSED") and k.examined_full == NO_HYPOTHESES
            and label_kind(k.label_v3) == "OPEN" and cols is not None and ROW5N_OPEN[1] in cols
            and set(cols) <= set(ROW5N_OPEN) and len(set(cols)) == len(cols)
            and k.label_v3.startswith(_OPEN_PREFIX + ", ".join(cols) + " | "))


def is_row_5g(k) -> bool:
    """G7-4 (bb 0ef80a83 Q-1, Q-2): row 5's shape with the INNER reading measured and nothing inside. A pure
    predicate: it NAMES the shape in row 6's message and passes nothing. Neither spelling of not measured ("",
    NOT_MEASURED) qualifies, and a refutation shape never does (is_row_5 excludes it)."""
    return is_row_5(k) and k.inner == INNER_NOTHING


def is_row_5ng(k) -> bool:
    """G7-4: row 5n's shape with the INNER reading measured and nothing inside; a pure predicate, as is_row_5g."""
    return is_row_5n(k) and k.inner == INNER_NOTHING


def rows_5_6(k) -> str:
    """Rows 5, 5n and 6, after rows 1-4. K-5 (C) (the user's choice of 12-09; bb e397825e, 7305c96e): a check-built
    record passes ONLY with `signoff:` in its note: "" then; else row 6's words. G7-4 (bb 0ef80a83): the INNER reading
    is recorded and shown, and is not a pass rule. Row 5's, 5n's, 5g's and 5ng's shapes are named in the message,
    never passed (c-1: the rule once, then LABEL_LIMIT from the constant)."""
    if re.search(r"signoff:\s*\S", k.note or ""):
        return ""
    shape = ("row 5g's shape (row 5's shape, the INNER reading measured with nothing inside)" if is_row_5g(k)
             else "row 5ng's shape (row 5n's shape, the INNER reading measured with nothing inside)" if is_row_5ng(k)
             else "row 5's shape" if is_row_5(k) else "row 5n's shape" if is_row_5n(k) else "not row 5 nor row 5n")
    return (f"the check-built record is {shape} (old verdict {k.probe_verdict}, label "
            f"{label_kind(k.label_v3)}, open {list(k.open_columns) if k.open_columns is not None else None}, "
            f"examined {k.examined_full}, inner {inner_shown(k.inner)}); {G7_RULE}. {LABEL_LIMIT} (row 6)")
