"""K-5 K5-1 (K5_NOTE v0.3 section 3.1; bb 1174b908 Q-1, 74b9a952): the `telperion.check/1` JSON that `telperion
check-built` prints for a KernelPipeline.check_built verdict, and its strict reader.

The reader takes exactly the registered keys, each of its registered type: an unknown key, a missing key or a wrong
type is a refusal (CheckJsonRefused, a ValueError), as K-4 reads a goals file. `isolated` must be true: the record
comes from one kernel replay of the module, never from importing it. The JSON is a file a caller can write: the
reader catches inconsistency, not fabrication.

G7-3 (G7_3_NOTE v0.1 section 2; bb 951b46c9 n-1, n-2): the writer writes `telperion.check/2`, whose theorems carry
`inner` (kernel.telescope.INNER_FORMS) and `S3_HEAD` (information). The reader reads exactly /1 and /2 and returns a
COPY: a /1 object reads with `inner` NOT_MEASURED, `S3_HEAD` null and `schema_read` "telperion.check/1". It refuses an
`inner` that disagrees with `examined_full` or `V3FULL` (inner_problem): a value that can be recomputed from another
is not trusted."""
from __future__ import annotations

import copy
import re

CHECK_SCHEMA = "telperion.check/2"
CHECK_SCHEMA_1 = "telperion.check/1"


class CheckJsonRefused(ValueError):
    """A check JSON that is not exactly `telperion.check/1`."""


_STR, _OPT_STR, _BOOL = ("str",), ("str", "none"), ("bool",)
_STR_LIST, _OPT_STR_LIST = ("str_list",), ("str_list", "none")

#: the top-level keys and their types
TOP_KEYS: dict[str, tuple] = {
    "schema": _STR, "module": _STR, "source_sha256": _OPT_STR, "replay_status": _STR, "replay_detail": _STR,
    "axioms": _OPT_STR_LIST, "olean_sha256": _OPT_STR, "olean_closure": ("closure",), "trusted_env_sha256": _OPT_STR,
    "isolated": _BOOL, "theorems": ("theorems",),
}
#: each theorem's keys and their types
THEOREM_KEYS: dict[str, tuple] = {
    "verdict": _STR, "passing": _BOOL, "detail": _STR, "audit_kind": _OPT_STR, "audit_axioms": _OPT_STR_LIST,
    "fingerprint": _OPT_STR, "probe_verdict": _OPT_STR, "probe_detail": _OPT_STR,
    # K5-2 (K5_NOTE v0.4 3.2): label v3 under author None, read from check_built's vacuity facts
    "label_v3": _STR, "label_kind": _STR, "examined": _STR, "examined_full": _STR, "V3FULL": _STR,
    "open_columns": _OPT_STR_LIST,
    # K5-4a (bb Z-1): the elaborated V1 reading, recorded beside the label; it gates nothing (S3a)
    "V1elab": _STR,
}
#: telperion.check/1's theorem keys (read, never written, since G7-3)
THEOREM_KEYS_1: dict[str, tuple] = dict(THEOREM_KEYS)
#: G7-3: the INNER reading (kernel.telescope.INNER_FORMS) and S3's HEAD column (information)
THEOREM_KEYS.update({"inner": _STR, "S3_HEAD": _OPT_STR})


def _is(value, kinds: tuple) -> bool:
    for k in kinds:
        if k == "str" and type(value) is str:
            return True
        if k == "none" and value is None:
            return True
        if k == "bool" and type(value) is bool:
            return True
        if k == "str_list" and type(value) is list and all(type(x) is str for x in value):
            return True
        if k == "closure" and type(value) is list and all(
                type(x) is list and len(x) == 3 and all(type(y) is str for y in x) for x in value):
            return True
        if k == "theorems" and type(value) is dict and value and all(type(t) is str for t in value):
            return True
    return False


def _exact(doc, keys: dict, what: str) -> None:
    if type(doc) is not dict:
        raise CheckJsonRefused(f"{what} is not a JSON object")
    unknown = sorted(set(doc) - set(keys))
    missing = sorted(set(keys) - set(doc))
    if unknown:
        raise CheckJsonRefused(f"{what} has unknown key(s) {unknown}")
    if missing:
        raise CheckJsonRefused(f"{what} lacks key(s) {missing}")
    for k, kinds in keys.items():
        if not _is(doc[k], kinds):
            raise CheckJsonRefused(f"{what}: {k!r} is not of its registered type ({' or '.join(kinds)})")


def read_check_json(doc) -> dict:
    """A COPY of `doc` when it is exactly a `telperion.check/2` or `telperion.check/1` object (a /1 object reads with
    `inner` NOT_MEASURED, `S3_HEAD` null and `schema_read` "telperion.check/1"); CheckJsonRefused otherwise."""
    _exact(doc, TOP_KEYS, "the check JSON")
    schema = doc["schema"]
    if schema not in (CHECK_SCHEMA, CHECK_SCHEMA_1):
        raise CheckJsonRefused(f"the check JSON's schema is {schema!r}, not {CHECK_SCHEMA!r} or {CHECK_SCHEMA_1!r}")
    if doc["isolated"] is not True:
        raise CheckJsonRefused("the check JSON is not isolated (it must come from one kernel replay)")
    keys = THEOREM_KEYS if schema == CHECK_SCHEMA else THEOREM_KEYS_1
    for t, entry in doc["theorems"].items():
        _exact(entry, keys, f"the check JSON's theorem {t!r}")
        if entry["V1elab"] not in v1elab_values():
            raise CheckJsonRefused(f"the check JSON's theorem {t!r}: V1elab {entry['V1elab']!r} is not one of "
                                   f"{sorted(v1elab_values())}")
    out = copy.deepcopy(doc)
    if schema == CHECK_SCHEMA_1:
        out["schema_read"] = CHECK_SCHEMA_1
        for entry in out["theorems"].values():
            entry["inner"], entry["S3_HEAD"] = "NOT_MEASURED", None
    for t, entry in out["theorems"].items():
        why = inner_problem(entry)
        if why:
            raise CheckJsonRefused(f"the check JSON's theorem {t!r}: {why}")
    return out


_READING = re.compile(r"(0|[1-9][0-9]*)/(0|[1-9][0-9]*)/(0|[1-9][0-9]*)/(0|[1-9][0-9]*)/(.+)")
_M_OF_M = re.compile(r"([1-9][0-9]*)/\1")


def inner_problem(e: dict) -> str | None:
    """G7-3 (note section 2; bb n-1): why `inner` disagrees with examined_full or V3FULL, or None. An ERROR
    examined_full (a failed tie: every column ERROR, the row fails) is not checked against `inner`."""
    from .telescope import INNER_FORMS, REFUTATION
    inner, ex, v3 = e["inner"], e["examined_full"], e["V3FULL"]
    if not INNER_FORMS.fullmatch(inner):
        return f"inner {inner[:80]!r} is none of the registered forms (NOT_MEASURED, g/q/u/r/<status>, FAILED, " \
               "TIMEOUT, RUNTIME, ERROR)"
    if ex == "ERROR" or ex.startswith("ERROR("):
        return None
    if inner == "ERROR":                                       # G7-4 (bb 0ef80a83): an ERROR TELE gives ERROR columns
        return f"inner ERROR beside examined_full {ex}, not an ERROR form"
    m = _READING.fullmatch(inner)
    g, q, u, r, st = (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), m.group(5)) if m \
        else (None,) * 5
    unreached = ex.startswith("UNREACHED(")
    if inner in ("FAILED", "TIMEOUT", "RUNTIME") or (m and u > 0):
        if not unreached:
            return f"inner {inner} (a head not opened, or the reading did not finish) beside examined_full {ex}, " \
                   "not UNREACHED(...)"
        return None
    if unreached:
        return f"examined_full {ex} beside inner {inner}: UNREACHED comes only from a head not opened or an INNER " \
               "reading that did not finish"
    if m is None:
        return None
    if st == "PROVED CLEAN" and v3 not in ("VACUOUS", REFUTATION):
        return f"inner {inner} (a group refuted) beside V3FULL {v3}, not VACUOUS"
    if q > 0:
        mm = _M_OF_M.fullmatch(ex)
        if mm is None or int(mm.group(1)) < q:
            return f"inner {inner} ({q} inner hypotheses counted) beside examined_full {ex}, not m/m with m >= {q}"
    return None


def v1elab_values() -> frozenset:
    """K5-4a: the registered V1elab values: the S3 section's (vacuity_sections.V1_ELAB_VALUES), or ERROR."""
    from ..checks.vacuity_sections import V1_ELAB_VALUES
    return frozenset(V1_ELAB_VALUES.values()) | {"ERROR"}


def _vacuity_keys(facts) -> dict:
    """K5-2: the six vacuity keys of one theorem; when there are no facts (or they are malformed), ERROR values, so a
    record without a label is never written (bb c-1)."""
    f = facts if isinstance(facts, dict) else {}

    def s(k):
        return f.get(k) if type(f.get(k)) is str else "ERROR"
    oc = f.get("open_columns")
    head = f.get("S3_HEAD")
    return {"label_v3": s("label_v3") if f else "ERROR | no vacuity facts", "label_kind": s("label_kind"),
            "examined": s("examined"), "examined_full": s("examined_full"), "V3FULL": s("V3FULL"),
            "open_columns": list(oc) if type(oc) is list and all(type(x) is str for x in oc) else None,
            "V1elab": s("V1elab"),
            "inner": s("inner"), "S3_HEAD": head if type(head) is str else None}          # G7-3


def to_check_json(cv, *, source_sha256: str | None = None) -> dict:
    """The `telperion.check/2` object of CheckVerdict `cv` (kernel.pipeline). Every key is present for every
    theorem; a part check_built did not produce for it is null."""
    from ..checks.audit import AuditResult
    from ..checks.fingerprint import Fingerprints
    from ..checks.negation_probe import ProbeResult

    audit = cv.audit if isinstance(cv.audit, AuditResult) else None
    fps = cv.fingerprints if isinstance(cv.fingerprints, Fingerprints) else None
    theorems = {}
    for t, v in cv.theorems.items():
        target = next((x for x in audit.targets if x.name == t), None) if audit is not None else None
        probe = cv.probes.get(t)
        probe = probe if isinstance(probe, ProbeResult) else None
        theorems[t] = {
            "verdict": v.verdict, "passing": bool(v.passing), "detail": v.detail,
            "audit_kind": target.kind if target is not None else None,
            "audit_axioms": list(target.axioms) if target is not None else None,
            "fingerprint": fps[t] if fps is not None and t in fps else None,
            "probe_verdict": probe.verdict if probe is not None else None,
            "probe_detail": probe.detail if probe is not None else None,
            **_vacuity_keys(cv.vacuity.get(t)),
        }
    return {
        "schema": CHECK_SCHEMA, "module": cv.module, "source_sha256": source_sha256,
        "replay_status": cv.replay_status, "replay_detail": cv.replay_detail,
        "axioms": list(cv.axioms) if cv.axioms is not None else None, "olean_sha256": cv.olean_sha256,
        "olean_closure": [list(map(str, x)) for x in cv.olean_closure], "trusted_env_sha256": cv.trusted_env_sha256,
        "isolated": True, "theorems": theorems,
    }
