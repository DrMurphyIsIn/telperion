"""K-5 K5-1 (K5_NOTE v0.3 section 3.1; bb 1174b908 Q-1, 74b9a952): the `telperion.check/1` JSON that `telperion
check-built` prints for a KernelPipeline.check_built verdict, and its strict reader.

The reader takes exactly the registered keys, each of its registered type: an unknown key, a missing key or a wrong
type is a refusal (CheckJsonRefused, a ValueError), as K-4 reads a goals file. `isolated` must be true: the record
comes from one kernel replay of the module, never from importing it. The JSON is a file a caller can write: the
reader catches inconsistency, not fabrication."""
from __future__ import annotations

CHECK_SCHEMA = "telperion.check/1"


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
    """`doc` itself when it is exactly a `telperion.check/1` object; CheckJsonRefused otherwise."""
    _exact(doc, TOP_KEYS, "the check JSON")
    if doc["schema"] != CHECK_SCHEMA:
        raise CheckJsonRefused(f"the check JSON's schema is {doc['schema']!r}, not {CHECK_SCHEMA!r}")
    if doc["isolated"] is not True:
        raise CheckJsonRefused("the check JSON is not isolated (it must come from one kernel replay)")
    for t, entry in doc["theorems"].items():
        _exact(entry, THEOREM_KEYS, f"the check JSON's theorem {t!r}")
        if entry["V1elab"] not in v1elab_values():
            raise CheckJsonRefused(f"the check JSON's theorem {t!r}: V1elab {entry['V1elab']!r} is not one of "
                                   f"{sorted(v1elab_values())}")
    return doc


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
    return {"label_v3": s("label_v3") if f else "ERROR | no vacuity facts", "label_kind": s("label_kind"),
            "examined": s("examined"), "examined_full": s("examined_full"), "V3FULL": s("V3FULL"),
            "open_columns": list(oc) if type(oc) is list and all(type(x) is str for x in oc) else None,
            "V1elab": s("V1elab")}


def to_check_json(cv, *, source_sha256: str | None = None) -> dict:
    """The `telperion.check/1` object of CheckVerdict `cv` (kernel.pipeline). Every key is present for every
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
