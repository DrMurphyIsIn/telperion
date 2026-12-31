"""Who wrote the statement a prove result is about, and what it assumes (R2-1a a-1; arch R2_1A_A1_NOTE v0.2 2f0f870c,
v0.3 b4441866, v0.4 704a4a72, v0.5 80c78d7c; bb's reviews a9bd5bf2, 918ab631, 7c5ba00d, 5e633268). L0: stdlib only.

THE KINDS. `rendered`: Telperion's renderer (an author of statement_authors.STATEMENT_AUTHORS, today R2) wrote the
statement from the typed input, in the same run. `card`: a user-signed card binds the statement (its fingerprint and
env). `benchmark`: a pinned benchmark file's item binds it. `unsigned`: none of these; such a statement is never built
or checked (STATEMENT_UNSIGNED, row 1u). `not_recorded`: written only by the strict reader (kernel/prove_json) on a
display copy of an older object; every record maker and counter refuses it.

No input sets a kind: each is made only by its constructor below, and the one place in src that calls a constructor
is kernel/pipeline._input (a source-read test pins it). The binding is the constructor's ("this run rendered this
statement from this input"), not the hash's.

`rendered` carries two counts (v0.5, bb's m-1): `typed_operations`, the divisions by a name and the non-literal
exponents in the TYPED text (parsing.typed_operation_count), and `rendered_operations`, the negative powers R2 renders.
No key derived from them is in the object. What they show: typed greater than rendered shows that a typed operation is
not in the statement; typed at most rendered shows nothing (a divisor that evaluation splits into factors can mask a
removed one). What to do about such an input is a-3's.

THE HYPOTHESES. A statement's registry hypotheses are a list of names (a-2's registry); the kind's guards (`0 <= s` for
R2) are not among them. `v9_of(names)` is label v3's V9 derived from the list. `check_hypotheses` refuses, before
anything runs, a name the registry does not hold or one with no entry for the door's env.

THE SIGNER (a-2; the user's D-c; bb's Q-4). SIGNERS is the one list and signer_problem the one rule: the card kind's
field rule and trust/registry's signatures both use it.

THE COUNT AND THE RECORDS (predicates only; no file is written here). `count(objects)` counts KERNEL_CHECKED results
with vacuity FULL, as distinct statement fingerprints, per (kind, source, env); OPEN in a column of its own, never added
in; it reads the verdict, the provenance kind and the vacuity outcome, and nothing else of the result.
`unconditional_record_ok` and `conditional_record_ok` keep the two records apart."""
from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field

SCHEMA = "telperion.prove/4"
BOUND = ("rendered", "card", "benchmark")
KINDS = BOUND + ("unsigned", "not_recorded")
#: C-2's three records of a conditional result; in a-1 each is exactly {"state": "not_run"}
CONDITIONAL_RECORDS = ("refutation_attempts", "decidable_instances", "unused_hypothesis_check")
NOT_RUN = {"state": "not_run"}
_HEX64 = re.compile(r"[0-9a-f]{64}")

#: R2-1a a-2 (the user's D-c, entry 7: "Yes, role word for now"; bb's Q-4 on a-2's RED, 1430d62f): the ONE signer
#: list. A signer is recorded as a role word, never a personal name, and `key:` is refused until a later step adds keys
#: or signed commits. One rule in one place: the card kind's field rule below (so the constructor and the strict
#: reader) and the registry (trust/registry, its signatures) both use signer_problem.
SIGNERS = ("role:user",)

#: each kind's fields, besides "kind" (the strict reader and the constructors use the same table)
FIELDS: dict[str, tuple[str, ...]] = {
    "rendered": ("renderer", "renderer_digest", "input_sha256", "typed_operations", "rendered_operations"),
    "card": ("card_sha256", "text_sha256", "fingerprint", "env_digest", "signer"),
    "benchmark": ("benchmark", "file_sha256", "item", "fingerprint"),
    "unsigned": ("why",),
    "not_recorded": (),
}


class RecordRefused(ValueError):
    """An object that is not a prove/4 result of the reader's rules, given where a count or a record is made."""


@dataclass(frozen=True)
class Provenance:
    kind: str
    data: dict = field(default_factory=dict)

    def to_json(self) -> dict:
        return {"kind": self.kind, **self.data}


def hex64(x) -> bool:
    return isinstance(x, str) and _HEX64.fullmatch(x) is not None


def count_ok(x) -> bool:
    """A count of operations: exactly an int (a bool is refused), at least 0."""
    return type(x) is int and x >= 0


def signer_problem(signer) -> str | None:
    """Why `signer` is not on SIGNERS (D-c), or None. The message names no signer: it may be text typed by anyone."""
    if not isinstance(signer, str) or signer not in SIGNERS:
        return ("the signer is not role:user (D-c: one role word for now; key: is refused until a later step; never a "
                "personal name)")
    return None


def field_problem(kind: str, data: dict) -> str | None:
    """Why `data` (a provenance object's fields, "kind" excluded) is not well-formed for `kind`, or None."""
    if kind not in KINDS:
        return f"unknown provenance kind {kind!r}"
    if set(data) != set(FIELDS[kind]):
        return f"provenance {kind}: the fields {sorted(data)}, not {sorted(FIELDS[kind])}"
    if kind == "rendered":
        if not isinstance(data["renderer"], str) or not data["renderer"]:
            return "provenance rendered: the renderer is not a name"
        for k in ("renderer_digest", "input_sha256"):
            if not hex64(data[k]):
                return f"provenance rendered: {k} is not 64 lowercase hex"
        for k in ("typed_operations", "rendered_operations"):
            if not count_ok(data[k]):
                return f"provenance rendered: {k} is not a non-negative int ({data[k]!r})"
    elif kind == "card":
        for k in ("card_sha256", "text_sha256", "fingerprint", "env_digest"):
            if not hex64(data[k]):
                return f"provenance card: {k} is not 64 lowercase hex"
        why = signer_problem(data["signer"])
        if why is not None:
            return f"provenance card: {why}"
    elif kind == "benchmark":
        if not isinstance(data["benchmark"], str) or not data["benchmark"] or not isinstance(data["item"], str):
            return "provenance benchmark: benchmark and item must be names"
        for k in ("file_sha256", "fingerprint"):
            if not hex64(data[k]):
                return f"provenance benchmark: {k} is not 64 lowercase hex"
    elif kind == "unsigned":
        if not isinstance(data["why"], str):
            return "provenance unsigned: why is not a string"
    return None


def _make(kind: str, **data) -> Provenance:
    why = field_problem(kind, data)
    if why is not None:
        raise ValueError(why)
    return Provenance(kind, data)


def rendered(*, renderer: str, renderer_digest: str, input_sha256: str, typed_operations: int,
             rendered_operations: int) -> Provenance:
    return _make("rendered", renderer=renderer, renderer_digest=renderer_digest, input_sha256=input_sha256,
                 typed_operations=typed_operations, rendered_operations=rendered_operations)


def card(*, card_sha256: str, text_sha256: str, fingerprint: str, env_digest: str, signer: str) -> Provenance:
    return _make("card", card_sha256=card_sha256, text_sha256=text_sha256, fingerprint=fingerprint,
                 env_digest=env_digest, signer=signer)


def benchmark(*, benchmark: str, file_sha256: str, item: str, fingerprint: str) -> Provenance:
    return _make("benchmark", benchmark=benchmark, file_sha256=file_sha256, item=item, fingerprint=fingerprint)


def unsigned(why: str) -> Provenance:
    return _make("unsigned", why=why)


def v9_of(names) -> str:
    """Label v3's V9 derived from the hypothesis list (N-4): UNCONDITIONAL for none, else CONDITIONAL(<names>)."""
    names = tuple(names)
    return "UNCONDITIONAL" if not names else f"CONDITIONAL({', '.join(names)})"


def input_sha256(expression: str, symbols, name: str, hypotheses=()) -> str:
    """The sha256 of one canonical JSON object {expression, hypotheses, name, symbols}: UTF-8, keys sorted, no
    whitespace, ensure_ascii off. The list keeps its items apart, so ("ab", "c") and ("a", "bc") differ (p-11), and
    the hypothesis names are inside it (p-4)."""
    doc = {"expression": expression, "hypotheses": list(hypotheses), "name": name, "symbols": list(symbols)}
    text = json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def check_hypotheses(names, registry: dict, env_digest: str) -> str | None:
    """Why the hypothesis `names` are refused at the door (INPUT_REFUSED, before anything runs), or None. `registry`
    maps a name to its list of (env_digest, fingerprint) pairs (a-2's entries)."""
    for n in names:
        if n not in registry:
            return f"the hypothesis {n!r} is not in the registry"
        if not any(env == env_digest for env, _fp in registry[n]):
            return f"the hypothesis {n!r} has no entry for this env ({env_digest[:12]})"
    return None


# ---------------------------------------------------------------- the count and the record makers (predicates only)
def _kernel(obj) -> dict:
    """The object's kernel part, or RecordRefused: a prove/4 object (by its schema), whose provenance is a known,
    bound or unsigned kind with its fields well-formed (a display copy's not_recorded is refused)."""
    if not isinstance(obj, dict):
        raise RecordRefused("not a JSON object")
    if obj.get("schema") != SCHEMA:
        raise RecordRefused(f"not a {SCHEMA} object (schema {obj.get('schema', 'absent')!r}); an older object is "
                            f"never counted or recorded")
    k = obj.get("kernel")
    prov = k.get("provenance") if isinstance(k, dict) else None
    if not isinstance(prov, dict):
        raise RecordRefused("no provenance object")
    kind = prov.get("kind")
    if kind == "not_recorded" or kind not in KINDS:
        raise RecordRefused(f"provenance kind {kind!r} is never counted or recorded")
    why = field_problem(kind, {x: y for x, y in prov.items() if x != "kind"})
    if why is not None:
        raise RecordRefused(why)
    return k


def _source(prov: dict) -> str:
    """h-2: the count's source: R2@<renderer digest>, <benchmark>@<file sha256>, or the card's signer."""
    if prov["kind"] == "rendered":
        return f"{prov['renderer']}@{prov['renderer_digest']}"
    if prov["kind"] == "benchmark":
        return f"{prov['benchmark']}@{prov['file_sha256']}"
    return prov.get("signer", prov["kind"])


def count(objects) -> dict:
    """{(kind, source, env): {"FULL": n, "OPEN": m}}: distinct statement fingerprints of KERNEL_CHECKED results, FULL
    and OPEN apart (OPEN never added in), per provenance kind, source and env digest. RecordRefused for any object
    that is not a prove/4 result."""
    seen: dict = {}
    for obj in objects:
        k = _kernel(obj)
        prov = k["provenance"]
        if obj.get("verdict") != "KERNEL_CHECKED" or prov["kind"] not in BOUND:
            continue
        outcome = (k.get("vacuity") or {}).get("outcome")
        if outcome not in ("FULL", "OPEN"):
            continue
        key = (prov["kind"], _source(prov), k.get("env_digest"))
        seen.setdefault(key, {"FULL": set(), "OPEN": set()})[outcome].add(k.get("statement_fingerprint"))
    return {key: {col: len(fps) for col, fps in cols.items()} for key, cols in seen.items()}


def _names(k: dict) -> list:
    hyp = k.get("hypotheses")
    return hyp.get("names") if isinstance(hyp, dict) and isinstance(hyp.get("names"), list) else None


def unconditional_record_ok(obj) -> bool:
    """A result the unconditional record takes: KERNEL_CHECKED, a bound kind, no hypothesis, no conditional records."""
    try:
        k = _kernel(obj)
    except RecordRefused:
        return False
    return (obj.get("verdict") == "KERNEL_CHECKED" and k["provenance"]["kind"] in BOUND and _names(k) == []
            and k.get("conditional") is None)


def _names_resolve(k: dict) -> bool:
    """R2-1a a-2 (v0.4 3.4, the user's entries 25 and 26): every name the object prints resolves, at the PINNED
    registry digest, to an entry of that name with that fingerprint for the object's env (trust/registry.resolve). A
    name not in the registry, a digest that is not the pin, another fingerprint or an env with no pair: no record."""
    from . import registry                              # lazy: registry imports this module's signer rule
    names = _names(k)
    if not names or not all(isinstance(n, dict) for n in names):
        return False
    try:
        got = registry.resolve([n.get("name") for n in names], k.get("env_digest"))
    except registry.RegistryRefused:
        return False
    return got == {"registry_digest": (k.get("hypotheses") or {}).get("registry_digest"), "names": names}


def conditional_record_ok(obj) -> bool:
    """A result the conditional record takes: CONDITIONAL, a bound kind, a non-empty hypothesis list whose names
    resolve at the pinned registry (a-2), its records."""
    try:
        k = _kernel(obj)
    except RecordRefused:
        return False
    c = k.get("conditional")
    return (obj.get("verdict") == "CONDITIONAL" and k["provenance"]["kind"] in BOUND and bool(_names(k))
            and isinstance(c, dict) and set(c) == set(CONDITIONAL_RECORDS) and _names_resolve(k))
