"""R2-1a a-1 (arch R2_1A_A1_NOTE v0.2 2.7, v0.3 h-2 s-2, v0.5 m-1; bb's reviews a9bd5bf2, 918ab631, 7c5ba00d,
5e633268): the strict reader of a `telperion.prove/4` object, built like kernel/check_json's.

It takes exactly the registered top-level and kernel keys (a goals line's `batch` object is the one optional key):
an unknown key, a missing key or a wrong type is a refusal (ProveJsonRefused). Beyond keys and types it checks the
fields against each other (p-9):
- `proved` is a JSON boolean (U-4), true exactly when `verdict` is KERNEL_CHECKED;
- KERNEL_CHECKED only with no hypothesis, a bound provenance kind (rendered, card, benchmark) and `conditional` null;
- CONDITIONAL only with a non-empty hypothesis list, a bound kind, and the three C-2 records, each exactly
  {"state": "not_run"} in a-1;
- kind `unsigned` only with STATEMENT_UNSIGNED and the reverse; STATEMENT_UNSIGNED only with `statement_text` and
  `statement_fingerprint` null and `hypotheses` exactly {"registry_digest": null, "names": []} (s-2);
- on every other status `registry_digest` is 64 hex when `names` is non-empty and null when it is empty;
- `rendered.renderer` is a key of statement_authors.STATEMENT_AUTHORS, and its `renderer_digest` is 64 lowercase hex:
  the digest's FORM, not the current constant (h-2: a stored object of another renderer version is a well-formed
  record of its time; equality is checked where a same-run object is accepted, mcp_kernel.accept_output);
- the two counts of `rendered` are exactly ints, at least 0 (a bool, a float, a string or null is refused), and no
  key derived from them is accepted (m-1);
- kind `not_recorded` is never in an object the reader is given: only the reader writes it.
`provenance` is null only where no statement was rendered (a status that is not an accepted one).

OLDER OBJECTS (Q-5, A-5): a prove/3 or prove/2 object, a v1 object (no schema) and a tactic version-2 object are
refused. With `display=True` the reader returns a COPY of such an object instead, whose `kernel.provenance` is
{"kind": "not_recorded"} and whose `schema_read` names what was read; every record maker and counter
(trust.provenance) refuses it. The reader cannot know of an object it did not make that its statement was rendered.

The reader never reads the accepted-by-the-kernel flag's value: it names that key only in the key set below."""
from __future__ import annotations

import copy

from ..statement_authors import STATEMENT_AUTHORS
from ..trust import provenance as P

SCHEMA = P.SCHEMA


class ProveJsonRefused(P.RecordRefused):
    """A prove JSON that is not exactly a `telperion.prove/4` object of the reader's rules."""


#: the top-level keys of a prove/4 object (v1's, K-0a's and K-0b's, then schema, lean_block and kernel)
TOP_KEYS = frozenset({"proved", "verdict", "aux_lemma", "emitter", "over_all_reals", "counterexample", "hints",
                      "detail", "certificate_emitted", "kernel_checked", "kernel_stage", "label", "refusals",
                      "gate_errors", "schema", "lean_block", "kernel"})
OPTIONAL_TOP = frozenset({"batch"})                    # a `prove --kernel --goals` line's own object
KERNEL_KEYS = frozenset({"toolchain", "env_digest", "policy_digest", "statement_text", "statement_fingerprint", "tie",
                         "attributed", "division_total", "axioms", "failure", "attempts", "timings", "olean_sha256",
                         "checked_modules", "ledger_errors", "vacuity", "memory_mb", "cache", "provenance",
                         "hypotheses", "conditional"})
_ACCEPTED = ("KERNEL_CHECKED", "VACUOUS", "VACUITY_OPEN", "CONDITIONAL", "STATEMENT_UNSIGNED")


def _refuse(why: str):
    raise ProveJsonRefused(why)


def _display_copy(obj) -> dict:
    """The display copy of an older object (Q-5): kind not_recorded, and what was read."""
    out = copy.deepcopy(obj)
    k = out.get("kernel")
    if not isinstance(k, dict):
        k = out["kernel"] = {}
    k["provenance"] = {"kind": "not_recorded"}
    out["schema_read"] = obj.get("schema") or ("tactic version 2" if obj.get("version") == 2 else "v1")
    return out


def _check_provenance(prov, verdict: str) -> None:
    if prov is None:
        if verdict in _ACCEPTED:
            _refuse(f"{verdict} with no provenance")
        return
    if not isinstance(prov, dict) or not isinstance(prov.get("kind"), str):
        _refuse("provenance is not an object with a kind")
    kind = prov["kind"]
    if kind == "not_recorded":
        _refuse("provenance kind not_recorded is written only by the reader, on a display copy")
    why = P.field_problem(kind, {x: y for x, y in prov.items() if x != "kind"})
    if why is not None:
        _refuse(why)
    if kind == "rendered" and prov["renderer"] not in STATEMENT_AUTHORS:
        _refuse(f"provenance rendered: the renderer {prov['renderer']!r} is not a statement author")


def _check_hypotheses(hyp) -> list:
    if not isinstance(hyp, dict) or set(hyp) != {"registry_digest", "names"}:
        _refuse("hypotheses must be exactly {registry_digest, names}")
    names = hyp["names"]
    if not isinstance(names, list) or not all(isinstance(n, dict) and set(n) == {"name", "fingerprint"}
                                               and isinstance(n["name"], str) and P.hex64(n["fingerprint"])
                                               for n in names):
        _refuse("hypotheses.names must be a list of {name, fingerprint (64 hex)}")
    digest = hyp["registry_digest"]
    if names and not P.hex64(digest):
        _refuse("hypotheses: a non-empty list needs its registry digest (64 hex)")
    if not names and digest is not None:
        _refuse("hypotheses: an empty list has a null registry digest")
    return names


def read_prove_json(obj, *, display: bool = False) -> dict:
    """A COPY of `obj` if it is a prove/4 object of the module docstring's rules; ProveJsonRefused otherwise. With
    `display=True` an older object reads as its display copy (kind not_recorded) instead of being refused."""
    if not isinstance(obj, dict):
        _refuse("not a JSON object")
    if obj.get("schema") != SCHEMA:
        if display:
            return _display_copy(obj)
        _refuse(f"not a {SCHEMA} object (schema {obj.get('schema', 'absent')!r}"
                + (", a tactic version-2 object" if obj.get("version") == 2 else "") + ")")
    keys = set(obj)
    if not TOP_KEYS <= keys or keys - TOP_KEYS - OPTIONAL_TOP:
        _refuse(f"the keys: missing {sorted(TOP_KEYS - keys)}, unknown {sorted(keys - TOP_KEYS - OPTIONAL_TOP)}")
    k = obj["kernel"]
    if not isinstance(k, dict) or set(k) != KERNEL_KEYS:
        got = set(k) if isinstance(k, dict) else set()
        _refuse(f"the kernel keys: missing {sorted(KERNEL_KEYS - got)}, unknown {sorted(got - KERNEL_KEYS)}")
    if type(obj["proved"]) is not bool:
        _refuse(f"proved must be a JSON boolean, not {obj['proved']!r} (U-4)")
    verdict = obj["verdict"]
    if not isinstance(verdict, str):
        _refuse("verdict is not a string")
    if obj["proved"] is not (verdict == "KERNEL_CHECKED"):
        _refuse(f"proved is {obj['proved']} on {verdict}: true exactly on KERNEL_CHECKED")
    prov = k["provenance"]
    _check_provenance(prov, verdict)
    kind = prov["kind"] if isinstance(prov, dict) else None
    names = _check_hypotheses(k["hypotheses"])
    cond = k["conditional"]
    if (kind == "unsigned") != (verdict == "STATEMENT_UNSIGNED"):
        _refuse(f"provenance {kind} on {verdict}: unsigned exactly on STATEMENT_UNSIGNED")
    if verdict == "STATEMENT_UNSIGNED":
        if k["statement_text"] is not None or k["statement_fingerprint"] is not None:
            _refuse("STATEMENT_UNSIGNED carries no statement text or fingerprint")
        if k["hypotheses"] != {"registry_digest": None, "names": []}:
            _refuse("STATEMENT_UNSIGNED's hypotheses are exactly {null, []} (s-2)")
    if verdict == "KERNEL_CHECKED":
        if names or kind not in P.BOUND or cond is not None:
            _refuse("KERNEL_CHECKED only with no hypothesis, a bound provenance and no conditional records")
    if verdict == "CONDITIONAL":
        if not names or kind not in P.BOUND:
            _refuse("CONDITIONAL only with a non-empty hypothesis list and a bound provenance")
        if not isinstance(cond, dict) or set(cond) != set(P.CONDITIONAL_RECORDS) \
                or any(cond[r] != P.NOT_RUN for r in P.CONDITIONAL_RECORDS):
            _refuse("CONDITIONAL's three records are each exactly {\"state\": \"not_run\"} in a-1")
    elif cond is not None:
        _refuse(f"conditional records on {verdict}")
    return copy.deepcopy(obj)
