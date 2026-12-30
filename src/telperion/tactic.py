"""Backend bridge (Phase 1): the request/response protocol an external prover
calls to discharge a certificate-shaped subgoal.

An LLM/RL prover (Goedel-Prover-V2, Seed-Prover, ...) runs a Lean-verifier loop.
When its search hits a goal of the shape ``0 <= <expr>`` — a polynomial or
rational inequality — it can hand that goal to Telperion instead of sampling a
tactic proof: `discharge` returns a spliceable auxiliary lemma as emitted Lean, which the Lean kernel checks
when you build it (deterministic, CPU-seconds), or an exact triage.

Contract (JSON-serializable both ways, so it crosses a process/tool boundary):

    request  = {"target": "<sympy expr>", "symbols": "u,v", "aux_name": "..."}
    response = {
        "proved": bool,            # a certificate was emitted (see below)
        "verdict": "PROVED" | "FALSE" | "NOT_POLYA_IN_THIS_FORM" | "CERTIFIABLE" | "GATE_ERROR",
        "aux_lemma": "<complete Lean theorem>" | None,
        "emitter": "DirectPolyaEmitter" | "SOSEmitter" | None,
        "over_all_reals": bool,   # SOS lemma is `∀ x:ℝ,…`; Pólya carries `0≤x` binders
        "counterexample": {sym: value} | None,
        "hints": [str, ...],
        "detail": str,
        # K-0a (user decision D-1): what was done, stated plainly
        "certificate_emitted": bool,          # equal to "proved"
        "kernel_checked": false,              # always false: nothing here compiles the Lean
        "kernel_stage": "not_run",
        "label": "CERTIFICATE_EMITTED" | <the verdict>,
        # K-0b C9: how each rung failed, classified by stage
        "refusals": [{"rung", "type"}, ...],                        # certify refused this rung
        "gate_errors": [{"rung", "stage", "type", "message"}, ...],  # Telperion's own step failed
    }

`verdict: "GATE_ERROR"` means no rung closed and at least one failed inside Telperion's own certify or emit step (a
Telperion bug, not a verdict on the goal); no Lean is emitted. The FALSE / NOT_POLYA triage is then not run, so a goal
that is false AND hits a Telperion bug reports only the bug.

`proved: true` and `verdict: "PROVED"` both mean that a certificate was emitted as Lean, not that the Lean kernel
has checked it.

Contract version 3 (R2-1a a-1, arch R2_1A_A1_NOTE v0.2 2.9.1, bb Q-7, A-4, N-6; version 2 was K-4 K4-5, K4_SHEET
v0.4 section 5, and is retired for ``kernel=True``):
``discharge(target, symbols, *, aux_name, kernel=True)``, or ``"kernel": true`` in a discharge_json request, runs the
Lean kernel check of ``0 <= target`` over nonnegative ``symbols`` (the same run as ``prove TARGET --kernel --json``,
a minute or more per goal, measured on one machine; Lean on generated text with no OS sandbox) and returns
today's keys, then
``version`` (3), ``lean_block``, ``theorem`` and ``kernel`` (the telperion.prove/4 kernel object: statement_text,
axioms, olean_sha256, failure, attempts, timings, vacuity, cache, memory_mb, provenance, hypotheses, conditional).
Without ``kernel`` (or with it false) the response is today's, byte for byte, with no ``version`` key: version 1,
where "PROVED" means a certificate was emitted, is the only place that meaning stays.

Under version 3:

- `proved` is true only when the status is KERNEL_CHECKED, and `verdict` is the status itself (KERNEL_CHECKED,
  NOT_TIED, KERNEL_REJECTED, CONDITIONAL, ..., INPUT_REFUSED or INFRA; with no rung that emitted Lean, the triage
  verdict). A status version 3 does not know fails closed: `proved` false, `aux_lemma` and `theorem` null,
  `kernel_checked` false. So NOT_TIED, KERNEL_REJECTED and CONDITIONAL never read "PROVED".
- `kernel_checked` is true if and only if `label`'s status (its text before the first ";") is KERNEL_CHECKED, if and
  only if `aux_lemma` is not null; then `aux_lemma` equals `lean_block`. A caller that asked for the kernel never
  gets Lean the kernel did not accept, and never a conditional theorem to splice.
- `kernel_checked: true` means the Lean kernel accepted this run's three modules (Stmt, Cert and Tie); `aux_lemma` is
  then a re-assembly of their text, NOT the checked bytes, which your own build checks again.
- Splice `aux_lemma` (after `import Mathlib`) and apply the theorem named by `theorem`, which states
  `kernel.statement_text`; its namespace is fresh on every run. `lean_block` can be non-null when `kernel_checked` is
  false (VACUOUS, VACUITY_OPEN, CONDITIONAL): it is not for splicing.
- `over_all_reals` is false: the checked claim is the statement on the nonnegative domain.
- Each gate_errors element is {rung, stage, detail}, as in telperion.prove/4: the kernel run keeps the exception's
  type and message only inside detail.
- The input is the wire form only (target and symbols as str; anything else raises TypeError), parsed by prove's one
  parse step (parse_goal).
- It takes the kernel lock as ``prove --kernel`` does: it waits up to TELPERION_KERNEL_LOCK_WAIT seconds (0 means one
  try), then INFRA.
- Limits: discharge installs no signal handler. A SIGTERM or SIGHUP with the host's default action ends the host,
  which frees the lock while the running Lean lives on, so a next run can start beside it; a Ctrl-C
  (KeyboardInterrupt) that lands inside a run's start window leaves that Lean running; and there is no deadline (run
  discharge in a child process you can kill if you need one).
- The MCP tool discharge_goal never runs the kernel; the one MCP door to it is prove_kernel.

The Lean tactic that extracts the goal into a request and splices ``aux_lemma``
above the caller's goal (applying it with or without the nonnegativity
hypotheses per ``over_all_reals``) is the cloud-verified frontend; this module is
the tested Python seam.  No new trusted surface — `discharge` runs the same
enforced `prove_goal` pipeline; the Lean kernel remains the sole arbiter.
"""
from __future__ import annotations

import json
import re
from typing import Sequence

import sympy as sp

from . import routing as _routing
from .parsing import (NotAnExpressionError, check_names, check_symbols, nonnegative_symbol, parse_expression,
                      parse_goal, strict_expression)
from .prove import prove_goal
from .trust.claims import Status

# Emitters whose emitted theorem quantifies over ALL reals (no `0 ≤ x` binder): R1C C-2 (O6) derives the set
# from the routes' domains (routing.py); the name stays, the same set.
_OVER_ALL_REALS_EMITTERS = {r.emitter_cls[1] for r in _routing.ROUTES if r.domain == "reals"}


def discharge(
    target: str | sp.Expr,
    symbols: str | Sequence[sp.Symbol],
    *,
    aux_name: str = "telperion_aux",
    kernel: bool = False,
) -> dict:
    """Discharge ``0 <= target`` to a spliceable Lean lemma, or return the triage.

    ``target`` and ``symbols`` accept either the wire form (strings) or native
    sympy objects.  ``aux_name`` is the Lean name the emitted lemma carries so
    the frontend can apply it. ``kernel=True``: contract version 3 (the module
    docstring), wire form only; there ``aux_name`` names the certificate's lemma
    inside ``aux_lemma``, and the frontend applies the theorem named by
    ``theorem`` instead (K4-5b, bb d-1).

    K4-5c: the symbol names, str or Symbol objects, pass parsing.check_symbols
    (one component under trust.names' rule, once each, not True/False/None);
    otherwise ExpressionRefused (a ValueError) is raised before anything runs.
    B-2: without kernel, ``aux_name`` passes parsing.check_names (the rule kernel=True's validate_input applies);
    otherwise ExpressionRefused, before anything runs.
    R1C C-5 (bb's t-2): ``target`` is a str or a sympy expression, and ``symbols`` a str or a tuple or list of names
    (str) or sympy Symbols; anything else is refused with parsing.NotAnExpressionError (a TypeError) before anything
    runs. A name given in a sequence becomes the Symbol the str form makes (parsing.nonnegative_symbol), so a names
    sequence proves what the str form proves.
    """
    if kernel:
        return _discharge_v3(target, symbols, aux_name)
    if not isinstance(target, str):
        target = strict_expression(target)                          # R1C C-5 t-2: a str, or a sympy expression
    if isinstance(target, str) and isinstance(symbols, str):       # O-14: the wire form, parse_goal (names checked)
        expr, syms = parse_goal(target, symbols)
    else:
        syms = _resolve_symbols(symbols)
        expr = parse_expression(target, syms) if isinstance(target, str) else target

    check_names(aux_name)                               # B-2 (PE-1n): the name rule, as under --kernel
    res = prove_goal(expr, syms, name=aux_name, namespace=None)
    over_all_reals = _routing.over_all_reals(res.emitter)            # R1C C-2: the route's domain

    # counterexample values are exact sympy rationals — stringify them so the
    # whole response is JSON-serializable across a process/tool boundary.
    counterexample = (
        {k: str(v) for k, v in res.counterexample.items()}
        if res.counterexample is not None
        else None
    )

    return {
        "proved": res.proved,
        "verdict": res.verdict,
        "aux_lemma": res.lean,
        "emitter": res.emitter,
        "over_all_reals": over_all_reals,
        "counterexample": counterexample,
        "hints": list(res.hints),
        "detail": res.detail,
        # K-0a (D-1): the honest status; every v1 key above is unchanged
        "certificate_emitted": res.proved,
        "kernel_checked": False,
        "kernel_stage": "not_run",
        "label": Status.CERTIFICATE_EMITTED.value if res.proved else res.verdict,
        # K-0b C9: every rung's failure, by stage
        "refusals": [{"rung": r, "type": t} for r, t in res.refusals],
        "gate_errors": [{"rung": r, "stage": st, "type": t, "message": m} for r, st, t, m in res.gate_errors],
    }


def discharge_json(request: str) -> str:
    """Pure string->string wire wrapper over `discharge` for a process boundary. ``"kernel"``, when present, must be
    JSON true or false (anything else is ValueError); true is contract version 3, where a target or symbols that is
    not a JSON string raises TypeError. Any other key (a "provenance" one included) is ignored: no request sets who
    wrote the statement (R2-1a a-1, R-6).

    R1C C-5 (bb's t-1): the request is the wire form, in both versions: a JSON object whose ``target`` is present and
    a JSON string, and whose ``symbols`` (default "u") and ``aux_name``, when present, are JSON strings. Anything else
    is refused with parsing.NotAnExpressionError (a TypeError) before discharge is called, so nothing runs."""
    req = json.loads(request)
    if not isinstance(req, dict):
        raise NotAnExpressionError(f"{_WIRE_FORM}; the request is a JSON {_json_kind(req)}")
    kernel = req.get("kernel", False)
    if kernel is not True and kernel is not False:
        raise ValueError(f'"kernel" must be JSON true or false, not {kernel!r}')
    if "target" not in req:
        raise NotAnExpressionError(f"{_WIRE_FORM}; target is missing")
    fields = {"target": req["target"], "symbols": req.get("symbols", "u"),
              "aux_name": req.get("aux_name", "telperion_aux")}
    for key, value in fields.items():
        if not isinstance(value, str):
            raise NotAnExpressionError(f"{_WIRE_FORM}; {key} is a JSON {_json_kind(value)}")
    resp = discharge(
        fields["target"],
        fields["symbols"],
        aux_name=fields["aux_name"],
        kernel=kernel,
    )
    return json.dumps(resp)


_WIRE_FORM = "discharge_json takes the wire form: a JSON object whose target, symbols and aux_name are JSON strings"


def _json_kind(value) -> str:
    """The JSON kind of a decoded value, for a refusal's text (the value itself is never echoed)."""
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true or false"
    return {dict: "object", list: "array", str: "string", int: "number", float: "number"}.get(type(value), "value")


#: today's keys, in today's order (version 1, and the first keys of version 3)
V1_KEYS = ("proved", "verdict", "aux_lemma", "emitter", "over_all_reals", "counterexample", "hints", "detail",
           "certificate_emitted", "kernel_checked", "kernel_stage", "label", "refusals", "gate_errors")
_STMT_MODULE = re.compile(r"(TpK_[0-9a-f]{16})_Stmt")


def _discharge_v3(target, symbols, aux_name: str) -> dict:
    """Contract version 3 (module docstring): one kernel run, through the same door as `prove --kernel --json`
    (cli.kernel_prove_json, with the CLI's lock policy), mapped to the tactic contract."""
    if not isinstance(target, str) or not isinstance(symbols, str):
        raise TypeError("discharge(kernel=True) takes the wire form: target and symbols as str")
    from .cli import kernel_prove_json
    from .kernel_lock import cli_lock

    return v3_from_prove4(kernel_prove_json(target, symbols, aux_name, lock=cli_lock))


def v3_from_prove4(k: dict) -> dict:
    """The version-3 response from one telperion.prove/4 object `k` of the same run (R2-1a a-1, A-4): `proved`,
    `kernel_checked`, `aux_lemma` and `theorem` only on KERNEL_CHECKED with `proved` true; `verdict` the status. Any
    other status, a new one included, fails closed."""
    checked = k.get("verdict") == Status.KERNEL_CHECKED.value and k.get("proved") is True
    theorem = None
    if checked:
        stmt = [m["module"] for m in k["kernel"]["checked_modules"] if _STMT_MODULE.fullmatch(m["module"])]
        theorem = _STMT_MODULE.fullmatch(stmt[0]).group(1) + ".main" if len(stmt) == 1 else None
    resp = {key: k[key] for key in V1_KEYS}
    resp.update(proved=checked,
                verdict=k["verdict"],
                aux_lemma=k["lean_block"] if checked else None,
                over_all_reals=False,
                kernel_checked=checked)
    resp.update(version=3, lean_block=k["lean_block"], theorem=theorem, kernel=k["kernel"])
    return resp


def _resolve_symbols(symbols: str | Sequence[str | sp.Symbol]) -> tuple[sp.Symbol, ...]:
    """The symbols, each name through parsing.check_symbols (K4-5c), for a str and for a sequence alike. R1C C-5 (bb's
    t-2 and Q-3): a sequence is a tuple or a list (anything else: NotAnExpressionError); a Symbol in it is kept as it
    is, and a name given as a str becomes, by the ONE constructor parsing.nonnegative_symbol, the Symbol the str form
    makes, so prove_goal receives Symbols only."""
    if isinstance(symbols, str):
        return tuple(nonnegative_symbol(n) for n in check_symbols(symbols.split(",")))
    if not isinstance(symbols, (tuple, list)):
        raise NotAnExpressionError(
            f"the symbols must be a str or a tuple or list of names or sympy Symbols, not {type(symbols).__name__}")
    names = check_symbols(symbols)
    return tuple(item if isinstance(item, sp.Symbol) else nonnegative_symbol(name)
                 for item, name in zip(symbols, names))
