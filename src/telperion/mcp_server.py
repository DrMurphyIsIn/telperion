"""The Telperion MCP server: the certify/validate/emit workflow as agent tools.

Run with:  telperion-mcp   (requires `pip install "telperion[mcp]"`)

Register in Claude Code:
  claude mcp add telperion -- telperion-mcp

Tools mirror the enforced workflow — there is no emit tool that skips
certification or validation.  `certify_family`/`emit_family` import the family
module the caller names: point this server only at projects you trust, exactly
as you would an editor or test runner.

The transcendental-free rule holds: every tool answers from exact arithmetic;
nothing here trusts floats or asserts truth — the Lean kernel downstream does.
"""
from __future__ import annotations

import io
import json
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

try:
    from mcp.server.fastmcp import FastMCP
except ImportError as e:  # pragma: no cover
    raise SystemExit(
        'the MCP server needs the optional extra:  pip install "telperion[mcp]"'
    ) from e

mcp = FastMCP(
    "telperion",
    instructions=(
        "Telperion certifies families of rational-function inequalities in "
        "sympy and batch-emits Lean 4 for the kernel to check. Workflow (enforced): "
        "define a family module -> certify_family -> emit_family (requires the "
        "module to define validation()) -> compile the emitted Lean in the "
        "project's CI -> diff_family to detect drift. Use polya_probe first to "
        "test whether a single inequality is certifiable at all. A refusal "
        "names the failing (grid point, corner) — fix the family, never the "
        "emitted Lean. prove_kernel alone gives a kernel check (of one goal). "
        "p2m_attempt also runs a Lean build, after fetching a build cache, of text "
        "that includes the platform's statement and preamble, as a gate before it "
        "submits: that build is not a kernel check by this tool. certify_family, "
        "emit_family, diff_family, margins, relax and p2m_attempt EXECUTE the "
        "caller's Python module, and verify_project runs the scripts its manifest "
        "names, each with this user's rights: what that code starts is not this "
        "tool's doing and is not checked by it. No other tool starts Lean or runs "
        "the caller's code: the Lean they return is emitted, not yet checked. Do "
        "not report it as verified or proved until it has been built with Lean. "
        "p2m_attempt's module is attempts/<name>/family.py of the prove2.me "
        "workspace, which p2m_lift writes (the platform's statement goes beside it "
        "as data)."
    ),
)


def _cli(args: list[str]) -> tuple[int, str]:
    """Run one CLI command in-process; (exit code, text). The text is stdout, as before, except on exit 10 when stderr
    is the INPUT_REFUSED status line, or on exit 2 when it is argparse's usage text (for every command run through
    here): then that is the answer (O-14, bb r-3, j-1). Any other stderr is not returned, and an exception is not
    caught here."""
    from .cli import main

    buf, err = io.StringIO(), io.StringIO()
    with redirect_stdout(buf), redirect_stderr(err):
        try:
            code = main(args)
        except SystemExit as e:
            code = int(e.code) if e.code is not None else 0
    e_text = err.getvalue()
    if ((code == 10 and e_text.startswith("telperion: INPUT_REFUSED"))
            or (code == 2 and e_text.startswith("usage:"))):
        return code, e_text
    return code, buf.getvalue()


def _refused(expression: str, symbols: str, powers: str = "integer") -> str | None:
    """O-14: the MCP tools' pre-check, parse_goal with parsing.MCP_LIMITS (its symbol-name check included). The
    INPUT_REFUSED status line on a refusal, None when the input passes."""
    from .parsing import MCP_LIMITS, ExpressionRefused, parse_goal
    from .trust.claims import Status, status_line

    try:
        parse_goal(expression, symbols, powers=powers, **MCP_LIMITS)
    except ExpressionRefused as exc:
        return status_line(Status.INPUT_REFUSED, why=str(exc))
    return None


@mcp.tool()
def polya_probe(expression: str, symbols: str = "u") -> str:
    """Test whether a single rational expression in nonnegative symbols has a
    Polya certificate (all-nonneg-integer numerator / positive-factored
    denominator). expression: sympy syntax, e.g. '(1 + u)/(2 + u) - 1/(u + 3)'.
    symbols: comma-separated, e.g. 'u,v'. Returns the certificate or the
    refusal reason; an input refused at the parse returns the INPUT_REFUSED status line."""
    refused = _refused(expression, symbols)
    if refused:
        return refused
    code, out = _cli(["probe", f"--symbols={symbols}", "--", expression])
    return out.strip() or f"exit {code}"


@mcp.tool()
def diagnose(target: str, symbols: str = "u", trials: int = 400) -> str:
    """Triage a refused inequality: distinguishes FALSE (returns an exact
    rational counterexample — a proof of falsity), NOT_POLYA_IN_THIS_FORM
    (with remedy hints naming the negative monomials and cheap
    transformations), and CERTIFIABLE. target: a raw sympy expression with
    the symbols argument; an input refused at the parse returns the
    INPUT_REFUSED status line."""
    refused = _refused(target, symbols)                 # O-14 (A-3): always, so no module is imported from here
    if refused:
        return refused
    args = ["diagnose", f"--symbols={symbols}", "--trials", str(trials), "--", target]
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


@mcp.tool()
def prove_goal(expression: str, symbols: str = "u", name: str = "Goal") -> str:
    """Single-goal backend socket: certify 0 <= <expression> (nonnegative
    symbols) and return a complete Lean theorem, which this tool emits for the
    kernel to check when you build it (it is NOT checked yet: do not report it
    as verified or proved before it has been built) — or, on refusal, the
    triage (FALSE with an exact rational counterexample /
    NOT_POLYA_IN_THIS_FORM with remedy hints / CERTIFIABLE), or GATE_ERROR
    when Telperion's own certify or emit step failed (a Telperion bug; no
    Lean is returned). This is the
    primitive an LLM prover loop calls to discharge a certificate-shaped
    subgoal: deterministic, no sampling; its soundness is the kernel's, when
    the emitted Lean is built. expression:
    sympy syntax; symbols: comma-separated, e.g. 'u,v'. An input refused at
    the parse (the symbol names and the theorem name included) returns the
    INPUT_REFUSED status line (O-14; B-2). On success the text's first line is
    Door A's status line as a Lean comment (`-- telperion: CERTIFICATE_EMITTED
    ...`), then the emitted Lean unchanged, so the whole text still compiles
    (B-2, the user's choice of form)."""
    from .parsing import MCP_LIMITS, ExpressionRefused, check_names, parse_goal
    from .prove import door_a_status
    from .prove import prove_goal as _prove_goal
    from .trust.claims import Status, status_line

    try:
        expr, syms = parse_goal(expression, symbols, **MCP_LIMITS)
        check_names(name)                               # B-2 (PE-1n): the name rule, as under --kernel
    except ExpressionRefused as exc:
        return status_line(Status.INPUT_REFUSED, why=str(exc))
    res = _prove_goal(expr, syms, name=name)
    if res.proved:
        return "-- " + door_a_status(res, json_hint=False) + "\n" + res.lean   # B-2 (PE-3): the words, as a comment
    return res.render()


@mcp.tool()
async def prove_kernel(expression: str, symbols: str = "u", name: str = "Goal") -> str:
    """Have the Lean kernel check one goal `0 <= expression` over nonnegative `symbols` (K-4 K4-4): the same path as
    `telperion prove EXPR --symbols S --name N --kernel --json`, returning its telperion.prove/4 JSON as text: the
    result is an unconditional answer only when proved is true (verdict KERNEL_CHECKED); kernel_checked is also true
    when the kernel accepted a proof that answers nothing unconditionally (VACUOUS, VACUITY_OPEN, CONDITIONAL).
    A minute or more per goal (measured on one machine;
    less than half of that is Lean). Lean runs on generated text with no OS sandbox. Expression input only (at most
    2000 characters, 8 symbols, one line); no Lean, tactic, witness, namespace or path is accepted.
    One kernel check at a time per user and TELPERION_HOME: a call made while one runs returns INFRA (exit 9) at
    once, before its input is read, so a malformed input then gets 9, not 10. A call has a deadline of at most 1200 s
    (TELPERION_MCP_DEADLINE in the server's environment can lower it), after which its processes are killed and it is
    INFRA. If the client cancels the call (notifications/cancelled), the run is killed and its processes reaped; a
    client that stops waiting without cancelling leaves the run to finish, holding the lock, until its end or its
    deadline. INPUT_REFUSED (10) and GATE_ERROR (11) are not kernel results."""
    from .mcp_kernel import call

    return await call(expression, symbols, name)


@mcp.tool()
def audit_lean(lean_text: str) -> str:
    """Referee any Lean source (e.g. an LLM prover's output) for the
    'green build != proved' defects: sorry/admit, smuggled axiom, empty tactic
    block, missing type ascription, Prop:=True stub, and per-theorem vacuity
    (a reflexive `X = X` / `0 <= 0` tautology that compiles while asserting
    nothing). Returns 'clean' or an itemized, line-cited findings list. A clean
    audit is necessary not sufficient — the kernel remains the arbiter of
    truth; a dirty audit is a concrete cited defect."""
    from .audit import audit_lean_text

    return audit_lean_text(lean_text).render()


@mcp.tool()
def discharge_goal(target: str, symbols: str = "u", aux_name: str = "telperion_aux") -> str:
    """Backend-bridge for an LLM prover loop: hand a certificate-shaped subgoal
    `0 <= target` to Telperion's deterministic backend and get back a
    JSON contract with a spliceable auxiliary Lean lemma (emitted Lean that the
    kernel checks when you build it; deterministic, no sampling) — or an exact
    FALSE/NOT_POLYA/CERTIFIABLE triage, or verdict GATE_ERROR (Telperion's own
    certify or emit step failed: a Telperion bug, no lemma; see `gate_errors`). `over_all_reals`
    tells the caller the lemma's binder shape (SOS `forall x:R` vs Polya with
    `0<=x` hypotheses) for application. The lemma is emitted Lean for the kernel
    to check when you build it: the response carries kernel_checked=false and
    label CERTIFICATE_EMITTED, and a caller must not report the lemma as verified
    or proved before it has been built. This is the socket a Lean tactic frontend
    or a prover's tool call hits; the kernel remains the sole arbiter of truth."""
    import json as _json

    from .parsing import MCP_LIMITS, parse_goal
    from .tactic import discharge

    expr, syms = parse_goal(target, symbols, **MCP_LIMITS)   # O-14: a refusal raises ExpressionRefused, as before
    return _json.dumps(discharge(expr, syms, aux_name=aux_name))


@mcp.tool()
def certify_family(family: str) -> str:
    """Run every symbolic self-check for a family. family: 'path/to/family.py:factory'
    where factory() returns an InequalityFamily. Returns the green summary or
    the refusal listing every failing (grid point, reason). It EXECUTES the
    caller's Python module, with this user's rights:
    what that code starts is not this tool's doing and is not checked by it."""
    code, out = _cli(["certify", family])
    return out.strip() or f"exit {code}"


@mcp.tool()
def emit_family(
    family: str,
    out_dir: str,
    profile: str = "",
    validation: str = "",
    file_name: str = "",
) -> str:
    """Certify, validate, and emit a family to provenance-stamped Lean files in
    out_dir. Requires validation: either the family module defines
    validation() -> ValidationReport, or pass validation='path.py:fn'.
    profile: optional 'path.py:factory' for the LeanProfile (namespace,
    imports, prelude, tactic-skeleton overrides). It EXECUTES the caller's
    Python module, with this user's rights:
    what that code starts is not this tool's doing and is not checked by it."""
    args = ["emit", family, "-o", out_dir]
    if profile:
        args += ["--profile", profile]
    if validation:
        args += ["--validation", validation]
    if file_name:
        args += ["--file-name", file_name]
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


@mcp.tool()
def diff_family(
    family: str, frozen_dir: str, profile: str = "", validation: str = ""
) -> str:
    """Regenerate a family in memory and byte-compare against its frozen
    output (the reviewer's drift check). Returns OK or the drift details. It
    EXECUTES the caller's Python module, with this user's rights:
    what that code starts is not this tool's doing and is not checked by it."""
    args = ["diff", family, "--frozen", frozen_dir]
    if profile:
        args += ["--profile", profile]
    if validation:
        args += ["--validation", validation]
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


@mcp.tool()
def init_project(directory: str, namespace: str = "MyProof") -> str:
    """Scaffold a new Telperion proof project in an empty directory: family
    template with the validation discipline built in, generate script, drift
    manifest, pinned Lean/Mathlib project shell, and a lean-verify GitHub
    workflow. namespace must be an UpperCamel Lean module name."""
    code, out = _cli(["init", directory, "--namespace", namespace])
    return out.strip() or f"exit {code}"


@mcp.tool()
def verify_project(manifest: str = "telperion.toml", group: str = "all") -> str:
    """Run every check in the project manifest (regeneration diffs for all
    frozen families; fails on unlisted generate scripts). group: quick |
    heavy | all. It runs the scripts its manifest names, with this user's rights:
    what that code starts is not this tool's doing and is not checked by it."""
    code, out = _cli(["verify", "--manifest", manifest, "--group", group])
    return out.strip() or f"exit {code}"


@mcp.tool()
def margins(family: str, samples: int = 60) -> str:
    """Tightness analysis of a certified family: for every certificate, the
    exact tie variety (coordinate faces where the inequality degenerates),
    the numerator's constant-term floor, and an exact-rational sample minimum
    with its argmin. Tight/marginal instances listed first — this is where
    the extremal structure of the mathematics lives. It EXECUTES the
    caller's Python module, with this user's rights:
    what that code starts is not this tool's doing and is not checked by it."""
    code, out = _cli(["margins", family, "--samples", str(samples), "--all"])
    return out.strip() or f"exit {code}"


@mcp.tool()
def ties(expression: str, symbols: str = "u") -> str:
    """Exact equality cases of a single 0 <= expression claim on the orthant:
    combinatorial tie faces for nonneg-coefficient numerators, exact real
    roots for univariate mixed-sign numerators. An input refused at the parse
    returns the INPUT_REFUSED status line."""
    refused = _refused(expression, symbols)
    if refused:
        return refused
    code, out = _cli(["ties", f"--symbols={symbols}", "--", expression])
    return out.strip() or f"exit {code}"


@mcp.tool()
def hunt(expression: str, symbols: str = "u", iters: int = 400) -> str:
    """Adversarially minimize 0 <= expression over the nonneg orthant in EXACT
    rational arithmetic (coordinate descent + restarts). A negative minimum is
    a theorem: the claim is false, witness attached. Run before designing a
    certificate family around a conjectured inequality. An input refused at
    the parse returns the INPUT_REFUSED status line."""
    refused = _refused(expression, symbols, powers="any")   # O-14b: as the CLI's hunt
    if refused:
        return refused
    code, out = _cli(["hunt", f"--symbols={symbols}", "--iters", str(iters), "--", expression])
    return out.strip() or f"exit {code}"


@mcp.tool()
def relax(family: str, axis: str, iters: int = 200) -> str:
    """The smooth-vs-arithmetic verdict: interpolate an integer grid axis
    continuously and hunt for exact violations. ARITHMETIC (with witness)
    means the family is true only through integrality -- no Polya lift or SOS
    can close it; use symbolic tails/unimodality/decide. SMOOTH-SO-FAR means
    analytic certificates remain viable. It EXECUTES the caller's Python
    module, with this user's rights:
    what that code starts is not this tool's doing and is not checked by it."""
    code, out = _cli(["relax", family, "--axis", axis, "--iters", str(iters)])
    return out.strip() or f"exit {code}"


@mcp.tool()
def p2m_triage() -> str:
    """Rank prove2.me open milestones against Telperion's emitter registry
    (certificate-first triage). Writes queue.json in the workspace; returns
    the top of the ranked queue. Requires prior `telperion p2m login`."""
    code, out = _cli(["p2m", "triage"])
    return out.strip() or f"exit {code}"


@mcp.tool()
def p2m_lift(milestone_id: str, name: str = "") -> str:
    """Scaffold a lift family for one prove2.me milestone: attempts/<name>/family.py, with the Lean
    formal_statement kept verbatim as DATA in formal_statement.txt beside it. Edit family()/validation()
    before attempting: p2m_attempt then EXECUTES attempts/<name>/family.py as Python, with this user's
    rights. The milestone id and the name must be ASCII letters, digits, underscore and hyphen (at most 64,
    no leading hyphen); otherwise the INPUT_REFUSED status line, and nothing is fetched or written."""
    args = ["p2m", "lift"]
    if name:
        args += ["--name", name]
    args += ["--", milestone_id]
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


@mcp.tool()
def p2m_attempt(milestone_id: str, name: str = "", no_submit: bool = False,
                explanation: str = "") -> str:
    """Certify+emit the lift, enforce invariants I1-I5 (local lake build gate),
    submit to prove2.me unless no_submit, poll the verdict, ledger the result.
    It EXECUTES attempts/<name>/family.py as Python, the caller's Python
    module, with this user's rights: what that code starts is not this tool's
    doing and is not checked by it. It does so after checking the name and
    that the folder and the file are real (no symbolic link) and directly
    inside attempts/; otherwise the INPUT_REFUSED
    status line, and nothing is loaded. If the I2/I3 source checks then pass,
    it BUILDS, on this machine and with no_submit too, a Lean file that
    includes the platform's text: the milestone's formal_statement, as
    `theorem solution` with family.py's PROOF_BODY as its proof (when it sets
    one, as the stub does), and, for a milestone in p2m_triage's queue, its
    preamble (its imports merged first, its other lines next). The build runs
    in a scratch Lake project under attempts/: first `lake exe cache get`
    (it fetches Mathlib's build cache; a failure there is ignored), then
    `lake build`. A lift scaffolded by an earlier version (family.py with no
    formal_statement.txt beside it; that version wrote the platform's text
    into the Python file) is refused before it is loaded, with no override:
    read the file, then lift again under a new name and carry your own edits
    over. This recognises the old layout only; it is not a judgement that a
    file is safe: a lift in the new layout is still Python that you edit and
    that the attempt runs. A live submission (no_submit=False) is refused
    unless explanation is non-empty (I4)."""
    args = ["p2m", "attempt"]
    if name:
        args += ["--name", name]
    if no_submit:
        args += ["--no-submit"]
    if explanation:
        args += ["--explanation", explanation]
    args += ["--", milestone_id]
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


@mcp.tool()
def p2m_status() -> str:
    """Attempt-ledger summary: attempts, proved count, recent verdicts."""
    code, out = _cli(["p2m", "status"])
    return out.strip() or f"exit {code}"


@mcp.tool()
def p2m_coverage() -> str:
    """Shape-rule vs emitter-registry coverage: unknown rule classes (error)
    and registry emitters no rule can select (named gap)."""
    code, out = _cli(["p2m", "coverage"])
    return out.strip() or f"exit {code}"


@mcp.tool()
def read_manifest(frozen_dir: str) -> str:
    """Read a frozen directory's provenance manifest (family, input hash,
    tool version, files, theorem count)."""
    p = Path(frozen_dir) / "manifest.json"
    if not p.exists():
        return f"no manifest at {p}"
    return json.dumps(json.loads(p.read_text()), indent=2)


@mcp.resource("telperion://tactic-contract")
def tactic_contract() -> str:
    """The exact Mathlib tactic assumptions of the default templates."""
    doc = Path(__file__).resolve().parents[2] / "docs" / "TACTIC_CONTRACT.md"
    return doc.read_text() if doc.exists() else "TACTIC_CONTRACT.md not found"


@mcp.resource("telperion://methodology")
def methodology() -> str:
    """The trust model and the numeric-first discipline."""
    doc = Path(__file__).resolve().parents[2] / "docs" / "METHODOLOGY.md"
    return doc.read_text() if doc.exists() else "METHODOLOGY.md not found"


@mcp.tool()
def mission_status(campaign: str = "") -> str:
    """One-glance status tree of an internal mission campaign (all campaigns
    when empty): node statuses, reductions' closure_clean, claims."""
    args = ["mission", "status"] + ([campaign] if campaign else [])
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


@mcp.tool()
def mission_open_leaves(campaign: str = "", include_claimed: bool = False) -> str:
    """The live frontier: open nodes whose dependencies are all proved,
    minus freshly-claimed ones (include_claimed=True shows those too)."""
    args = ["mission", "open-leaves"] + ([campaign] if campaign else [])
    if include_claimed:
        args.append("--all")
    code, out = _cli(args)
    return out.strip() or f"exit {code}"


def main() -> None:  # entry point: telperion-mcp
    mcp.run()


if __name__ == "__main__":
    main()
