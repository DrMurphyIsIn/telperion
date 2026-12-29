# Verify + gap-fill — AXLE-inspired infrastructure (2026-09-03)

Two infrastructure primitives that harden and automate the Telperion round-trip,
adopted from a review of Axiom Math's **AXLE** (a Lean-utilities service:
`verify_proof`, `sorry2lemma`, persistent `environment`, …). Telperion GENERATES
certificates from math structure; AXLE showed that the *infrastructure around the
kernel* (verify / decompose / repair) pays off as reusable, typed primitives. These
are the two highest-leverage of those, built for the live BG per-cell round-trip.

## 1. Structured verify (`telperion.verify`)

Replaces the ad-hoc `worktree add` + `lake exe cache get` + `lake build` +
`grep 'Build completed'` + separate `#print axioms` dance with one typed call:

```python
from telperion import verify_lean
r = verify_lean(content, env_dir="examples/log_combination/lean",
                decls=["log79_add_fstar"])
r.okay          # no Lean errors (the COMPILATION gate)
r.axioms_clean  # every checked decl's axioms ⊆ {propext, Classical.choice, Quot.sound}
                # (+ allow_axioms) — the axiom-set check; rejects `sorryAx`
r.disallowed    # decl -> axioms outside the allow-set
r.elapsed_s     # ~4–9s warm (vs a full worktree build)
```

This is the dev loop, not a trust result (Round One C-10). In the words of
`telperion.trust.claims.DEV_LOOP_SENTENCE`, which `python -m telperion.verify`
and `python -m telperion.simplify` print as their first line on stdout (and
`python -m telperion.gap_fill` too, only when given `--env`): Lean elaborated the
text in the environment at `env_dir` with that environment's own lake and lean;
no pinned toolchain, no replay, no statement tie, no sandbox. The trust path is
`telperion prove --kernel`. The text is written in a private temporary directory,
not inside `env_dir`, and the directory is removed whatever the outcome.

`env_dir` is a **pre-built Lake project** — its `.lake` already holds the mathlib
olean cache and any project deps, so verification ELABORATES the given source
against that environment via `lake env lean` **without re-fetching the cache or
rebuilding dependencies** (the "persistent environment"). Point it at any built
project — a Telperion example's `lean/` dir, or a worktree of the BG `R3Cert`
project — to verify emitted Lean *in context*.

The `okay` (compile) vs `axioms_clean` (trusted, sorry-rejecting) split mirrors
AXLE's `check` vs `verify_proof`, and Telperion's untrusted-generator /
trusted-kernel boundary. CLI: `python -m telperion.verify <file> --env <dir> --decl <name>`.

*Follow-up:* a warm long-lived Lean server for sub-second repeat verification. This
MVP already removes the per-call cache-get + dependency rebuild.

## 2. Gap-driven emitter loop (`telperion.gap_fill`)

Automates the round-trip that was hand-driven cell-by-cell (AXLE `sorry2lemma` →
route-match → fill). The BG session writes a cell whose analytic core is a
`sorry`-bodied standalone lemma; this module extracts the goal, recognizes it as a
log-combination enclosure, auto-selects the route, generates the proof, and
verifies it:

```python
from telperion import fill_gap, extract_gaps, Gap
for gap in extract_gaps(cell_file_content):        # every `:= by sorry` lemma
    proof, route = fill_gap(gap)                    # extract -> match -> route -> emit
    # route ∈ {monotone, tangent, tight} chosen automatically
```

A statement is read by the same guarded parser as the command line's and the MCP tools' expression doors, with two
declared names (`LOGi` for each `Real.log` of a rational, `F` for `FSTAR`) and integer powers only; a statement with
any other name or form is not parsed, and `fill_gap` names the reason in its refusal. That Python reading is exact for
this family (a closed set of tokens that Lean and the reading read alike, each divisor a non-zero numeral;
integer coefficients, rational constants, no decimal: the spec, rendered back, must equal the statement), but the
emitted lemma is not tied to the gap's text by Lean: "verified" is said of the emitted lemma. "Read alike" is by
reading Lean's grammar; it is not measured by a Lean run.

Route auto-selection recovers **exactly** the routes chosen by hand for the six real
BG subaction enclosures (`test_gap_fill.py`):

| gap | statement | auto route |
|---|---|---|
| `log74_le_4fstar` | `log(7/4) ≤ 4·FSTAR` | monotone |
| `log54_sub_fstar_le` | `log(5/4) − FSTAR ≤ 1/20` | tangent |
| `log74_le_4fstar_broom` | `log(7/4) − 4·FSTAR ≤ −1/2688` | tangent (neg `q`) |
| `log119_sub_fstar` | `log(11/9) − FSTAR ≤ −1/200` | tangent |
| `log79_add_fstar` | `log(7/9) + FSTAR + 1/24 ≤ 0` | tight (+F\*, deg-3 exp) |

Each fill was checked end-to-end: emitted proof → `verify_lean` → `[OK] axioms clean`
against the built env in ~4–5s. CLI:
`python -m telperion.gap_fill <cell_file.lean> [--env <built_dir>]`.

### Maturation (2026-09-03): registry, verify-loop, repair

- **Extensible matcher registry.** `fill_gap` iterates a registry of
  `(name, recognizer, filler)` triples; `register_matcher(...)` plugs a new emitter
  family in behind the same `extract → match → route → fill` interface (AXLE's
  family-agnostic loop). The log-enclosure family is one registered matcher.
- **Verify-loop integration.** `fill_gap(gap, env_dir=…)` returns a `FillResult`
  with `verified` / `axioms_clean` / `repaired` set — fill *and* kernel-check in one
  call. `verified is None` when no env is given (fill-only).
- **Mechanical repair (`telperion.repair`, AXLE `repair_proofs`).** A small, SAFE set
  of Mathlib-rename passes (`div_le_iff → div_le_iff₀`, …), applied *only as a
  fallback* after a verification failure, then re-verified. `verify_with_repair(...)`
  is the loop; `fill_gap(..., repair=True)` (default) uses it. Conservative and
  idempotent — never speculative, no semantic change.

**Scope.** The current matcher handles the FSTAR-normalized single-log family
`c·log(r) − k·FSTAR (+ const) ≤ q` (`FSTAR = log(B)/N`, default BG `B=621/64, N=11`)
— exactly the atoms the BG subaction cells need, all three routes, incl. the `+F*`
(negative coefficient) and negative-`q` cases. Other emitter families register their
own matchers behind the same `extract → match → pick_route → fill` interface. The
DECOUPLE + per-child assembly around each atom is still authored in Lean (it composes
`log_tangent` + the filled enclosure); this loop automates the *enclosure atom*, which
was the per-cell hand-work. `conjecture1_proved = False`.
