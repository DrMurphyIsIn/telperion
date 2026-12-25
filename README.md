# Telperion

**A certificate engine for Lean 4. You write a family of concrete mathematical
claims in sympy; Telperion checks every instance in exact rational arithmetic,
then writes Lean 4 that Mathlib's kernel re-proves from scratch.**

> **New to Telperion?** → [Getting Started](docs/GETTING_STARTED.md) (install →
> generate → verify a proof locally) · [Architecture](docs/ARCHITECTURE.md) (how it
> works) · [Contributing](CONTRIBUTING.md) (add a certificate shape) ·
> [Licensing](LICENSING.md) (what is BSL, what is Apache).

## What Telperion is

Most of the work in formally proving a concrete inequality is not insight. It is
bookkeeping: clear the denominators, find the sum of squares, check the corners,
pick the right Mathlib lemma, and then do it all again for the next row of the
table. Telperion does that bookkeeping for you, in three stages.

1. **sympy families.** You describe your problem as a parameterized *family* of
   statements: a grid of parameter values and, at each point, a target
   expression written in sympy. One family can stand for a single theorem or for
   three thousand of them.
2. **Exact validation.** Telperion certifies each instance in exact rational
   arithmetic. It finds a witness (a Pólya form, a sum-of-squares decomposition,
   a Handelman or Putinar multiplier, a rational bracket, and so on) and
   re-checks that witness exactly. No floating-point number takes part in the
   verdict. If an instance fails, you are told which one and why, before any Lean
   is written.
3. **Kernel-checked Lean 4.** Only a family that certified, and whose validation
   report is green, can be emitted. The emitter writes Lean 4 in which the witness
   *is* the proof, and Mathlib's kernel re-proves every theorem from scratch when
   you run `lake build`.

The design decision that everything else hangs on is that **the generator is
untrusted**. A wrong certificate is a compile error, never a false theorem, so
you get machine-checked proofs without having to trust, or even read, the tool
that wrote them. That inversion (check the witness, don't trust the author) is
the whole point: it is exactly what makes an unreliable, heuristic, or
LLM-driven generator safe to build on.

What each `telperion` status line means, and the trust policy behind it: [docs/TRUST.md](docs/TRUST.md) (generated).

## Why it now lives in its own repository

Telperion grew up inside [Arda](https://github.com/DrMurphyIsIn/Arda). It was
built as the engine behind a research proof of the Brualdi–Goldwasser
Laplacian-ratio problem, and it later carried a long run of work on the Riemann
zeta function. That was a good place to grow up: nearly every certificate shape
in the table below exists because a real proof needed it. But it also meant the
engine and the research were tangled together, in one directory tree, one test
suite, one CI and one changelog. A reader who wanted to know what Telperion
*is* had to dig it out from under what it had been used *for*.

This repository is the engine on its own. It was extracted from Arda with a
filtered history, so the commits that built the files kept here are still here,
with their original authorship. The research stayed behind:

- **Here:** the engine (`src/telperion/`: certification, the emitters,
  validation and emission, the Comparator bridge, the CLI and the MCP server),
  the missions *framework* (schema, registry, judge and provenance, with no
  campaign data), the test suite, and the examples under `examples/` that are
  either domain-neutral or read as data by an engine test.
- **Not here:** the research labs (`telperion.bg` and the other BG modules,
  `rh_jensen`, `li_coeff`, `weil_form_eval`), their mission campaigns and judge
  bundles, the research examples, and most of the per-emitter design notes.

A test holds that line. [`tests/test_engine_boundary.py`](tests/test_engine_boundary.py)
fails if any engine module imports a lab, statically (any spelling, at any
nesting) or at runtime, so a lab dependency cannot creep back in quietly.

This is version `0.2.0.dev0`, the first standalone line. It is not a release
yet; the [changelog](CHANGELOG.md) says what moved and what stayed.

## How other projects use it: vendoring

The projects that use Telperion keep their own copy of it inside their
repositories, rather than installing whatever happens to be current. That way a
published proof travels with the exact engine that produced it. Until now those
copies were made by hand: the public repositories listed below each carry a
full copy of version 0.1.6, with no record of the commit it came from. The plan
is for every vendored copy to come from a tagged release of this repository,
with a manifest that the consumer's CI checks for drift. That is not built
yet; `VENDORING.md` will describe it (planned).

## Where the research lives

Telperion is a tool. The mathematics it has been used for belongs to the
projects that did it, and those projects are *consumers* of this repository:
each carries a vendored copy, states and checks its own results, and is the
place to read about them. This README makes no claims about their results.

- **[Arda](https://github.com/DrMurphyIsIn/Arda)** is where Telperion started.
  It is still the home of the research labs: the Riemann-hypothesis lab with its
  examples and mission campaigns, and, for now, the Brualdi–Goldwasser lab. When
  this README names a path that is not in this repository (some example and
  design-note paths in the emitter table, for instance), it is under
  `telperion/` in Arda.
- **[brualdi-goldwasser](https://github.com/DrMurphyIsIn/brualdi-goldwasser)**
  is the released Brualdi–Goldwasser Laplacian-ratio work. The plan is for the
  BG lab to move there.
- **[riemann-hypothesis-lean](https://github.com/DrMurphyIsIn/riemann-hypothesis-lean)**
  collects the Lean 4 work around the Riemann hypothesis.
- **[tenth-discriminant](https://github.com/DrMurphyIsIn/tenth-discriminant)**
  holds the Lean 4 work on tenth-discriminant bounds and class number one.

The same `certify → emit → freeze` pipeline that has discharged tables of
thousands of theorems for that research also proves a textbook inequality
([`examples/bernoulli`](examples/bernoulli/)) through identical machinery. Bring
your own inequality, identity, bound, enclosure, or positivity certificate, and
it will try to hand you a Lean proof of it: emitted Lean, which the Lean kernel checks when you build it.

## What you can prove with it

Telperion turns a problem into Lean whenever you can express it as a *certifiable
family* — a grid of instances, each reducible to one of its certificate shapes.
Fifty-plus shapes now span a broad slice of concrete mathematics:

- **Positivity & inequalities** — `0 ≤ f(x̄)` / `g ≤ h` for rational `f,g,h`
  (Pólya, two-variable box-corner), polynomial nonnegativity via exact rational
  sum-of-squares (interior equality cases included), Positivstellensatz
  certificates on polytopes and semialgebraic sets (Handelman, Putinar), and
  reverse/pairwise inequalities (Cauchy–Schwarz, tangent-line convex sums).
- **Exact identities, arithmetic & valuations** — integer/rational identities and
  powers, rational-function identities on a ray, p-adic valuations `v_p(n)=k`,
  hypergeometric/binomial sum identities (Wilf–Zeilberger), and ideal-membership
  equalities (Nullstellensatz).
- **Enclosures** — rigorous two-sided rational brackets of transcendentals
  (`lo ≤ exp(−θ) ≤ hi`) and of algebraic numbers (`lo ≤ √a ≤ hi`).
- **Infeasibility & duality** — a system has *no* real solution (a
  Positivstellensatz/SOS refutation), or its dual: *no low-degree SoS refutation
  exists* (pseudo-expectation / moment-relaxation feasibility).
- **Extremal & combinatorial facts** — integer maxima of unimodal and log-concave
  sequences, telescoping tree/potential bounds, lattice-box (`ℤ^d_{≥0}`) integer
  Positivstellensatz bounds, and finite argmax-with-margin extremality.
- **Complex analysis** — coordinate and magnitude bounds on disks, Cauchy
  derivative estimates, the Borel–Carathéodory half-plane→disk core,
  parametric-integral holomorphy, and the ζ zero-free-region assembly (product
  inequality + growth + pole → an explicit region gap).
- **Finite & assembled reasoning** — case dispatch over a bounded parameter,
  region subdivision and glue, `∀ K ≥ K₀` tails, and substitution/dichotomy
  assemblies of all of the above, expressed in the original variables.

If your statement fits one of these shapes — or a product/quantifier over a grid
of them — Telperion certifies it in exact arithmetic and emits the Lean. If it
needs a new shape, you add an emitter (see [Extending it](#extending-it)); the
trust model and the whole pipeline come for free.

### Certificate shapes

Each shape is an *emitter*; all flow through the same `certify → validate →
emit → freeze` workflow. Thirty worked examples live under
[`examples/`](examples/) in this repository. Many of the other shapes were built
and dogfooded against Lean projects in the research that needed them, and their
rows say so: when a row says "Dogfooded on the rvm_bridge island", or names a
`docs/EMITTER_*_DESIGN_*.md` note or an `examples/` path that is not in this
repository, that file stayed in the development repository, under `telperion/`. A row that mentions
BG, RH, MIRRORMERE or ANDÚRIL is telling you where a shape came from; the
emitter itself is general, and it lives here in the engine.

| Emitter | Proves | Lean it writes |
|---|---|---|
| `DirectPolyaEmitter` | `0 ≤ f(x̄)`, `f` rational with an all-nonneg-numerator / positive-factored-denominator form (for a constant goal, the emitted statement writes its numeral-only side with the type ℝ) | `f = num/den` by `field_simp`+`ring`, then `positivity` |
| `BilinearBoxEmitter` | `before ≤ after` on a box in two bound variables | bilinear decomposition + 4 Pólya corner certificates + assembly |
| `SOSEmitter` | `0 ≤ p` for a polynomial via an exact rational PSD-Gram sum-of-squares (reaches interior ties) | `p = Σ dᵢ·ℓᵢ² := by ring`, then `positivity` |
| `RationalSOSEmitter` | `0 ≤ p` for a NONNEGATIVE-but-NOT-SOS polynomial (e.g. Motzkin) via an Artin denominator `q·p = Σ dᵢℓᵢ²`, `q > 0` (Telperion FINDS `q` + SOS) | `positivity` (`0 < q`, and the SOS after `ring`) + `nlinarith`/`mul_pos` to divide out `q` |
| `ExactFactEmitter` / `IdentityEmitter` | exact integer/rational identities and powers (for an instance whose sides hold no symbol, IdentityEmitter writes its numeral-only side with the type ℝ; ExactFactEmitter writes integer facts under its default type ℤ and refuses a rational side there: a rational fact states ℚ) | `norm_num` / `ring` |
| `PadicValuationEmitter` | p-adic valuation facts `v_p(n)=k` | `(p^k ∣ n) ∧ ¬(p^{k+1} ∣ n)` by `norm_num` |
| `IntervalBracketEmitter` | rigorous two-sided rational enclosure `lo ≤ exp(−θ) ≤ hi` | Taylor bound + convexity companion |
| `CaseDispatchAssemblyEmitter` | finite case dispatch over a bounded parameter | `interval_cases` fan-out |
| `SubdivisionGlueEmitter` | reconstruct a subdivided region's theorem from its leaf cells | `le_total` case-split glue |
| `TailNatEmitter` | symbolic tails — finite table + one `∀ K ≥ K₀` certificate | ℕ-quantified, induction-free |
| `ReparamAdapterEmitter` | recast a real-variable certificate over `Nat.cast_sub` casts | cast-rewrite adapter |
| `VarMapAdapterEmitter` | substitution glue expressed in the original variables | `MapSpec`-driven rewrite |
| `DichotomyGlueEmitter` | classification over declared thresholds | `le_total` splits |
| `ConeFarkasEmitter` | `0 ≤ target` as an exact nonnegative combination `Σ λᵢ·bᵢ` of a positivity-provable basis (a Farkas / linear-Positivstellensatz certificate) | `target = Σ λᵢ·bᵢ := by ring`, then `positivity` |
| `UnimodalMaxEmitter` | the integer maximum of a unimodal sequence is at the ratio's crossing `s*` | monotone-ratio (`positivity`) + crossing (`norm_num`) facts + the reusable `unimodal_peak` lemma |
| `TelescopingPotentialEmitter` | a recursive/tree bound `Σ local(v) ≤ P(root)` from a per-node super-solution | per-node margins (`positivity`) + the reusable rose-tree `RTree.telescope` lemma |
| `LatticeBoxEmitter` | `f(x) ≤ B` for all `x ∈ ℤ^d_{≥0}` (d-dim integer Positivstellensatz) | finite base box (`norm_num`) + per-axis monotone tail (`ring`/`positivity`) |
| `LogConcaveSinglePointEmitter` | `max_{k∈ℕ} F(k) ≤ B` reduced to a single point `k*` by log-concavity | single-point + per-step + neighbour facts (`norm_num`) |
| `MonotoneRatioTailEmitter` | `b(s) ≤ B` for all `s ≥ s₀` via a nonincreasing tail | tail step (`positivity`) + base (`norm_num`) + `Nat.le_induction` |
| `SturmPositiveEmitter` | `0 < p(x)` (STRICT) on a closed interval `[a,b]` — root exclusion via a Sturm sequence (the exact decision oracle) + a Bernstein certificate for `p−γ ≥ 0`, `γ>0` | Bernstein fold + `ring` + `linarith` (`0 < γ ≤ p`) |
| `BernsteinEmitter` | `0 ≤ p(x)` on a closed interval `[a,b]` via nonnegative Bernstein coefficients (Telperion FINDS them, elevating the degree; the univariate interval specialization of Handelman) | `mul_nonneg`/`pow_nonneg` fold over `0 ≤ x−a`, `0 ≤ b−x` + `ring` + `linarith` |
| `InterlacingEmitter` | Newton's inequalities (coefficient log-concavity) of a real-rooted polynomial | `norm_num` on exact rationals |
| `ConstrainedSOSEmitter` | `0 ≤ p` on a semialgebraic set `{gᵢ ≥ 0}` via a Putinar certificate `p = σ₀ + Σ σᵢ·gᵢ` (SOS multipliers) — supply the multipliers, or return `sigma0=None` and Telperion FINDS them (`find_putinar_certificate`, numeric SDP rounded to exact rationals) | `p = σ₀ + Σ σᵢ·gᵢ := by ring`; each `σⱼ` by `positivity`, paired with `gᵢ ≥ 0` by `mul_nonneg`, summed by `linarith` |
| `WZEmitter` | hypergeometric / binomial sum identities `Σ_k F(n,k) = rhs(n)` via a Wilf–Zeilberger mate `R(n,k)` | denominator-cleared WZ equation as an exact `ring` polynomial identity + the reusable `wz_row_invariant` telescoping-closure lemma |
| `HandelmanEmitter` | `0 ≤ p` on a polytope `{ℓᵢ ≥ 0}` via a nonnegative combination of PRODUCTS of the constraints `p = Σ c_α ∏ ℓᵢ^{αᵢ}` — supply the products, or return `terms=None` and Telperion FINDS them (`find_handelman_certificate`, exact) | `mul_nonneg`/`pow_nonneg` fold over the constraint hypotheses + `ring` + `linarith` |
| `NullstellensatzEmitter` | `p = 0` on a variety `V(g₁,…,gₘ)` via ideal-membership cofactors `p = Σ hᵢ·gᵢ` (an EQUALITY, computed by Gröbner reduction) | a single `linear_combination Σ hᵢ·(hyp_i)` |
| `InfeasibilityEmitter` | a system `{gⱼ = 0}` has NO solution (a certificate of NON-existence) via a computed Nullstellensatz refutation `1 = Σ λⱼ·gⱼ` | `linear_combination` ⟹ `1 = 0`, then `absurd … norm_num` ⟹ `False` |
| `ConsequenceEmitter` | an equation `lhs = rhs` FOLLOWS from hypotheses `{aᵢ = bᵢ}` (`lhs−rhs ∈ ⟨aᵢ−bᵢ⟩`, cofactors computed) | a single `linear_combination Σ cᵢ·(hyp_i)` |
| `SOSRefutationEmitter` | a semialgebraic system `{gᵢ ≥ 0, hⱼ = 0}` is unsatisfiable OVER ℝ via `−1 = σ₀ + Σσᵢgᵢ + Σλⱼhⱼ` (reaches positivity-only infeasibility like `x²+1=0`) — supply the certificate, or return `sigma0=None` and Telperion FINDS it (`find_sos_refutation`, SDP; auto-closes the ℝ-only gap) | `positivity`/`mul_nonneg` + `linear_combination` + `linarith` ⟹ `False` |
| `RealNullstellensatzEmitter` | `p = 0` on the REAL variety of `⟨gₖ⟩` via `p^{2m} + s ∈ ⟨gₖ⟩` (`s` a sum of squares, cofactors computed) | `positivity` + `linear_combination` + `linarith` + `pow_eq_zero_iff` |
| `CGRoundEmitter` | a linear goal over INTEGER variables from a Chvátal–Gomory derivation (VIPR-style): `lincomb` (nonnegative combination of prior facts) + `cg_round` (from an integer-coefficient fact `Σ cⱼxⱼ ≥ v`, the integer LHS rounds the bound up to `Σ cⱼxⱼ ≥ ⌈v⌉`); refuses non-integer or vacuous rounds, negative multipliers, undominated goals, and rounding-INSENSITIVE certificates | integer-cleared hypotheses discharged by `omega` (linear-integer decision procedure, which performs the CG rounding internally) |
| `TangentSumEmitter` | a symmetric-sum (combinatorial) inequality `B ≤ Σf(xᵢ)` for a convex polynomial `f` of any even degree with `Σxᵢ = S`, via the tangent line at `a = S/n` — the surplus `f−L` is an exact rational SOS (factored over ℚ; double root at `a`); refuses a non-convex `f` | per-term `have … = Σcⱼ·bⱼ² := by ring; positivity`, assembled by `linarith [h₁,…, hsum]` |
| `CauchySchwarzEmitter` | the (weighted) Cauchy–Schwarz / QM–AM inequality `(Σwᵢxᵢ)² ≤ (Σwᵢ)(Σwᵢxᵢ²)` (constraint-free) via the pairwise-difference SOS `Σ_{i<j} wᵢwⱼ(xᵢ−xⱼ)²`; refuses a non-positive weight | `have … = Σ wᵢwⱼ(xᵢ−xⱼ)² := by ring; positivity`, then `linarith` |
| `PSDFormEmitter` | `0 ≤ xᵀMx` for an explicit rational symmetric **positive-semidefinite** matrix `M` (definite or singular), via the exact rational completing-the-square congruence `xᵀMx = Σ cᵢ·(…)²` (`cᵢ > 0`, cvxpy-free — the moment-matrix / Gram-bridge PSD primitive); refuses an indefinite matrix | `have xᵀMx = Σ cᵢ·(…)² := by ring`, then `positivity` |
| `Xor3MomentPSDEmitter` | a degree-d SoS lower bound for an UNSAT 3-XOR (Tseitin) instance whose width-2d GF(2) closure is conflict-free — the moment matrix is **block-rank-one**, so `0 ≤ xᵀMx` emits as a compact SOS `Σ_class (Σ σ_S·x_S)²` (one square per derivability class); refuses a satisfiable instance, a width refutation, or a non-block-rank-one matrix | `have xᵀMx = Σ_class(…)² := by ring`, then `positivity` |
| `PolyaZerosEmitter` | `0 ≤ p` homogeneous on the simplex, TOLERATING zeros on faces (Castle–Powers–Reznick 2011): multiply by `(Σxᵢ)^N` until every coefficient is nonnegative, so boundary zeros are allowed (where the strict-interior Pólya certificate fails) | nonneg-coefficient expansion `p·(Σx)^N = Σ c_α x^α` (`c_α ≥ 0`) + `positivity` |
| `FwdTelescopeEmitter` | a forward-difference telescoping / contiguous (W2-type hypergeometric) sum identity `Σ_k F(n,k) = rhs` via a first-order certificate `G(n,k+1) − G(n,k) = F(n,k)` | the telescoping equation as a `ring` polynomial identity + a `Finset.sum_range_succ` collapse |
| `RationalIdentityEmitter` | a rational-function identity `lhs = rhs` over ℚ on a ray with rational-rooted denominators (the gauge / shift-factor tower identities); **extension 2026-10-01**: MULTIVARIATE identities on a box of rays (`∀ x y : ℚ, c_x < x → c_y < y → lhs = rhs`, e.g. two-variable partial fractions) and identities MODULO A MINIMAL POLYNOMIAL (`∀ t : ℝ, m t = 0 → lhs = rhs`, e.g. `t^n = F_n t + F_(n-1)` in ℚ(√5) = ℚ[t]/(t²−t−1), instantiated at `(1+√5)/2`) | `field_simp` (nonzero denominators) + `ring`; `linear_combination q * h` (exact quotient by the modulus) |
| `FiniteDecideEmitter` | guarded universal facts over an explicit finite table `∀ i ∈ table, P i` (decidable predicate) | kernel `decide` over the enumerated table |
| `ZeroFreeCosineEmitter` | nonnegativity of a nonneg-coefficient cosine polynomial `Σ_{k} a_k cos(kθ) ≥ 0` (the 3-4-1 positivity kernel behind `ζ(1+it) ≠ 0` and the zero-free region) via a Fejér–Riesz / Handelman witness on `(1+x)^n` | Chebyshev substitution `cos(kθ)=T_k(x)` → `HandelmanEmitter`/`positivity` on the `(1+x)^n` cone |
| `DirichletReprEmitter` | the TRUNCATED Abel-summation / Euler–Maclaurin representation of a unit-coefficient Dirichlet series `ζ(s) = Σ_{n≤N} n^{-s} + N^{1-s}/(s-1) − s·∫_{x>N} {x}x^{-s-1}` (`Re s > 1`, `N ≥ 1`) — the finite-`N` companion of the fractional-part representation and the engine of the sharp near-line bound; certifies the symbolic equality of the two closed forms (boundary + tail correction) | finite Abel identity by `linear_combination`/`ring` + the `Ioc`/`Ioi` tail split |
| `DominatedIntegrabilityEmitter` | integrability of a bounded-factor-over-complex-power integrand `f(x) = b(x)/(x:ℂ)^p` (`‖b‖ ≤ B`) on a ray `Ioi c` (`c > 0`), gated by the decay `Re p > 1` | `Integrable.mono'` + a.e. pointwise `‖f‖ ≤ B·x^{−Re p}` + `integrableOn_Ioi_rpow_of_lt` |
| `PreconnectedCoverEmitter` | preconnectedness of a non-convex domain given as a finite union of convex cells glued along shared points (canonical: a convex open set minus one interior point — e.g. ζ's strip domain) | `IsPreconnected` via a pairwise-overlapping convex cover + `IsPreconnected.union` glue |
| `ZeroFreeRegionEmitter` | a zero-free region `Re s > 1 − c/\|t\|^{5θ}` for ζ from the 3-4-1 product inequality + pole bound + growth bound (exponent `θ`; crude `θ=1`, sharp `log` smaller) + Cauchy derivative bound; certifies the exact substitution identity `(c₁/(1−β))³·(2(1−β)c₄γ^θ)⁴·(c₂γ^θ) = 16c₁³c₂c₄⁴(1−β)γ^{5θ}` and refuses a wrong constant/exponent or a nonpositive coefficient | `gcongr` (bound the product) + `field_simp; ring` (the identity) + `nlinarith` |
| `BilinearCornerBoxEmitter` | `0 ≤ A + B·s + C·t + E·(s·t)` on a box `[s0,s1]×[t0,t1]` — a bilinear form is affine in each variable, so its minimum is at a CORNER; certifies from the four corner values (each ≥ 0) via the barycentric convex-combination identity `f = Σ λ_corner·f(corner)` (`λ ≥ 0`); refuses a negative corner or a degenerate box | a reusable `bilinear_corner_nonneg` lemma (two `le_total` slope-sign splits closed by `nlinarith [mul_nonneg …]`) applied per instance to four `by norm_num` corner facts |
| `AlgebraicBracketEmitter` | rigorous two-sided rational enclosure `lo ≤ √a ≤ hi` of a square root, certified by the exact rational facts `0 ≤ lo`, `lo² ≤ a`, `a ≤ hi²` (the algebraic-number companion to `IntervalBracketEmitter`'s `exp` bracket) | `Real.le_sqrt_of_sq_le` (lower) + `Real.sqrt_le_iff` (upper), the rational side-goals by `norm_num` |
| `HalfPlaneDiskEmitter` | the Borel–Carathéodory / Möbius–Schwarz half-plane→disk core: `Re w ≤ B` (`B > 0` rational) ⟹ `‖w/(2B−w)‖ ≤ 1`, via the Positivstellensatz identity `‖2B−w‖² − ‖w‖² = 4B(B−Re w) ≥ 0` (with optional inversion + reverse-triangle companions) | `norm_div` + `div_le_one` + `Complex.normSq_apply` expansion + `nlinarith [mul_nonneg …, sq_nonneg w.im]` — a B-parameterized copy of the proven `norm_div_two_mul_sub_le_one` |
| `MagnitudeSplitBoundEmitter` | triangle-inequality magnitude split: `‖A‖ ≤ α`, `‖B‖ ≤ β`, `‖C‖ ≤ γ` ⟹ `‖A + B − C‖ ≤ α + β + γ` (fully general; also a concrete-bounds and a general signed-sum `Σ ± termᵢ` variant); refuses a negative bound or an ill-formed shape | `have h1 := norm_sub_le (A+B) C`; `have h2 := norm_add_le A B`; `linarith` — the final assembly of the proven `zeta_log_bound` |
| `DiskCoordBoundsEmitter` | linear coordinate bounds `wr∓ρ ≤ z.re`, `wi∓ρ ≤ z.im` from disk membership `z ∈ closedBall (wr+wi·I) ρ` — a Farkas-style certificate: each bound follows from `\|(z−w).re\| ≤ ‖z−w‖ ≤ ρ` via `(z−w).re = z.re−wr`; refuses `ρ ≤ 0` | a `(wr,wi,ρ)`-parameterized copy of the `zeta_sphere_bound` geometry (`Complex.abs_re_le_norm`/`abs_im_le_norm` + `abs_le`, closed by `linarith`) |
| `CauchyDerivBoundEmitter` | Cauchy's derivative estimate: `f` holomorphic on `ball z0 R`, `‖f‖ ≤ M` on `sphere z0 R` (`R > 0`) ⟹ `‖deriv f z0‖ ≤ M/R`; plus the Borel–Carathéodory constant identity `(2(r+ρ')/(R−(r+ρ')))·(1/ρ') = 4(R+r)/(R−r)²` at `ρ'=(R−r)/2`; refuses `R ≤ 0` | direct `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`; the constant by `have (R−r) ≠ 0` + `field_simp; ring` |
| `LogDerivRegionCoreEmitter` | de la Vallée Poussin log-derivative region core: 3-4-1 positivity + pole/zero/double bounds ⟹ `4k/(σ−β) ≤ 3/(σ−1) + 3A + 5AL` and the cleared region gap; ports the `dlvp_core_estimate`/`dlvp_region_gap` proofs (ζ log-derivatives abstracted to reals as hypotheses) | `linarith` + `field_simp; ring` + `nlinarith` |
| `FiniteArgmaxMarginEmitter` | finite extremality with a strict margin: a designated winner `p_w/q_w` (`q_w>0`) strictly beats every competitor `p_i/q_i` in a finite list, via the cross-multiplied INTEGER facts `p_i·q_w < p_w·q_i` (no division), plus an optional value-load `v_w < 1`; refuses a tie/beat, a nonpositive denominator, or an empty list | one `(p_i*q_w : ℤ) < p_w*q_i := by norm_num` per competitor — the proven `bgext_*_beats_runnerup` pattern |
| `PseudoExpectationDualityEmitter` | "**no degree-`d` SoS refutation** of `{gᵢ = 0}` exists": a pseudo-expectation `E` (`E 1 = 1`, `E(s²) ≥ 0` for `deg s ≤ d`, `E(p·gᵢ) = 0`) blocks every refutation `−1 = Σsⱼ² + Σpᵢgᵢ` (apply `E`: `−1 = (≥0)+0`) — the duality complement of `InfeasibilityEmitter`; 0/1 (`Xᵢ²−Xᵢ`, support-weighted) and ±1 (`Xᵢ²−1`, parity-weighted) modes, multilinear kill proved unconditionally, PSD leaf supplied; refuses `E 1 ≠ 1`, a non-vanishing kill, or a negative moment | `no_refutation` (`map_*` + `Finset.sum_nonneg` + `linarith`) + `pe_bool_kill` (`MvPolynomial.induction_on'` + `support_single_add`/`oddSet_add`) — the proven `KnapsackSOS.Duality`/`Xor3Duality` pattern |
| `OrderBalanceEmitter` | the integer zero/pole-order hinge at the 1-line (`ζ(1+it) ≠ 0`): nonneg-cosine weights `(a₀,…,a_m)` + integer zero orders `(k_j ≥ 1)`, pole giving `+a₀·1` and each order-`k_j` zero `−a_j·k_j`, forcing `a₀ ≥ Σ a_j·k_j` — contradicted by the certified `a₀ < Σ a_j·k_j`; generalizes the proven `zeta_boundary_contradiction` (residue limits as hypotheses); refuses a non-violated balance, order `< 1`, or a negative weight | abstract residue-limit hypotheses ⟹ `False` by `linarith` (+ `exact_mod_cast` for ℤ→ℝ orders) |
| `LFunctionProductEmitter` | for the `(3,4,1)` tuple only, Mathlib's L-product lower bound `‖ζ(1+x)‖³·‖ζ(1+x+iy)‖⁴·‖ζ(1+x+2iy)‖ ≥ 1` (`x>0`), restated for `riemannZeta`; any Fejér-admissible cosine tuple `(a₀,…,a_m)` is checked in Python (`aₖ≥0`, `Σ aₖcos kθ ≥ 0`, via Chebyshev `x=cosθ` + a Handelman/Fejér–Riesz witness), but no L-product bound is stated or emitted for another tuple; refuses an inadmissible tuple | mirrors `zeta_norm_product_ge_one`: `DirichletCharacter.norm_LFunction_product_ge_one` + `LFunction_modOne_eq` + `norm_mul`/`norm_pow` |
| `ParametricHolomorphyEmitter` | analyticity of a parametric tail integral `DifferentiableAt ℂ (fun w => ∫ x in Ioi c, {x}·(x)^{−(w+1)}) z` for `σ₀ < Re z` (`σ₀>0`, `c≥1`), gated by the exact decay inequalities `−σ₀−1 < −1`; the stronger companion to `DominatedIntegrabilityEmitter` (existence). NOTE: thin certificate / heavy fixed skeleton — a borderline emitter (natural home is the lemma pack) | a `(c,σ₀)`-parameterized copy of the proven `differentiableAt_fractIntegral` (`hasDerivAt_integral_of_dominated_loc_of_lip`) |
| `SymmetricQuadFormEmitter` | the level-1 subset-indexed moment form `Φ = f₀·A² + 2f₁·A·X + f₂·X² + (f₁−f₂)·Q ≥ 0` **symbolically in n** (the `subsetForm_d1` object — one certificate covers all n), given moments obeying the rank-collapse identity | the exact completing-the-square + Cauchy–Schwarz congruence `Φ = f₀·(A+(f₁/f₀)X)² + cCS·(n·Q−X²)`: `field_simp; ring` identity + `div_nonneg`/`positivity` + `linarith` |
| `SymmetricQuadD2Emitter` | the **degree-2** subset-indexed moment form `Q₂ ≥ 0` **symbolically in n**, via the three-piece completing-the-square + Cauchy–Schwarz decomposition `Q₂ = (A+f₁s₁+f₂s₂)² + (n/4(n−1))·[centered CS] + μ₂·N₂` (`μ₂>0` for n>3); the level-≥1 scheme facts (`s₁²≤n·T₂`, `0≤N₂` — the independent level-2 norm) are supplied as hypotheses, matching the d=1 altitude | the assembly identity `Q₂ = …` symbolic in n by `field_simp; ring`, then `sq_nonneg` + `mul_nonneg` (`μ₂>0` × `N₂≥0`) + `div_nonneg` |
| `PolytopeMaxMonotoneEmitter` | `0 ≤ p(x)` for a **multi-affine** `p` (degree ≤ 1 per variable) on a box `∏[lᵢ,uᵢ]` — the general-`d` generalization of `BilinearCornerBoxEmitter`; certifies from all `2^d` corners via the barycentric convex-combination identity; refuses a negative corner or degenerate box (d=2,3 build-verified; d≥4 needs a higher heartbeat budget) | a reusable per-`d` `multiaffine_corner_nonneg_d` lemma (slice affinely in each variable — nested `le_total` splits closed by `nlinarith [mul_nonneg …]`) applied to `2^d` `by norm_num` corner facts |
| `SecondOrderRecurrenceEmitter` | a closed form `g(q)` for a second-order (three-term) linear recurrence `A(q)·f(q+2) + B(q)·f(q+1) + C(q)·f(q) = 0` (the Hahn/Krawtchouk/Jacobi generalization of `FwdTelescopeEmitter`); certificate = the exact ring identity + two base cases; refuses a `g` that fails the recurrence | strengthened-predicate two-step `Nat.le_induction`, the recurrence identity by `ring`, leading coefficient cancelled by `mul_left_cancel₀`, bases by `norm_num` |
| `IntegralityGateEmitter` | a strictness/integrality gate: a property holds except on a finite table, the exceptions occurring exactly where a prime `p ∣ n` (the BG 23-gate) | a p-adic tie pin `(p^k ∣ N) ∧ ¬(p^{k+1} ∣ N)` by `norm_num` (`PadicValuationEmitter`) + a finite exceptional table (`norm_num` per row + a guarded `∀ x ∈ table` by `decide`, `FiniteDecideEmitter`) |
| `RecursiveDominationRatioEmitter` | a rational domination ratio `r(params) = P/Q ≥ 1` (all-nonneg-coefficient `P,Q`, `Q > 0`) over a multivariate parameter box — the multivariate-envelope generalization of the finite-argmax margin; cross-multiplies to `P − Q ≥ 0` and certifies it for a multi-affine `D = P−Q` via the `k`-variable corner principle; refuses a sub-1 ratio or degenerate box | `mul_nonneg` corner products + the `ring` convex-combination identity + `mul_pos` denominator positivity, closed by `nlinarith` |
| `AchievabilityClosureEmitter` | replace a relaxed inequality (false on domain `D`) with its restriction to the **achievable** subset `A ⊆ D` where it holds (the cavity-message `μ = 1/(j+1+S) ≤ 1/2` pattern); certifies the restricted inequality *and* a load-bearing witness that it fails on `D∖A`; refuses a phantom or a non-load-bearing cap | the restricted inequality by `nlinarith [mul_nonneg (x−l) (b−x)]`; the achievability bound by `one_div_le_one_div_of_le` |
| `SeparableConvexExtremumEmitter` | separable-convex extremum on the fixed-sum box `{Σxᵢ=S, lᵢ≤xᵢ≤uᵢ}`, **both faces**: **min** = homogeneous point `n·φ(S/n) ≤ Σφ(xᵢ)` (Jensen) for convex `φ`, via the tangent line at `S/n`; **max** (`mode="max"`) = vertex `Σφ(xᵢ) ≤ (n−1)·φ(u)+φ(S−(n−1)u)` over the uniform box (convex even-degree-≤6 `φ`), parameterizing the proven `VertexLemmaFull` push-chain (`glemma_push_to_bound`/`vertex_bound`); refuses a non-convex `φ` | min: per-term `have … = Σcⱼ·bⱼ² := by ring; positivity` + `linarith`; max: `n−1` chained `nlinarith` push exchanges + `rw`/`norm_num`/`linarith` |
| `ScaleInvarianceEmitter` | a rational objective `f` is invariant under scaling a parameter — degree-0 homogeneity `f(λ•args) = f(args)` (`λ>0`), or a parameter cancels entirely `f(p)=f(p')` (`∂f/∂p ≡ 0`); models the leverage↔position_size degeneracy in a backtester's Sharpe objective (the algebraic reason `leverage` is a non-evolvable gene); refuses an objective that genuinely depends on the parameter | `field_simp` (nonzero denominators) + `ring` |
| `ConcaveStationaryMaxEmitter` | a stationary point of a strictly-concave objective is its unique maximizer — Kelly-fraction optimality for `g(f)=wr·ln(1+f·b)+(1−wr)·ln(1−f)` on `(0,1)`: ships the two load-bearing facts, the FOC `g'(f*)=0` and strict concavity `−g''(f)>0` on `(0,1)`, from which the unique max follows classically; refuses a non-stationary `f*`, `wr∉(0,1)`, or `b≤0` | FOC `(… : ℝ) = 0 := by norm_num` + `∀ f ∈ Ioo 0 1, 0 < −g''(f)` via denominator-positivity (`nlinarith`) then `positivity` |
| `TightCapEnclosureEmitter` | the Brualdi–Goldwasser g-step **fixed-named-config** closure `(baseOf l)¹¹·prodBcap l /(W(5/3)¹¹) ≤ 1` (`W=64/621`, `Bcap μ=min(master_ub μ, min(glemma μ,1))`), two faces: **concrete** (all `μ` rational) decided by `norm_num` over the unfolded rational defs; **`symbolic1`** (one child `0<μ≤1/2`) by the reduce→monotone-fraction-cap→constant-power-cap chain `baseOf[μ]¹¹·glemma μ = W²(5/3)¹¹·((7+3μ)/(2(3+μ)))¹¹`, `(7+3μ)/(2(3+μ))≤17/14`, `W(17/14)¹¹≤1`, modeling the proven `single_child_le_one`; refuses a config whose exact LHS `> 1` (e.g. `μ=13/16`, peak ≈1.076). Scope: fixed-config `cert_jk` faces, NOT the general-arity g-lemma (`gV_le`) open core | concrete: `norm_num [baseOf, prodBcap, Bcap, master_ub, glemma, W, min_def, …]`; symbolic1: `field_simp; ring` (reduce) + `gcongr`/`nlinarith` (frac-cap) + `norm_num` (const-cap) + `div_le_one` assemble |
| `AffineParamEndpointEmitter` | an inequality whose gap `G(μ)=A+μ·B` is **affine in a parameter** μ holds on `[lo,hi]` **iff** it holds at the two endpoints (identity `(hi−lo)G(μ)=(hi−μ)G(lo)+(μ−lo)G(hi)`); ships the bV-shaped form `f x + μ·g x ≤ f c + μ·g c` (`f,g` opaque) that **collapses the BG SCLStep price-continuum `I=[456/3703,3/7]` to two rational checks**; refuses a gap with a μ² term (not affine) or a negative endpoint. Reusable for RH zero-free-region slabs affine along a line | `nlinarith [mul_nonneg (sub_nonneg.mpr hhi) hL, mul_nonneg (sub_nonneg.mpr hlo) hH]`; degenerate `lo=hi` via `le_antisymm` |
| `RecursionClosureEmitter` | the node-decouple **assembly** at a fixed price: tangent-majorant `nodeVal ≤ childBellSum + tangentBracket + μ·nodeY` (the proven `bell_node_tangent`/`bY_node`) + per-child ceiling ⟹ `nodeVal ≤ cherryVal`; all-cherry gives EQUALITY (composes with the `tight_cap_enclosure` tie); refuses an inconsistent ceiling or a price outside `I`. Honest scope: packages the assembly, NOT the log-tangent derivation nor the arity-unbounded all-cherry exchange (structural) | `linarith` (assembly) + `norm_num` (tie equality) |
| `CavityExchangeEmitter` | the Kelmans de-branch monotonicity `Aobj(t′)−Aobj(t)=P·FS·FQ·Φ ≥ 0`: a form `Φ` **affine in each of two marginals** is `≥0` on a box iff `≥0` at the four corners (barycentric identity), and each corner, domain-shifted to nonneg vars, is an **all-nonneg-coefficient Polya** polynomial; generalizes the fixed `R47R4Kelmans*Cert` corner certs; refuses a corner with a negative coefficient (Polya fails → needs SOS) or a negative corner value | corners: `positivity`; reduction: barycentric `ring` + `mul_nonneg` + `nlinarith` |
| `PerSizeDominanceSweepEmitter` | evolves `tight_cap_enclosure` into a **finite per-size sweep**: for fixed n, a list of configs each `(baseOf l)¹¹·prodBcap l/(W(5/3)¹¹) ≤ 1` (concrete `norm_num`) aggregated to `∀ l ∈ [configs], … ≤ 1`; refuses any enumerated config with LHS `>1`. Honest scope: closes each LISTED config at size n, NOT exhaustive over Balanced+Capped normal forms and NOT uniform-in-n (that is arm-rate unimodality) | per-config `norm_num`; aggregate `simp [List.forall_mem_cons]` + anonymous constructor |
| `TranscendentalEnclosureEmitter` | rational lower/upper bounds `L ≤ expr ≤ U` for a transcendental over a box, as emitted Lean, which the Lean kernel checks when you build it. **log face** (shipped): `log(1+x) ≤ x` (`Real.log_le_sub_one_of_pos`) + rational lower `L ≤ log(1+x)` on `[x0,x1]` via `Real.le_log_iff_exp_le` + `Real.exp_bound'` — discharges the BG per-cell `log(1+S/d)` term. **log_taylor face** (2026-10-01): `log(1+u) ≤ T_n(u)` (odd `n`) and `T_n(u) ≤ log(1+u)` (even `n`) for every `u ≥ 0`, `T_n = Σ_{j<n} (−1)^j u^{j+1}/(j+1)`, proved once for all `n` (`geom_sum_mul_neg` derivative + mean value theorem), explicit `upper_n`/`lower_n` per order; reused by `factored_endpoint_enclosure`. **trig face** (`C₀ = 3/2−(1/√2)cot(1/√2)`, Montgomery–Taylor): deferred (needs √2 + cos/sin Taylor), refused at cert time so no non-green Lean is emitted; refuses any invalid rational bound | `Real.log_le_sub_one_of_pos`; `Real.le_log_iff_exp_le` + `Real.exp_bound'` (degree-3) |
| `CurvatureBoundaryEmitter` | a function with a **definite second-derivative sign** attains its extremum on `[a,b]` at the boundary — **concave** (`f''≤0`): `min(f a, f b) ≤ f x`; **convex** (`f''≥0`): `f x ≤ max(f a, f b)`; **affine** (`f''=0`): `m ≤ A+x·B ⟺ endpoints` (the `affine_param_endpoint` core in curvature framing). Ports AxiomMath/ZetaZeros `extremalG_const` (arXiv:2609.02882, `G''=0⟹affine⟹constant`), generalizes `affine_param_endpoint`, and covers the BG concave-corner reduction; refuses a wrong curvature sign (interval-aware `f''` check, incl. interior critical points); **extension 2026-10-01, kink minimum**: a continuous piecewise polynomial with one interior kink at a rational κ, left piece decreasing and right piece increasing (Bernstein sign checks on the derivatives), is minimized at κ — `IsLeast (f '' Icc a b) (f κ)`, nonnegativity when `f κ ≥ 0`, and the same for a closed form with `\|affine\|` (e.g. `\|x−1/3\|+x²` on `[0,1]`) | abstract: `ConcaveOn.2` convex-combination / dual; concrete: `nlinarith [mul_nonneg (sub_nonneg.mpr _) (sub_nonneg.mpr _)]` on `(x−a)(b−x)≥0`; kink: `Polynomial ℝ` pieces + `antitoneOn_of_deriv_nonpos` / `monotoneOn_of_deriv_nonneg` + `kink_min_of_anti_mono` |
| `LogCombinationEmitter` | a rational combination of logs is bounded: `Σᵢ cᵢ·log(rᵢ) ≤ q` by **folding** into a single `log(∏ rᵢ^{cᵢ})` — **tight at the tie** (no separate lower bound on any subtracted log, e.g. `F*`). **Three routes**: **monotone** (`q=0`: `∏ rᵢ^{cᵢ} ≤ 1` via `Real.log_le_log`), **tangent** (`log(∏) ≤ ∏−1` via `Real.log_le_sub_one_of_pos`, any-sign `q`, any `k` incl. negative `+F*`), and **tight** (degree-3 exp: `log X ≤ Q ⟺ X ≤ exp Q` via `Real.exp_bound'` — for cells where the degree-1 tangent overshoots). The F\*-folding companion to `transcendental_enclosure`; **dogfooded against BG** — regenerates `log74_le_4fstar` / `log54_sub_fstar_le` byte-for-byte, and the tight-route `log79_add_fstar` / `log119_sub_fstar` build GREEN against the live `R3Cert.BGSCLInduction` (built in that project, not in this repository; no record here); refuses a combination that violates the bound | monotone: `Real.log_pow` + `Real.log_le_log`; tangent: `Real.log_le_sub_one_of_pos` + fold + `norm_num`; tight: `Real.log_le_iff_le_exp` + `Real.exp_bound'` + `X·U≤1` |
| `IntervalGramInertiaEmitter` | the **exact inertia of an INTERVAL matrix**: for a rational box `lo ≤ G ≤ hi`, EVERY real symmetric `G` inside it has signature exactly `(p, q)` — `RHLinalg.posIndex hG = p ∧ RHInertia.defect hG = q`. Untrusted Python computes the midpoint `M`, an exact rational congruence `BᵀMB = D` (symmetric Gaussian elimination with pivoting — `psd_form`'s LDLᵀ primitive run to a full diagonalization), and the witness bases `X` (positive pivots) / `Y` (negative pivots) rescaled to unit column absolute-sum; the box is absorbed by `|xᵀ(G−M)x| ≤ w·(Σ|xᵢ|)²` and Cauchy–Schwarz, so the certificate is sound exactly when the pivot margin beats the slack, `w·S < δ`. Fills the gap `psd_form` (one explicit matrix, definite only), `rayleigh_gram` (one direction) and `hermitian_moment` (scalar shadows) leave open — the D2/D3/T3 shape "this Arb-enclosed Hermitian matrix has negative index exactly q". REFUSES an asymmetric/empty box (the phantom: no Hermitian matrix in it), a singular midpoint, a definite box (that is `psd_form`), and any box wider than the pivot margin. **Island-pinned** to the ported RHLinalg block (v4.32.0); real-symmetric only | per-entry `inertia_entries` + `linarith only` for the box, `nlinarith` for the compressed margin, then RHInertia's `compress_posDef_of_interval` + `inertia_eq_of_witnesses` (Sylvester both ways) |
| `BraggAmplitudeEmitter` | a **certified truncated diffraction sum** `Σ_k cos(γ_k·u) ∈ [A,B]` over rational ordinate brackets `[a_k,b_k]` at a rational Bragg frequency `u` (PROGRAM ANDÚRIL × MIRRORMERE). The `BraggH100` `CosEnclosure` pipeline reduced to a small base-case instance (3–5 ordinates, `|c_k|≤1`): a per-ordinate cos box (order-4 Taylor bracket + Lipschitz width absorption) folded by `add_encl`, PER-ZERO LEMMA SPLIT. Refuses a claimed `[A,B]` that does not enclose the folded box (negative control) or an out-of-range sample `|c_k|>1` | per-box `CosEnclosure.cos_base_interval` + `cos_encl_bracket` (`norm_num`/`nlinarith`); fold `CosEnclosure.add_encl` + `linarith` |
| `DefectWitnessEmitter` | the **two-configuration inertia gap** (MIRRORMERE `BraggDefect`): on-line defect functional `q(0)=0 ∈ [A,B]`, off-line `q(d)=−d² ∈ [−d_hi²,−d_lo²]` strictly `< 0` for excess `d ∈ [d_lo,d_hi]`, and the **leakage gap** `−d_lo² < 0 = q(0)` — the Alpöge–Furman signature-(1,1) leakage as a kernel-observable separation. Self-contained on the given rational excess bracket (no Arb `exp` hypothesis). Refuses a degenerate/swapped configuration `d_lo=0` (no excess) or `0 ∉ [A,B]` | `unfold` + `norm_num`/`nlinarith` (three theorems: online / offline / leakage_gap) |
| `ExpEnclosureEmitter` | a **certified rational bracket of a transcendental exponential** at a rational point (MIRRORMERE): `lo ≤ Real.exp x ≤ hi` for `|x| ≤ 1`, plus the `exp_neg`, **deficit** (`lo ≤ e^x + e^{−x} − 2 ≤ hi`, the QC_RECURRENCE row-(a) excess) and `cosh` faces.  The exact rational order-`n` Taylor box of `Real.exp_bound` (`S = Σ_{m<n} x^m/m!`, `r = |x|^n·(n+1)/(n!·n)`) is re-derived in the kernel; the emitter picks the LEAST order whose box fits the CLAIMED bracket.  **Dogfooded**: `exp_tenth_bracket` reproduces `BraggDefect.expLo/expHi` verbatim and discharges the Arb `hexp` hypothesis, giving `bragg_defect_witness_unconditional` (MM_bragg_defect_witness), and the deficit/cosh faces reproduce `excess_bracket` / `ZooDH.cosh_bracket` constants.  Refuses a bracket the Taylor box does not imply (the forge case / negative control), `|x|>1`, order `<1` or `>64`, an inverted bracket, a non-positive deficit displacement, or non-rational input | `Real.exp_bound` + `simp only [Finset.sum_range_succ, Finset.sum_range_zero]` + `norm_num [Nat.factorial]` + `linarith` (two-sided modes fold the two faces; `cosh` via `Real.cosh_eq`) |
| `ExpThresholdEmitter` | **threshold-to-exponential domination** (SHAPES_AUDIT_48H section 2 rank 5; B N2, C 4.5): the exponential bound every "for lam beyond an explicit threshold the exponential wins" closure needs, by `1 + t ≤ e^t`. A **bundle** reads the nested-max threshold hypothesis `max 1 (max t₁ (max t₂ …)) ≤ lam` (the `eventual_threshold` witness, with the `max 1` guard folded in as a conjunct) and returns `1 ≤ lam ∧ C₁ ∧ …`, each step **linear** (`Q/(s·a·K) ≤ lam → Q ≤ K·exp(s·lam·a)`, or `<` when strict; crude, no sign on `Q`) or **log** (`log(max 1 (Q/K))/(s·a) ≤ lam → Q ≤ K·exp(s·lam·a)`; sharp, `Q ≤ 0` trivial). `Q`, `a`, `K` are each a symbol or an exact rational (then the threshold is a pinned number and the signs are re-decided in-kernel). Atoms: **product** `y·e^{−y} ≤ 1` (+ the commuted face), **inv** `e^{−x} ≤ 1/x` / `x0 ≤ x → e^{−x} ≤ 1/x0`, **shifted_rate** `(c₁y + c₀)e^{−ry} ≤ K e^{−r'y}` with the emitted `K = max(c₀, c₁/(r−r'), 0)`. **Dogfooded** on the rvm_bridge island: `E6Bridge7.lean:554-590` (threshold + `hexpη`/`hexpM` as one guarded bundle) and `E6Bridge14.lean:66-86` (`le_exp_of_log_le`, `effectiveThreshold`) regenerate line-for-line (`examples/rvm_bridge/lean/Probes/Dogfood_exp_threshold.lean`, design doc `docs/EMITTER_EXP_THRESHOLD_DESIGN_2026-09-22.md`). Refuses a rational `a ≤ 0` / `K ≤ 0`, a non-positive scale, a declared threshold not matching the exact recomputation, strict log, an inv bound below `1/x0`, `r' ≥ r`, a shifted-rate constant below the certified minimum, floats | linear: `div_le_iff₀` + `Real.add_one_le_exp` + `linarith` (+ `rwa [div_le_iff₀, mul_comm]` to clear `K`); log: `lt_max_of_lt_left one_pos` + `Real.exp_log` + `Real.exp_le_exp`; product: `Real.exp_neg` + `div_le_one` / `inv_mul_le_iff₀`; inv: `inv_anti₀` + `one_div_le_one_div_of_le`; shifted: `mul_le_mul_of_nonneg_*` + `Real.exp_add` |
| `EnclosureTreeEmitter` | **rational two-sided enclosures of an expression tree** over `{+, −, ×, /, ^, √, log, exp, π, arctan, rationals}` (SHAPES_AUDIT_48H section 2 rank 1; A N2/N3/N4, B C2, C 4.7, D 4): `lo ≤ E ≤ hi`, each side `<` exactly when the exact fold has slack or an OPEN endpoint (the strict Mathlib facts `π`, `log 2`). One Mathlib fact per atom (`Real.pi_gt_dN`/`pi_lt_dN` with the LEAST ladder rung that carries the claims; `log_two_gt_d9`; `abs_log_sub_add_sum_range_le` at the least fitting order plus the backwards `Real.log_mul` fold; `Real.exp_bound`; `Real.sq_sqrt` against two exact rational squares; `|arctan t| ≤ |t|` and `t/2 ≤ arctan t ≤ t` on `[0,1]`), an exact interval fold for the operations; LINEAR nodes are seen through by the parent's `linarith`, one theorem per non-linear / named / claimed node, shared subtrees ONCE across the family. Faces: the `π` **rate corollary** `n ≤ cap → (n + 1 : ℝ) ≤ E` and the **log/sqrt** face `log (y + a) ≤ c √y` on `y ≥ y₀`. **Dogfooded** on the li_positivity island: `LiLadderHeight`/`LiLadderSharp`'s `pi_gt_d4`/`pi_gt_d6` rate steps (the ladder search lands on d4/d6 by itself, kernel cross-checks feed the emitted rate lemmas to the hand theorems) and `LeakageDictionary.lean:276-359`'s nine bracket lemmas with their original claims (`examples/li_positivity/lean/Probes/Dogfood_enclosure_tree.lean`; quasicrystal-side cross-checks in `examples/quasicrystal/lean/Probes/Dogfood_enclosure_tree.lean`; design doc `docs/EMITTER_ENCLOSURE_TREE_DESIGN_2026-09-22.md`). Refuses a claim the fold does not imply at ANY node (negative control), strict without slack, a radicand not `≥ 0`, a denominator interval containing 0 or negative, `log r` with `r ≤ 0`/`r = 1`, `|1 − r| ≥ 1` without a factorisation, a fold not multiplying to `r`, orders outside `1..64`, `exp` at `|x| > 1`, a negative base under a power, an off-ladder `π` rung, an unreached rate cap, rational-only trees, floats | `π`: `linarith [Real.pi_gt_dN, Real.pi_lt_dN]`; √: `Real.sq_sqrt` + `nlinarith [h2, hn, …]`; log: `abs_log_sub_add_sum_range_le` + `generalize` + `norm_num [Finset.sum_range_succ]` + `linarith`, fold `rw [← Real.log_mul …]`; exp: `Real.exp_bound` + `norm_num [Nat.factorial]`; ×: four McCormick `mul_nonneg` facts + `linarith`; /: `le_div_iff₀`/`div_le_iff₀` + `linarith`; ^: `pow_le_pow_left₀`; rate: `exact_mod_cast` + `linarith` |
| `PreorderingMultiplierEmitter` | **positivity on a semialgebraic set with POLYNOMIAL generators, by a positive multiplier** (SHAPES_AUDIT_48H section 2 rank 3; D 3.1, B C3, C 5.3): `0 ≤ p` on `{g₁ ≥ 0, …, gₘ ≥ 0}` from the exact constant-coefficient preordering identity `M·p = Σ c_α ∏ gᵢ^{αᵢ}` with every `c_α ≥ 0` and `M = κ·g_j^e` (`κ > 0`, `e ≤ 3`) or a constant, the combination `handelman` (linear generators, no multiplier), `polya_zeros` (simplex only) and `rational_sos` (no generator hypotheses) each miss. Generators are tagged `hyp` (a theorem hypothesis `lhs ≤ rhs` whose content must be exactly `gᵢ`) or `structural` (closed by `positivity`, checked conservatively). The zero set of a non-constant `M` must be ONE point (`g_j` an exact positive-weight sum of squared coordinate offsets, derivable with `locus="auto"`), where `p ≥ 0` is exact. Supply the certificate, or return `terms=None` and an exact rational phase-1 simplex FINDS it (outer loop over multiplier candidates, `"auto"` = `1`, then `g_j^{1..3}` for every single-point generator; inner loop over the product degree). Optional thin complex face `0 ≤ (<target>).re` (the `complex_re_im_split` step, unfold list from the island). **Dogfooded** on the li_positivity island: `LiBoxRungs.lean` `re_Q1..re_Q5_nonneg` regenerated (the three hand certificates with multipliers `1`, `14 s`, `s²` verbatim, plus LP-found `Q₄`/`Q₅`), drop-in for the island's termwise dispatch, and `Q₆` REFUSED as OBSTRUCTED_AND_LOCATED at the exact disk point `(4/5, −2/5)` (`Re Q₆ = −27772/15625`), the refutation itself emitted as Lean for the kernel to check (`examples/li_positivity/lean/Probes/Dogfood_preordering_multiplier.lean` in the li_positivity island, design doc `docs/EMITTER_PREORDERING_MULTIPLIER_DESIGN_2026-09-22.md`). Refuses the LP infeasible up to the cap (with a located negative witness when the exact grid scan finds one; otherwise explicitly NOT a verdict), any `c_α < 0`, an identity that does not reconstruct, a `hyp` generator that is not literally a hypothesis, a `structural` one `positivity` cannot close, a multiplier with an uncertified zero locus or not in the cone, degree/term/LP/scan caps, floats, name collisions | `obtain ⟨g, hg0, hge⟩` per used generator (`linarith` / `positivity`); `generalize hP : p = P`; `have key : M * P = Σ … := by rw [← hP, …]; ring`; `hcert` by `rw [key]; positivity`; `rcases eq_or_lt_of_le` → locus branch (`nlinarith only [sq_nonneg …]` + `norm_num`) or `(mul_nonneg_iff_of_pos_left (by positivity)).mp hcert`; `M = 1` collapses to `rw [key]; positivity`; the refusal's refutation: `intro h; have hw := h a b (by norm_num); norm_num at hw` |

| `ComplexReImSplitEmitter` | the **real / imaginary-part split of a complex polynomial expression** (SHAPES_AUDIT_48H section 2 rank 4; B N3, B D7, C 2.10, D 2.2 -- "the smallest and most frequent shape in the cluster"): for `p` polynomial in a complex `z`, real atoms `(c : ℝ)` and natural-number atoms `(m : ℕ)` cast into `ℂ`, `Complex.I` and rational constants, the faces `(p : ℂ).re = P_re`, `(p : ℂ).im = P_im`, `‖p‖ ^ 2 = P_re^2 + P_im^2`, `‖Complex.exp p‖ = Real.exp P_re`, and the B D7 **cast face** of a real-valued `p` (no `z`, no `I`): `(p : ℂ) = ((P : ℝ) : ℂ)` and its `.re` through that identity.  The claimed real polynomial IS the statement; sympy's split at `z = x + i y` is re-verified by a symbolic identity, by `as_real_imag` and by an independent exact `Fraction` evaluator, the claim must be ring-equal to it, and `assert_certificate_sensitive` is wired.  **Dogfooded** on the rvm_bridge island (`examples/rvm_bridge/lean/Probes/Dogfood_complex_re_im_split.lean`, 15 theorems, built in that project, not in this repository; no record here; design doc `docs/EMITTER_COMPLEX_RE_IM_SPLIT_DESIGN_2026-09-22.md`): `E6Bridge28.re_pow_two..five` with kernel TIE GATES `:= RvMBridge28.re_pow_N`; the `hre`/`hsq`/`hw2re`/`hw2im`/`hEim` `have`s of `E6Bridge7.norm_gaussTest`/`re_gaussTest` plus the `Complex.norm_exp` step, with CONSUMER GATES (each hand lemma pinned by `:= RvMBridge7.<lemma>` and RE-PROVED from the emitted splits, the residual `neg_mul` + three `ring` reshapings declared); and the five B D7 cast `have`s of `E6Bridge5`/`7`/`11`/`14`, each with an INSTANTIATION GATE (the hand statement, verbatim, closed by the emitted theorem at the island's atoms).  Refuses a non-polynomial `p` (division, transcendental, `conj`/`re`/`im`/`Abs`, a symbolic exponent; the declared-denominator face is a follow-on), a claim not ring-equal to the split (the forge case / negative control), the cast face on a `p` with `z` or `I`, undeclared, non-real or mis-declared natural atoms, floats, degree above the cap (10), a degenerate bare variable / atom / constant, a `tie_to` that is not a Lean identifier, a reserved binder name (a keyword, `Complex` / `Real`).  Finite polynomial bookkeeping, NOT RH | the frozen skeleton of the hand proofs: `simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, pow_succ, pow_zero, one_mul]` (restricted per instance to the lemmas the projection propagation uses) then `all_goals ring`; `norm_sq` after `rw [Complex.sq_norm, Complex.normSq_apply]`; `norm_exp` via `have hre := ...; rw [Complex.norm_exp, hre]`; cast face `push_cast` then `all_goals ring` (then `rw [hcast, Complex.ofReal_re]`); a statement-match `example` after every theorem |

| `ZeroSumMajorantEmitter` | **zero-sum majorant** (SHAPES_AUDIT_48H section 2 rank 2; C 3.1 + B N5): a family `f : ℂ → ℂ` supported on the nontrivial zeros is summable through a finite ordinate window `\|Im ρ − a\| < h` plus the local-count tail `m(ρ)·C/(1 + \|γ_ρ\|²)` (the island atom `RvMBridgeXi.zeroBoundAt`). Per instance the kernel content is ONE strip inequality `N/D ≤ C/(1 + \|γ_ρ\|²)` on `h ≤ \|Im ρ − a\|` (`D` ∈ {`normSq ρ`, `(Im ρ − a)²`, `1 + (Im ρ − a)²`}, `h` ∈ {0,1,2}, centre a rational or a polynomial in declared real parameters such as `Im s`), cleared to an EXACT nonnegative Bernstein/Polya combination of `Re ρ`, `1 − Re ρ`, `(Im ρ − a)² − h²`, parameter squares and declared squares (found by the audit's `w² → h² + t` shift + odd-part removal + degree elevation; exact sympy, no LP). Faces `_strip`, `_le` (pointwise `‖f ρ‖ ≤ zeroBoundAt a h ([K·]C) b ρ` from the named hypotheses `hzero`/`hwin`/`hshape`, optional prefactor `K ≥ 0`) and `_summable`; mode **tail_envelope**: `‖∑'_S f‖ ≤ E·∑' w` (rational or symbolic `E`) and the rate companion `e^{2λφ} ≤ e^{2(λ−1)P}e^{2φ} ∧ e^{2(λ−1)P} ≤ 1` at a rational `P < 0`. **Dogfooded** on the rvm_bridge island: E6Bridge19 `zbound`, E6Bridge18 `polBound`, E6Bridge15 `liBound` and E6Bridge12 `tail_bound_window` regenerate under new names with kernel cross-checks against the originals (`examples/rvm_bridge/lean/Probes/Dogfood_zero_sum_majorant.lean`, design doc `docs/EMITTER_ZERO_SUM_MAJORANT_DESIGN_2026-09-22.md`). Refuses `C < 0` / a non-positivity `C` or `N`, a failed Polya check (FALSE with a located rational witness -- the `h = 0`, `1/\|ρ\|²` phantom -- or OBSTRUCTED), `h` outside {0,1,2}, a non-ordinate window, a conditional support fact, `ordinate_sq` with `h = 0`, a term list that is not the residual, `P ≥ 0` / `E < 0`, floats, colliding names | strip: `hz.2.1`/`hz.2.2` + `pow_le_pow_left₀` + `sq_abs` + `div_le_div_iff₀`, the certificate as `have key : C*D − N*G = Σ c_α·P_α := by ring`, one `mul_nonneg` term per summand, `linarith only [key, t…]`; `_le`: `RvMBridgeXi.norm_le_zeroBoundAt` + `mul_le_mul_of_nonneg_left`; `_summable`: `Summable.of_norm_bounded` + `RvMBridgeXi.summable_zeroBoundAt`; envelope: `norm_tsum_le_tsum_norm` + `tsum_le_tsum` + `tsum_subtype_le` + `tsum_mul_left`; rate: `Real.exp_add` + `Real.exp_le_exp` + `Real.exp_le_one_iff` |
| `MobiusTangentCellEmitter` | **tangent-line cells with a Mobius term**: `a + b x + Σ κᵢ log(αᵢ + βᵢ x) + σ/(B + A x) ≤ 0` on a rational interval (κᵢ > 0), given in template form or as two sides `lhs ≤ rhs` (exact `sp.apart` split). Per cell and rational tangent point the concave logs are replaced by their tangents (rational `H ≥ log u` from the log Taylor box + `log 2` bounds), the Mobius term is kept (σ ≥ 0, convex) or linearised (σ < 0, concave), and the convex majorant is checked at the two cell endpoints; bisection generator, one theorem per cell, union by a `le_or_gt` chain (emitted Lean, which the Lean kernel checks when you build it). **Dogfooded**: the [2/1] Pade bound `log(1+x) ≤ x(6+x)/(6+4x)` on `[1/4, 1]`, the log-mean bound on `[1/10, 1/2]`, a synthetic concave-Mobius instance (`examples/mobius_tangent_cell/`, design doc `docs/EMITTER_MOBIUS_TANGENT_CELL_DESIGN_2026-09-29.md`). Refuses κ < 0 (convex log), sign changes of a log argument or of `B + A x`, more than one simple pole, non-affine log arguments, floats, tampered cells/tilings, and false or order-≥2-tight claims at the bisection cap | `Real.log_le_sub_one_of_pos` + `Real.log_div` (log tangent); `Real.abs_log_sub_add_sum_range_le` + `Real.log_two_{lt,gt}_d9` + backwards `Real.log_mul`/`log_div` (log constant); `field_simp; ring` + `div_nonneg` (Mobius tangent); Cauchy-Schwarz chord `nlinarith` (convex endpoint); `norm_num` + `linarith` per cell; `rcases le_or_gt` union |
| `GapBudgetMultiplicityEmitter` | **tangent-price gap-budget pruning** of a multiset optimisation (`Phi = sum w(k) [+ c log(sum y / M)]`, `c > 0`, under `sum ell = M`): gaps `gamma(k) >= 0` and the budget `sum gamma <= theta = C - B` against a benchmark give caps `count k <= floor(theta_hi / g_k)`, exclusions, a convexity-certified tail and a decided knapsack. Gap/budget bounds via `enclosure_tree`. **Dogfooded** on the classical max-product partition (`N = 3t, 3t+2, 3t+4`, uniform in `t`) plus a concave toy (`examples/gap_budget_multiplicity/`, design doc `docs/EMITTER_GAP_BUDGET_MULTIPLICITY_DESIGN_2026-09-29.md`). Refuses a non-log or convex concave part, a claimed bound the fold does not imply, a negative or unprovable gap, a parameter-dependent or negative `theta`, an uncertified tail, a benchmark inconsistent with its own caps, floats | `Multiset.sum_map_sub` + `Real.log_le_sub_one_of_pos` tangent + `Multiset.filter_eq'` split + `nlinarith` cap + `decide` knapsack over `List.range` |
| `SingleCrossingLadderEmitter` | **single crossing of consecutive members of a parametric family, increasing breakpoints, and the best-member ladder**: for log-sums `F_j(x) = Σ κᵢ(j) log(1 + βᵢ(j) x)` on `[0, X]` or `[0, ∞)` (all tied at `x = 0`), proves that `F_j` and `F_{j+1}` cross EXACTLY ONCE, at a point of a rational bracket (or that `F_{j+1}` dominates), that the brackets increase, and that on `(λ_{j-1}, λ_j)` the member `F_j` is the UNIQUE maximum of the window. `D_j' = N_j / P_j` with `N_j` a polynomial whose single sign change `+ → -` is certified by Bernstein/Taylor cells plus a crossing cell with `N_j' < 0`; bracket values from `enclosure_tree` log atoms (Taylor only). **Dogfooded** on the arm ladder of the matching sum (arms 1..7, `λ_3..λ_6` to 1e-5) plus a synthetic bounded instance (`examples/single_crossing_ladder/`, 133 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain (the floor is the oldest Lean the trust policy accepts, listed in the trust document linked above); design doc `docs/EMITTER_SINGLE_CROSSING_LADDER_DESIGN_2026-09-30.md`). Refuses a wrong breakpoint bracket, a double crossing (two sign changes of `N`), a dominated pair after a crossing, overlapping brackets, a log argument not positive on the domain, `N(0) = 0`, identical members, floats. Scope: the finite window of members only | `hasDerivAt_logSum`/`hasDerivAt_polyEval` (list induction); `exists_hasDerivAt_eq_slope` (monotone pieces); `intermediate_value_Ioo'` (the crossing); `field_simp; ring` (`D' P = N`); `linarith` over Bernstein products per cell; `norm_num` + `linarith` over log atoms; `Nat.le_induction` (ladder) |
| `FactoredEndpointEnclosureEmitter` | **an inequality through a singular endpoint**: `0 ≤ F(l, x)` on CLOSED boxes `[A, B] × [C, D]` touching `l = s`, where `F` vanishes to order `k` and the quotient `F/(l − s)^k` (the quantity of interest) has no interval enclosure. `F` is rational plus `log(1 + u_i)` atoms, `D F = N0 + Σ κ_i log(1 + u_i)` with `D > 0`; each atom is replaced by a Taylor polynomial whose remainder has the needed SIGN on all of `[0, ∞)` (`transcendental_enclosure` face `log_taylor`, reused, not duplicated), giving `Q ≤ D F`; `Q = (σ(l − s))^k H` exactly; `H ≥ 0` per box of a bisection cover by exact tensor Bernstein coefficients, endpoint boxes included. One generic lemma `factored_endpoint_core`; quotient corollary `0 ≤ F/t^k` off the endpoint. **Dogfooded** (classical/synthetic): `(1/l) log(1 + l) ≤ 1` and the sharp `l − log(1 + l) ≥ (117/250) l²` on `[0, 1/10]`, `(1 + l)^−2 ≥ 1 − 2l + 3l² − 4l³` on `[0, 1]`, synthetic `l(x − l)² + l²x ≥ 0` on `[0, 1/2] × [1/8, 1]`, and the [2/1] Padé bound `log(1 + l) ≤ l(6 + l)/(6 + 4l)` on `[0, 1/3]` (the order-≥2-tight case `mobius_tangent_cell` refuses) (`examples/factored_endpoint_enclosure/`, 54 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc `docs/EMITTER_FACTORED_ENDPOINT_ENCLOSURE_DESIGN_2026-10-01.md`). Refuses floats, non-log functions (no `sin`/`exp` enclosure), a log not linear in the cleared numerator, an endpoint inside the domain, a wrong `k` (no exact division), a wrong-parity Taylor order, a sign-changing log coefficient or denominator, a mismatched supplied `H`, and an uncertified cofactor (FALSE with a located rational point, or OBSTRUCTED) | core: `pow_nonneg` + `mul_nonneg_iff_of_pos_left`; `_fac`: `ring`; per box: `linarith` over Bernstein products `(l−a)^i(b−l)^(p−i)(x−c)^j(d−x)^(q−j)`, `field_simp; ring` for `D F`, `FEELogTaylor.upper_n`/`lower_n` + `mul_nonneg`; union: `le_total` along the bisection tree; log Taylor: `geom_sum_mul_neg` + `HasDerivAt.fun_sum` + `exists_hasDerivAt_eq_slope` |
| `AnchoredMonotoneExtensionEmitter` | **anchored monotone extension of a parametric tree recursion**: for `T_b(λ) = (∏ T_c(λ))·g(λ, A_b)`, `y_b = h(λ, A_b)` on finite rooted trees, `A_b = ∏ y_c` (product mode) or `Σ y_c` (sum mode), `g`, `h` rational in `(λ, A)`, and a normalizer `N(λ, n) = ψ(λ)^(ρn)`: proves (1) the DERIVATIVE PRELUDE, `T_b` positive and differentiable on `λ ≥ λ0` with the log-derivative `D_b` given by an explicit recursion and proved equal to `d/dλ log T_b`; (2) `λ D_b ≤ n_b c(λ)` (`c = ρλψ'/ψ`) by a TWO-ROW inductive invariant (target row plus an auxiliary row `λD + μ·λE ≤ nc + κ` on the message log-derivative `E`), whose per-node content is finitely many polynomial inequalities in `(λ, A[, k])` (node positivity, the weight window `0 ≤ m ≤ μ`, one cleared residual per row), so `T_b / N(λ, n_b)` is ANTITONE on `λ ≥ λ0`; (3) the ANCHORED EXTENSION `T_b(λ) ≤ N(λ, n_b)` for all `λ ≥ λa` from an anchor at `λa ≥ λ0`, the anchor either a node check `g(λ0, A)^q ≤ ψ(λ0)^p` (`ρ = p/q`) or a hypothesis passed through. Every obligation is an exact product-basis (Taylor on a half-line, Bernstein on `[0, 1]`) certificate with bisection. **Dogfooded** on the classical hard-core (independent-set) recursion, `Z_b(λ)/(1+λ)^n` antitone and `Z_b(λ) ≤ (1+λ)^n` on `[0, ∞)` (also through `ρ = 1/3`), and a synthetic matching-type sum recursion with normalizer `(1+λ)^n` on the threshold half-line `[1, ∞)`, anchor as hypothesis (`examples/anchored_monotone_extension/`, 136 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain. At the pinned toolchain this emitter's text does not build (measured 2026-12-17); it is not counted as checked there until it does; design doc `docs/EMITTER_ANCHORED_MONOTONE_EXTENSION_DESIGN_2026-10-01.md`). Refuses a too-small normalizer (negative control, with a located exact violation), a node polynomial not positive, a product-mode message above 1, `μ ≤ 0`, a failed anchor node check, an anchor below `λ0`, `λ0 < 0`, `ρ ≤ 0`, foreign symbols, floats | generic: `hasDerivAt_p2` (list induction, chain rule along `t ↦ (t, A t)`), `HasDerivAt.fun_div`/`fun_finsetProd`/`fun_sum`, `hasDeriv_rec` + `hasDerivAt_log_T` (tree induction), `invariant` (two-row convex combination, `resid_of_Q` by one `field_simp; ring`), `antitoneOn_of_hasDerivWithinAt_nonpos` + `interior_Ici`, `Real.rpow_def_of_pos` / `Real.exp_le_exp`; per instance: evaluation lemmas by `simp; push_cast; ring`, one `linarith` over product-basis facts per obligation cell, `le_or_gt` splits |
| `SelfInversiveRigidityEmitter` | **equal-modulus real-rootedness** (MIRRORMERE R3, n=2): for Gaussian-rational `c₁,c₂` with `\|c₁\|²=\|c₂\|²` EXACTLY, the two-frequency sum `c₁e^{iλ₁x}+c₂e^{iλ₂x}` is real-rooted — reverse-Dyson rigidity forced by an equal-modulus condition on the coefficients. Applies the in-island `Quasicrystal.twoFreq_realRooted_iff`. Refuses unequal modulus (negative control — every zero then off the real line), a zero coefficient, or `λ₁=λ₂` | `Complex.norm_def` + exact rational `normSq` equality (`norm_num`) fed into `twoFreq_realRooted_iff.mpr` |
| `WindingBoxZeroEmitter` | **Arb-trust-class winding-number box certificate** for a zero (the `turing_band` sidecar trust class): the zero count of an analytic `f` on a rational-cornered box by the argument principle. The default backend is the segment-enclosure method of `arb_winding` (f and f' enclosed in Arb balls on every boundary segment, adaptive bisection, refusal past a depth limit). Until 2026-10-14 the default sampled f only at boundary nodes, which made the count a heuristic despite rigorous ball values. Ships **no kernel theorem** — a `.cert.json` sidecar (box, `method`, subdivision, precision, winding integer, the backend's `trust_class`) + a documentation stub honestly stating the trust boundary. Self-check RE-RUNS the winding at doubled precision + subdivision; refuses a claimed count the argument principle does not support (negative control). **Correction (2026-12-11, B-4):** the default backend counts the zeros of the Davenport-Heilbronn function only, and the stub does not name the function; a backend registered under another name carries the `method` and `trust_class` its registrant gives it, which nothing checks. | none (Arb sidecar + doc stub; `nthm=0`) |
| `TypedCavityInductionEmitter` | **a finite type table is an inductive invariant of a branching (tree) recursion over every finite rooted tree**: for `y = h(m, R)`, `l = Σ l(c) + g(m, R)`, `R = Σ y_c` (rational `h`, `g`), types are predicates on (child count `m`, message sum `R`) -- consecutive degree groups, each split into `R`-bins -- each with a bound `B` and a message interval (an exact atom pins its message), and the claim is `l(b) ≤ B[type b]` and `ylo[type b] ≤ y(b) ≤ yhi[type b]` for every tree (or every tree of child count `≤ D`), plus `l ≤ max B` and an optional JOIN that closes `K` trees at a root (`Σ l + gJ(Σ y) ≤ C`). The infinitely many parent steps reduce to three devices: **enumeration** for `m ≤ M_enum` over every multiset of child types (point cells by `norm_num`, interval cells by exact Bernstein coefficients, bisected), a **tangent band** for `M_enum < m ≤ M_tail` (a certified linear majorant of `g` makes the multiset sum separable: one inequality `m μ_m + a_m ≤ B` per degree and bin), and an **analytic tail** for every `m > M_tail` (a two-variable certificate in `u = m - K0` and `R`, then `m μ_T ≤ K0 μ_T`). **Dogfood**: the Balister-Bollobás-Gerke half-tree recursion (2) for the generalized Randić index `R_{-1}` (J. Graph Theory 56 (2007)), types by root degree, table `c_d` of their (4)-(5), at the published `β_3 = 7/27` and `β_4 = 139/528` -- their Lemma 4 and, via the join, Theorem 6 `R_{-1}(T) ≤ β_Δ n + (β_Δ + Δ c_Δ)/(Δ-1)` (`5/27` for `Δ = 3`, `73/528` for `Δ = 4`), restated for `R_{-1}` itself in a hand-written companion -- plus a synthetic instance that exercises bins, interval messages, the band and the tail (`examples/typed_cavity_induction/`, 585 + 11 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc `docs/EMITTER_TYPED_CAVITY_INDUCTION_DESIGN_2026-10-01.md`). Refuses a table some step violates (with the exact point), a failing base, non-partitioning degree groups or bins, a tail with `μ_T > 0` or `ymin < 0`, more than 8 types, floats. v1 is rational only (parameter boxes with Taylor enclosures are v2) | core: structural `induction` + `step_of_counts` (`Finset.sum_fiberwise`: assignments to count vectors) + `separable_bound`; per multiset: nested `interval_cases` dispatch, `norm_num` point cells, `field_simp` + `ring` identity and `linarith` over Bernstein products per interval cell; per bin: `if_pos`/`if_neg` type-map lemmas; tail: `mul_le_mul_of_nonpos_right` and two-variable product facts `(m-K0)^j (R-s)^i (t-R)^(d-i)` |
| `ConcavePooledInductionEmitter` | **a bound on a branching (tree) recursion by a concave witness checked at the pooled mean**: for `y_v = h(m, R)`, `l(v) = Σ l(c) + g(m, R)`, `R = Σ y_c` (rational `h`, `g`), proves `l(b) + α·|b| ≤ U(y_b)` on EVERY finite rooted tree (or every tree of child count `≤ M`). `U` is concave piecewise-linear, represented in Lean as the MINIMUM of its affine pieces, so Jensen at the pooled mean is a generic sum-of-minima lemma; one generic induction theorem over `PTree` (carried `U` / pooling `V ≥ U` supported abstractly). Obligations: strictly decreasing slopes, the base, per `m = 1..M` and per cell of `R` one polynomial inequality per piece of `U(h)` plus closure `h ∈ I`, each with exact Bernstein coefficients (Taylor on the unbounded tail cell); the **tail** `m ≥ M+1` reduces to ONE variable via `m·b_j ≤ (M+1)·b_j` or `m·b_j ≤ (R/hi)·b_j` for a piece with `b_j ≤ 0`. **Method: concave-witness induction.** **Dogfood**: the classical matching message `y = Z(T−u)/Z(T)`, proving `Σ_u y_u ≥ (3/5)·|T|` for every rooted tree (sharp constant `1/φ`, the path), plus a paths-only bounded instance and a synthetic m-dependent one (`examples/concave_pooled_induction/`, 134 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc `docs/EMITTER_CONCAVE_POOLED_INDUCTION_DESIGN_2026-09-29.md`). Refuses a non-concave witness (negative control), a failing base, `y_leaf ∉ I`, a denominator not certified positive, a cell with a negative Bernstein coefficient at the subdivision limit (reporting a located exact violation when it finds one), a tail with m-dependent `h`/`g`, `lo < 0` or no `b_j ≤ 0`, a non-covering layout, degree `> 12`, floats. Not the Brualdi–Goldwasser instance. **Extension 2026-10-01**: LEAF-EXEMPT children (`exempt_leaves=True`: leaves enter exactly, Jensen over the non-leaf children only, claim on every non-leaf tree — dogfood `Σ_u (1−y_u) ≥ (27/100)\|T\| − 83/500`, a bound the single leaf violates) and LOG TERMS `κ log(a0 + b1 R)` in `g` (per-cell tangent majorant, mobius_tangent_cell Taylor-box constants); design doc `docs/EMITTER_EXTENSIONS_BUNDLE_DESIGN_2026-10-01.md` | per cell: `field_simp` + `ring` identity to `N/D`, `linarith` over the Bernstein products `(R−s)^i (t−R)^(d−i)`; per piece `le_minPieces` + `fin_cases`; steps/tail: `le_or_gt` cell split + `linarith`; `interval_cases m`; core: `induction` + `Finset.sum_le_sum` + `minPieces_jensen` |
| `AffineHullDominanceEmitter` | **the exact maximum over all trees on n vertices of a positive multilinear tree recursion** (vector states; bundle + child bilinear `T`, planting `P_c`, root covector `F_k`, all nonnegative): for every `n = 2..N` proves `IsGreatest {pi T : T.size = n} M_n` and that every maximizer has every branch state and partial bundle state on the kept hull points. The certificate is convex-hull pruning per class (size, child count): the kept points and, for every candidate in the checker's own enumeration, a `kept i` or `dom w` witness (rational convex weights, componentwise domination strict somewhere); one `decide +kernel` on `Cert.Valid`. The generic exchange induction states domination in DUAL form (every nonnegative covector is at least as large at some kept point), so each recursion step is a covector pull-back. **Dogfood**: the Randic-weighted matching sum `sum_M prod_{uv in M} 1/(deg u deg v)` for n <= 14 (`M_14 = 9477/512`), one plus the Randic-type edge sum (3-dimensional, n <= 12, with ties), and a synthetic recursion (`examples/affine_hull_dominance/`, 199 theorems axiom-clean, `lake build` about 1 min, at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc `docs/EMITTER_AFFINE_HULL_DOMINANCE_DESIGN_2026-09-30.md`). Refuses floats, shape errors, any failing sign condition, a non-strict root covector with maximizers requested, N outside [2, 16], an oversized class. Completeness of the maximizer list up to isomorphism is generator-side, not a kernel theorem | generic: `inv_bundle`/`inv_branch` + `kept_bundle`/`kept_branch` (mutual structural induction on `RTree`), `mul_dom`/`mul_sdom_left`/`mul_sdom_right`/`plant_dom`/`plant_sdom` via `dot_mul_left`/`dot_mul_right`/`dot_plant`, `pi_le`, `kept_of_pi_eq`, `isGreatest_pi`; per instance: `decide +kernel` on `Rec.Signs`, `Cert.Valid`, the root bounds and the listed maximizers |
| `CustomAssemblyEmitter` | escape hatch for a hand-designed assembly | your skeleton |
| `RobinGrowthEmitter` | **RH Face 2 (temperedness).** A rung of Robin's theorem (RH ⟺ σ(n) < e^γ·n·log log n for all n > 5040): the exact divisor sum σ(n) and the caller's rational `Llo` (meant as a lower bound on the transcendental RHS `R = e^γ·n·log log n`; not computed or checked here), carried as hypothesis `hR : Llo ≤ R`, give `(σ(n):ℝ) < R` for a free real `R`; defines `robin_neg_refutes` (Lean text no code here writes into a file). Refuses `n ≤ 5040` or `Llo ≤ σ(n)`; a `Llo` above the true `R(n)` is not refused. A finite rung, NOT RH | `lt_of_lt_of_le (by norm_num) hR` — the exact `(σ:ℝ) < Llo` by `norm_num`, chained through the hypothesis `hR` |
| `BaezDuarteEmitter` | **RH Face 6 (spectral / approximation).** A rung of the Báez-Duarte / Bagchi criterion: RH ⟺ d²_N → 0 for `d²_N = inf_c ‖1 − Σ_{k=2}^N c_k·g_k‖²_{L²(0,1)}`, `g_k(x) = {1/(kx)} − {1/x}/k` (equivalence: Báez-Duarte, Rend. Lincei 14 (2003) 5–11, arXiv:math/0202141; Bagchi, Proc. Indian Acad. Sci. (Math. Sci.) 116 (2006) 137–146, arXiv:math/0607733, Thm 2 in H²(Re s > 1/2), restated in this L²(0,1) form as Thm 7 and in weighted ℓ² as Thm 1). Each `g_k` is the constant `{n/k}` on `(1/(n+1), 1/n]`, so an explicit rational coefficient vector has form value `Q(c) = Σ_n (1 − Σ c_k{n/k})²/(n(n+1)) ≥ d²_N`; the head `n < Y` is summed in exact rationals rounded up term by term and the tail `[0, 1/Y]` is bounded by its period mean, giving a certified rational upper bound `Uexact ≥ Q(c)`; `dN2 ≤ Uexact` is the hypothesis `hval`, giving `dN2 ≤ U` (`U ≥ Uexact` a readable rounded-up cap). Coefficients solve the normal equations on the exact (digamma) Gram, so `U_2..U_7` = 0.30685, 0.09575, 0.06595, 0.03632, 0.03621, 0.02439 are computed (mpmath) to be within 10⁻⁹ of the true d²_N; only the upper bound is certified, except at N = 2, where the gap is certified two-sided (`d²_2 = 1 − ln 2` exactly, `U_2` exceeds it by 6.25·10⁻¹²). The certified caps U_N are non-increasing in N (tested over every rung). Ships `bd_neg_refutes`, generic in `dN2`; instantiate it only with this family's d²_N. **Before 2026-10-14** the family was `{1/(kx)}`, k ≥ 2, without the `−{1/x}/k` term. On `(1/2, 1)` every `{1/(kx)} = 1/(kx)`, so that family's whole span is `C/x` there, and `d²_N ≥ min_C ∫_{1/2}^1 (1 − C/x)² dx = 1/2 − (ln 2)² ≈ 0.019547` for every N, unconditionally. That floor is why its old "RH ⟺ d²_N → 0" label was false: d²_N cannot tend to 0 whether or not RH holds. Its bounds were valid upper bounds on that quantity, but loose and not monotone; no kernel theorem was false. Refuses `U < Uexact` or `k < 2`. A finite rung, NOT RH | `le_trans hval (by norm_num)` — the certified form value carried as hypothesis, `Uexact ≤ U` closed by `norm_num` |
| `LehmerPairEmitter` | **RH Face 5 (de Bruijn–Newman / criticality).** A certified *Lehmer pair* — two consecutive ζ-zeros anomalously close (Face 5: RH ⟺ Λ ≤ 0, Λ ≥ 0 by Rodgers–Tao): from Arb-certified ordinates (`hardy_z_zeros`) the exact rational quality `δ²·C_n` (`C_n` = neighboring-zero curvature) is emitted as `quality_short ≤ qcap < 1`, the anomalous-closeness signature. Ships the WIP Λ-bound skeleton `lehmer_lambda_bound_wip` (the CNV Λ-lower-bound constant is UNVERIFIED this pass, carried as hypothesis, no numeric kernel claim) + `lehmer_neg_refutes`. Refuses a non-Lehmer pair (quality ≥ 1) or `qcap` below the quality / ≥ 1. **Correction (2026-12-11, B-4):** the ordinates are the midpoints of `hardy_z_zeros` enclosures (their widths are not used, and that module calls its output hints only); the emitted theorem is one inequality between two rational literals and names no zero; the emitter ships neither `lehmer_lambda_bound_wip` nor `lehmer_neg_refutes` (two separate functions return them). | `by norm_num` on the exact-rational quality inequality; the Λ-bound WIP skeleton is `le_trans hround hCNV` |
| `BagchiRecurrenceEmitter` | **RH Face 4 (recurrence).** A finite recurrence observation (Bagchi 1981: RH ⟺ ζ strongly recurrent in the strip): over a finite rational σ×t grid (the strip `1/2 < Re s < 1` is not enforced) and a shift τ, the grid-max `M = max_grid |ζ(s+iτ) − ζ(s)|` (each per-point deviation an Arb `acb.zeta` `abs_upper` bound, the ball built at the exact rational point) satisfies `M ≤ ε`; `M` carried as hypothesis `hdev` about a free real `dev`, `ε` a readable rounded-up cap. Defines `bagchi_recurrence_refutes` (Lean text no code here writes into a file). Arb-trust class; scope = max over the GRID (continuous sup needs a modulus argument, documented not claimed). Refuses `ε < M` or an empty grid. A finite observation, NOT RH | `le_trans hdev (by norm_num)` — the Arb grid-max carried as hypothesis, `M ≤ ε` closed by `norm_num` |

| `ExpLaurentIdentityEmitter` | **RH Face 4 <-> Face 1 dictionary bookkeeping.** An identity in `Real.exp d` and `Real.exp (-d)` -- amplitude sums `e^d + e^(-d)` (a `2 cosh` channel), one-sided clearances `e^d - 1` / `1 - e^(-d)`, their products and squares -- certified as an EXACT reduction of `lhs - rhs` modulo the single relation `e^d * e^(-d) = 1` in `Q[y, z]`; the quotient (cofactor) is the load-bearing certificate. Refuses a nonzero remainder (the motivating case: the clearances' SUM is `2d + O(d^3)`, NOT the amplification excess -- QC_RECURRENCE section 6's own corrected mistake) and refuses a cofactor-0 plain ring identity (that shape is `IdentityEmitter`'s). Unconditional, zeta-free; dictionary bookkeeping, NOT an analytic theorem and NOT a step toward RH | `have hrel : Real.exp d * Real.exp (-d) = 1 := by rw [<- Real.exp_add]; norm_num` then `linear_combination (cofactor) * hrel` |

*Candidate (not-yet-built) shapes were tracked in emitter roadmaps that stayed
in the development repository with the research that motivated them (`telperion/docs/EMITTER_ROADMAP_*.md`
there: the 2026-08-21 BG / P=NP backlog and two 2026-09-02 sweeps). The two
sweeps found the corpus close to saturated; what remains is the 08-21 backlog and
a few fold-in sub-modes (`HodgeRiemann`→`psd_form`, `DiscreteConcavity`→`logconcave`).*

Under the positivity shapes sits an automatic search: the Pólya engine
(`polya_lift` — multiply through by `(1+Σxᵢ)^N`, recursively subdivide the box,
solve the rationalizable subset by SOS) turns "true but not obviously in Pólya
form" into a certificate on its own, and `diagnose` tells you which case you are
in — certifiable, not-yet-Pólya (with remedy hints), or actually false (with an
exact rational counterexample).

## The trust model

**The generator is untrusted by design; the Lean kernel is the sole trusted
component.** A defective certificate becomes a compile failure, never a false
theorem — so the correctness guarantee is *independent* of how the certificate
was found. That is the load-bearing inversion: instead of trying to make the
generator trustworthy (hopeless for a heuristic search or an LLM), Telperion
makes its trustworthiness irrelevant. Finding a certificate is hard and can be
delegated to anything; *checking* one is a cheap, mechanical kernel computation.
The exact-arithmetic self-checks exist only to catch mistakes *before* you burn
a CI round-trip — not to establish truth. The corollary is that the engine's
size does not matter for soundness. Its core is dependency-light (sympy is the
only required dependency), but it is no longer small: it is over a hundred
thousand lines of Python. A referee needs to trust none of them, only the
kernel and the statement.

**Why this matters for LLM-generated mathematics.** The defining failure of a
language model let loose on math is the confident *hallucination* — a
plausible-looking lemma, proof step, or numeric claim that is simply wrong, and
wrong in a way that survives casual review precisely because it *reads*
correctly. Telperion structurally forecloses that failure. An LLM (or any
heuristic search) may *propose* a certificate; it can never produce a false
theorem, because the only thing that counts as success is a witness the Lean
kernel re-checks from scratch. A hallucinated sum-of-squares decomposition, a
wrong Handelman multiplier, a fabricated constant — each becomes a red
`lake build`, not an accepted result. The failure mode is downgraded from
"silent false theorem" to "loud rejection," and the component doing the
rejecting is a small, fixed kernel that neither knows nor cares that an LLM wrote
the input — so the guarantee holds no matter how unreliable the generator is.
Hallucination is *contained*, not merely discouraged: the model may be as wrong
as it likes on the inside of the kernel boundary, and nothing false gets out.
(What the kernel does *not* police is whether you asked the right question — a
valid proof of a vacuous or mis-stated goal is still valid. That gap is the job
of the vacuity guard below, the Comparator's independent statement check, and
plain honesty about what you set out to prove.)

**The one thing the kernel cannot catch — vacuity.** The kernel rejects a
*false* theorem, but a *true-but-vacuous* one (`X = X`, `0 ≤ 0`) compiles green
while proving nothing — the defect lives in the *statement*, not the proof.
`nonvacuity.py` is Telperion turned on its own output: `emit()` refuses a
reflexive emitted statement (`check_nonvacuous`), and the identity emitters
additionally require the certificate to be *load-bearing* — corrupting the
certificate must break the claim (`assert_certificate_sensitive`). A family that
deliberately emits reference identities opts out with
`LeanProfile(allow_reflexive=True)`.

## Independent verification — the Comparator (a second opinion)

The kernel tells you *this is valid Lean*; `nonvacuity.py` tells you *the
statement isn't hollow*. But both still rest on a single implementation — Lean's
own kernel and elaborator — and neither can independently confirm that the proof
Telperion emitted proves the statement you actually *meant*. So Telperion can
hand its output to a **second opinion**: the
[Comparator](https://github.com/leanprover/comparator) from OpenAI's
[ten-proofs](https://github.com/openai/ten-proofs), an independent judge for Lean
proofs.

You give the Comparator two modules — a **challenge** (the intended statement) and
a **solution** (Telperion's emitted proof) — and it exports both with
`lean4export` and checks three things the ordinary build cannot:

- **Statement identity.** The solution must prove *exactly* the challenge
  statement, not something weaker — a generator-*independent* form of the vacuity
  guard: the reference statement is authored apart from the certificate, so a
  drifted or hollowed emission is caught by a type mismatch.
- **An axiom whitelist.** A per-theorem, machine-checked `#print axioms` — it
  admits only the axioms you list (the clean `[propext, Quot.sound,
  Classical.choice]`) and rejects anything else, including the axiom
  `native_decide` leaves (a generated `_native.native_decide.ax_*` on current
  toolchains, `Lean.ofReduceBool` on older ones), not merely `sorryAx`.
- **A second, non-Lean kernel.** With `enable_nanoda`, the exported proof is
  replayed through [nanoda](https://github.com/ammkrn/nanoda_lib) — a kernel
  written from scratch in Rust — *in addition to* Lean's own. A soundness bug
  would now have to fool two independently-implemented kernels.

`telperion.comparator` is the bridge. It turns an `EmitResult` into a Comparator
challenge config and scaffolds the challenge module for you:

```python
from telperion import (challenge_for_result, render_challenge_scaffold,
                       write_challenge_config)

res = emit(certify(fam), profile, [emitter], validation, file_name="MyFam.lean")
cfg = challenge_for_result(res, profile, challenge_module="MyFamChallenge")
write_challenge_config(out / "MyFam.comparator.json", cfg)
(out / "MyFamChallenge.lean").write_text(
    render_challenge_scaffold(res, profile, module_name="MyFamChallenge"))
```

Sharded (multi-file) emits get one config per shard via
`sharded_challenge_configs(...)`. A worked example, with challenge, solution and
Comparator config, lives in [`examples/bernoulli/lean`](examples/bernoulli/lean/).
In the development repository, the `telperion-comparator.yml` workflow builds it against pinned Mathlib
and runs both kernels on it. This repository's own CI
([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs the Python test
suite only; it does not build Lean yet.

**The missions judge, and the pinned second kernel.** The missions framework
uses the same Comparator to judge a campaign's proved results.
`python -m telperion.missions.judge --island <island>` writes, for each proved
node in a registry, a bridge module that states the registered statement
verbatim and proves it with the artifact's theorem, plus a Comparator config
that admits only the three standard axioms and turns nanoda on (the details are
in [`missions/judge/README.md`](missions/judge/README.md)). nanoda is pinned to
one reviewed commit, the hash in [`NANODA_REV`](NANODA_REV). One exception is
built in: a node whose certificates are too heavy for a hosted runner under
nanoda (`heavy_certificates = true`) is judged by the Lean kernel alone in
hosted CI, and it stays proved only with a passing local re-judge with nanoda
on, which `telperion mission rejudge-record` records together with that pinned
revision. The campaigns themselves, with their judge bundles and records, live
in the research repositories, not here.

Two honest notes. First, for verifying *your own* output the sandbox isn't the
point (the kernel replay is), so CI wraps the judge in a shim that sidesteps a
`--`-stripping quirk in landrun's argument parser; a real
[bubblewrap](https://github.com/containers/bubblewrap)-backed sandbox is provided
for the case that actually needs it — judging *untrusted third-party* solutions.
Second, when a statement genuinely can't be re-stated independently (a capstone
whose statement is *about* your own structures), the Comparator runs in
self-check mode — you still get the axiom whitelist and the second kernel, just
not independent statement authorship.

The full reference — the bridge API, the v4.32.0 pins, the sharded path, and the
landrun/nanoda operational notes — is [`docs/COMPARATOR.md`](docs/COMPARATOR.md).

The same machinery also judges libraries we didn't write. An **island** is an
external Lean library (AxiomMath's RiemannJensen and ZetaZerosV2, so far)
registered at one exact commit in `islands/<name>/`, together with the archived
evidence of a sandboxed replay: Comparator with nanoda, the negation probe and the
statement fingerprint. `telperion island check` re-judges that evidence every time,
and a lab may only build on an island that comes back `verified`. The replays
themselves never run on the owner's machine. How that works, what `verified` does
and doesn't promise, and where the two current islands stand are all in
[`docs/ISLANDS.md`](docs/ISLANDS.md).

## The workflow (enforced, not advisory)

```
define -> certify() -> validate -> emit() -> lake build (your CI) -> freeze()
              |            |          |
   CertificationError   loud assert   refuses without BOTH the CertifiedFamily
   names every failing  failure       witness AND a green ValidationReport
   (cell, corner)
```

There is no API path from a family definition to Lean text that skips
certification, and `emit()` refuses a red validation report. Emitted files are
stamped with the tool version and a SHA-256 input hash (canonical serialization
of every instance's expressions, the Lean profile, the templates, and the
emitters' own code — timestamps excluded), so `--check` / `diff_frozen()`
detects any drift byte-for-byte. Of an emitter's own code the hash covers the
class source: a change inside an emitter's class moves it. A module-level helper
function or constant that the class uses is not covered, unless it reaches the
file through the profile or the templates; a change there can leave the hash as
it was, and the byte-for-byte check still reports it as drift.

Before you burn a CI round-trip, `emit()` also runs two local gates: a
structural lint (unfilled holes, unbalanced delimiters, duplicate names) and a
**soundness lint** (`telperion lint-lean`) that refuses the "green build ≠
proved" classes — `sorry`/`admit`, smuggled `axiom`, empty `:= by`, missing
type ascription, `Prop := True` trivial stubs.

## Five-minute example

```python
import sympy as sp
from telperion import (GridSpec, InequalityFamily, LeanProfile,
                        DirectPolyaEmitter, ValidationReport, certify, emit)

u = sp.Symbol("u", nonnegative=True)
fam = InequalityFamily(
    name="Demo",
    symbols=(u,),
    grid=GridSpec([("a", [1, 2, 3])]),                       # one theorem per a
    lean_name=lambda pt: f"demo_a{pt['a']}",
    target=lambda pt: (pt["a"] + u) / (u + 1) - sp.Rational(pt["a"]) / (u + 2),
)
res = emit(certify(fam), LeanProfile(namespace=("Demo",)),
           [DirectPolyaEmitter()], ValidationReport(checks=(("spot", True),)))
print(res.files["Demo.lean"])          # emitted Lean (the kernel checks it when you build it), one theorem per a
```

`telperion init myproof` scaffolds a complete new project — a family template, a
pinned Lean+Mathlib shell, a drift manifest, and a CI workflow — so you can go
from an idea to a CI-checked theorem without wiring any of it by hand. In this
repository, [`examples/bernoulli/`](examples/bernoulli/) is the end-to-end
reference: Bernoulli's inequality, through the core engine, from family to
frozen Lean. (The older `toy_box` reference example stayed in the development repository.)

## Extending it

New kind of statement? Write an emitter. An `Emitter` is a small class that
turns a certified instance into Lean text; it inherits the entire pipeline —
enforcement, provenance hashing, drift net, soundness lint, byte-stability, and
all three agent surfaces — for free. The fifty-plus emitters in the table above
are the working examples: the newest were added by modelling each emitted proof
on a lemma already proven in the corpus, then verifying with a single
`lake build`. `docs/TACTIC_CONTRACT.md` documents the exact Mathlib tactics the
default templates assume; `docs/METHODOLOGY.md`, the discipline. Candidate
shapes still on the roadmap are listed in the development repository's `telperion/docs/EMITTER_ROADMAP_*.md`.

## Honest scope — what it is and isn't

Telperion is a **certificate compiler, not an autoformalizer.** It proves what
reduces to certified inequalities, identities, valuations, brackets, positivity
certificates, and finite case analysis — a broad and growing class, but not
*every* Lean theorem. It will not invent a structural induction or a clever
lemma for you; it turns "I'm confident this concrete inequality / identity /
bound / certificate holds" into machine-checked Lean, fast and byte-reproducibly.
When a target is *outside* its shapes it says so — `diagnose` triages any refusal
into `FALSE` (with an exact rational counterexample), `NOT_POLYA` (with remedy
hints), or `CERTIFIABLE` — rather than emitting a plausible-but-wrong proof.

The same discipline applies to the research that uses it, but that research is
not described here. Each consumer repository (see
[Where the research lives](#where-the-research-lives)) states its own results,
with its own scope notes and its own list of what is and is not proved. The
project names what it cannot do rather than paper over it.

## Search, when you don't know the certificate yet — `telperion.evolve`

An optional AlphaEvolve/OpenEvolve-style layer that *searches* for a certificate
when you can't write one by hand: it evolves candidate certificate genomes,
scored by the same exact `hunt → certify → parsimony → lake build` cascade, with
a hybrid mutator (a local open-source LLM proposes shapes; structured operators
refine). The trust model is unchanged — the loop only *proposes*; every survivor
still passes the identical kernel gate, and nothing is auto-frozen. It runs
LLM-free out of the box (structured search); the LLM arm is an opt-in extra.

## As a certificate backend for an LLM/RL prover — `telperion prove`

Beyond the family workflow, Telperion exposes a **single-goal front door**:
hand it one goal string (`0 ≤ <expr>` over given symbols) and it routes the
goal through a kind-router to the right emitter and returns an aux lemma as
emitted Lean, which the Lean kernel checks when you build it — deterministic, CPU-cheap, and honest on failure (exact triage:
FALSE with a rational counterexample, or NOT_POLYA with hints). This is the
trust model applied to an LLM prover's inner loop: the model proposes the
subgoal, Telperion returns either a discharge as emitted Lean, which the Lean kernel checks when you build it, or a clean refusal,
and it never fabricates a proof — so the certificate-shaped fraction of the
model's reasoning inherits the no-false-theorem guarantee for free. The
integration seam is one JSON request/response (`telperion.tactic::discharge`);
with `kernel=True` (contract version 2) it also runs the Lean kernel check of the
goal, and only `kernel_checked: true` in its answer is a kernel result. The
lift harness (`telperion.lift`) and certifiable benchmark (`telperion.benchmark`)
measure what the backend adds. The worked integration example
(`examples/backend_integration/`, with a sketched Lean `telperion_discharge`
tactic frontend) and the frontier-prover gap analysis stayed in the development repository. A
companion `audit` verb (the proof-auditor) re-screens any Lean
text for the "green build ≠ proved" classes.

### CI: the `emitter-kernel` workflow

The `emitter-kernel` workflow checks, on every change to the files it depends on and once a week, that the
three routes of `telperion prove --kernel` (DirectPolya, SOS, rational SOS) produce certificates that the
Lean kernel accepts and ties to the asked statement. It runs 17 fixed goals
(`tests/fixtures/k0b_c9_ma_corpus.json`), and one constant goal, `0 ≤ 1/2`, for which it also asserts the
route (the first, DirectPolya): that is said of that goal only, and of no other output of the route. It runs
them in one pinned environment: Lean v4.35.0 and Mathlib v4.35.0 at
revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Each run also plants two wrong certificates and expects
both refused: a wrong numerator does not build, and a weakened certificate builds and is refused as not
tied.

In the same environment the job also builds, as single texts, the true and the forged twin of each of the 58
negative-control adapters, and the 11 committed frozen example files (not the examples' own projects, which
pin Lean v4.32.0). It records each text's md5 beside its outcome. In its first run (51483672985, at commit
5d9c9767): 57 true twins built and one did not (census row 02); all 58 forged twins failed to build, 56 of
them at their own claim and 2 elsewhere (rows 01 and 02), which are not counted as controls; all 11 frozen
files built. One of the 56 (row 17) first stops on a tactic left with no goal; its second error, in the same
theorem, refuses the forged bound. These builds tie no text to a statement: a forged twin that fails shows
that the build refused it, nothing more. A goal outside the 17 and the constant goal is checked only when you
run `telperion prove --kernel` on it.
For the true twins of 11 of those adapters it also records check-built's vacuity reading in a separate table
(`l2_readings.tsv`); it records only, and no rung reads it yet.
A green run means these 17 goals and the constant goal `0 ≤ 1/2` were kernel-checked at that commit in that environment and tied to their asked statements, and that the constant goal took the first route, DirectPolya: for that goal only, saying nothing of the route's other outputs; of the other texts it builds, it means only what the paragraph above says.

## Using it from LLM agents

Three surfaces, all on the same enforced workflow:

- **CLI** — `telperion <verb>`: `init` (scaffold a project), `certify`, `probe`,
  `prove` (the single-goal backend), `diagnose`, `verify` (regenerate +
  byte-diff the drift net), `lint-lean` (the soundness gate), `audit` (the
  proof-auditor), `audit-closure` (the kernel-level dependency-closure census of
  a built theorem), `freeze-manifest` / `verify-manifest` (pin a Lake project's
  source state around a verdict-of-record run; see
  [`examples/closure_audit/`](examples/closure_audit/)), `benchmark`, plus analysis (`margins`, `ties`, `hunt`,
  `relax`, `sharpen`) and reporting (`latex`, `ledger`, `status`, `package`,
  `export-certs`, `recheck`). Every string-taking surface parses through a
  token whitelist — sympy's evaluating parser never sees raw input.
- **MCP server** — `pip install -e ".[mcp]"` from a checkout, then
  `claude mcp add telperion -- telperion-mcp`. Tools mirror the workflow
  (`polya_probe`, `certify_family`, `emit_family`, `diff_family`,
  `read_manifest`); there is no path to Lean that skips certification.
- **Claude Code plugin / skill** — the development repository's `telperion/claude-plugin/` bundles
  the MCP registration with a skill that teaches an agent the discipline (probe
  first, never hand-edit emitted files, never skip validation, compile in CI,
  diff on every change). It has not moved to this repository yet.

## Install

```bash
pip install -e .            # the engine — sympy only
pip install -e ".[dev]"     # + pytest, to run the tests
```

`sympy` is the only core dependency; `import telperion` and the whole
certify→emit pipeline need nothing else. Optional extras: `mcp` (agent server),
`sdp` (cvxpy, for the SOS emitter), `flint` (faster arithmetic), `graph`
(networkx and numpy, for the graph modules). The `telperion.evolve` search layer
needs no extra — it is pure-stdlib, and its optional LLM arm simply talks to a
local [Ollama](https://ollama.com) server if one is running. The `bg` and
`rh_jensen` extras serve the research labs, which now live in the development repository; the engine
does not need them.

## Origin

Telperion was extracted clean-room from the Brualdi–Goldwasser (1984)
Laplacian-ratio proof campaign in Arda, where the pattern first produced
thousands of CI-green Mathlib theorems, most batches first-try green. Later
research in Arda drove the engine well past that origin, first the
analytic-number-theory work and then the proof-complexity work (sum-of-squares
refutations and pseudo-expectation duality). Each contributed new certificate
shapes, and that is how the catalog grew to the size it is today.

For most of that time the problem-specific research code sat next to the engine
as opt-in "labs", kept out of `import telperion` by a boundary test. With this
repository the labs are gone from the tree altogether, and
[`tests/test_engine_boundary.py`](tests/test_engine_boundary.py) checks that no
engine module imports one.

The methodology — untrusted generator, trusted kernel, numeric-first discipline,
provenance-and-drift — is written up in [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md).


## License

The engine is source-available under the
[Business Source License 1.1](LICENSE): free for academic research, teaching,
and evaluation; commercial production use requires a license from the Licensor;
each version converts to Apache-2.0 three years after release. Emitted Lean
certificates are excluded from the Licensed Work — your outputs are yours. The
examples and documentation in this repository are Apache-2.0 (code) /
CC-BY-4.0 (documents). [`LICENSING.md`](LICENSING.md) gives the split file by
file. Engine contributions require the [CLA](CLA.md).
