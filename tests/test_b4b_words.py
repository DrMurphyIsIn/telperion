"""B-4b PART W (note v0.1 section 1, v0.2 section 2): the second words step over the RH-program families, written
FIRST.

Each row names the OLD words and the NEW words. It asserts first that every old phrase is gone ("old words present"
is the reason a row fails on today's text), then that every new phrase is there. Rows: docstrings (DOC, by
`__doc__`), comments (SRC, from the source with comment markers removed), Telperion's own README and docs lines
(FILE), emitted texts (EMIT, rendered from a small fixture), the self-test's printed line (PRINT), registry entries
(REG) and the stamped header (HDR). Controls: the emitted theorem lines (they do not change), the header of a kind
outside B-4b's sets, and P-Q4 (the five kinds recorded for B5). Each row prints "MEASURED <id>: ..." where it
measures something.
"""
from __future__ import annotations

import ast
import importlib
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace

import pytest
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]


def _norm(text: str) -> str:
    return " ".join(text.split())


class _NK:
    """A new phrase that is B-4's conditional line for these hypotheses, compared through the claims table."""

    def __init__(self, hyps: str):
        self.hyps = hyps


def _resolve(phrase):
    if isinstance(phrase, _NK):
        from telperion.trust.claims import nonkernel_line
        return nonkernel_line("conditional", hyps=phrase.hyps)
    return phrase


def _old_then_new(where: str, text: str, olds, news):
    t = _norm(text)
    for old in olds:
        assert _norm(old) not in t, f"old words present in {where}: {old!r}"
    for new in news:
        new = _resolve(new)
        assert _norm(new) in t, f"new words missing in {where}: {new!r}"


class _V:
    def __init__(self, *instances):
        self.instances = list(instances)


def _inst(payload, name="t"):
    from telperion.certify import CertifiedInstance
    return CertifiedInstance(point={}, lean_name=name, corners=(), payload=payload)


def _prof():
    from telperion.lean import LeanProfile
    return LeanProfile(namespace=("X",))


def _lines(rel):
    return (ROOT / rel).read_text(encoding="utf-8").splitlines()


def _src_text(rel):
    """The file's text with each line's leading comment marker (`#:` or `#`) removed, so a comment wrapped over
    several lines reads as one sentence."""
    out = []
    for ln in _lines(rel):
        s = ln.strip()
        if s.startswith("#:"):
            s = s[2:]
        elif s.startswith("#"):
            s = s[1:]
        out.append(s)
    return "\n".join(out)


# --------------------------------------------------------------------------------------------------------- DOC rows
# (id, module under telperion, dotted qualname or "" for the module docstring, old phrases, new phrases)
DOC = [
    ("W-1", "emit_zero_free_region", "", ["Zero-free-region assembly emitter."],
     ["Region-constant arithmetic for the elementary zero-free-region route (the emitted theorem names no zeta "
      "function)."]),
    ("W-2", "emit_zero_free_region", "", [],
     ["The emitted theorem is this arithmetic step for five real numbers: the four bounds are its hypotheses "
      "`hprod`, `hpole`, `hstrip`, `hcauchy`."]),
    ("W-3", "emit_zero_free_region", "", ["the kernel-checked `zeta_zero_free_poly_of`"],
     ["the `zeta_zero_free_poly_of` lemma of ZeroFreeElementary.lean (a file outside this package)"]),
    ("W-4", "emit_zero_free_region", "emit_zero_free_region_lean", ["Emit the kernel-ready region-assembly lemma"],
     ["Return the Lean text of the region-arithmetic lemma (nothing here builds it; no Emitter, dispatch or adapter "
      "calls this function)."]),
    ("W-7", "emit_zero_free_cosine", "", ["Zero-free-region nonnegative-cosine-polynomial emitter."],
     ["Nonnegative-cosine-polynomial emitter: the emitted theorem is the polynomial inequality `0 ≤ p(x)` on "
      "`[−1, 1]` (no θ, no F, no ζ)."]),
    ("W-8", "emit_zero_free_cosine", "", ["is the Mossinghoff–Trudgian constant R_0 = 5.5734…"],
     ["is given in the literature as R_0 = 5.5734… (quoted here; nothing in this module computes or uses it)."]),
    ("W-9", "emit_zero_free_cosine", "",
     ["F (the zero-free-region analytic content), reduces to x = cos θ", "emits kernel-ready Lean of the form"],
     ["it computes the cosine cone data and F in Python (neither enters the Lean)",
      "returns Lean text (not built here) of the form"]),
    ("W-11", "emit_zero_free_cosine", "ZeroFreeCosineEmitter", ["(the zero-free-region content)"],
     ["none of which the theorem mentions"]),
    ("W-14", "emit_mt_cosine", "", ["Mossinghoff–Trudgian-style OPTIMAL nonnegative-cosine polynomials"],
     ["(found by a local numeric search; not shown optimal)"]),
    ("W-15", "emit_mt_cosine", "", ["the verified degree-4 optimum that beats the VP slice"],
     ["one degree-4 polynomial, MT_DEG4, from a seeded local search then rounded, whose F exceeds the VP slice's at "
      "degree 4 (a float comparison)"]),
    ("W-16", "emit_mt_cosine", "",
     ["UNTRUSTED emitter ships Lean the kernel re-checks", "is its verified rational output"],
     ["returns Lean text for the kernel to check when someone builds it (nothing in this package calls it or builds "
      "it)", "is its rounded rational output, checked admissible in Python"]),
    ("W-17", "emit_mt_cosine", "mt_cosine_cert_lean", ["is asserted here and surfaced in the docstring"],
     ["the Lean doc comment is the caller's `doc` text, not generated"]),
    ("W-19", "mt_optimize", "", ["the pipeline that DISCOVERS a region-improving"],
     ["a seeded local search (SLSQP) for a nonnegative-cosine polynomial with larger F at a given degree"]),
    ("W-20", "mt_optimize", "", ["is admissible and beats the de la Vallée-Poussin slice"],
     ["its F, compared as floats, exceeds the de la Vallée-Poussin slice's at the same degree"]),
    ("W-21", "mt_optimize", "", ["the shipped certificate is exact rational and kernel-checked"],
     ["the certificate text is exact rational Lean, which nothing in this package builds"]),
    ("W-22", "mt_optimize", "optimize_cosine",
     ["that BEATS the de la Vallée-Poussin", "`beats_vp` is guaranteed True on a successful return."],
     ["whose F, compared as floats, exceeds the de la Vallée-Poussin",
      "`beats_vp` is True on every successful return: it records that float comparison, nothing more."]),
    ("W-23", "emit_li_positivity", "", ["from a rigorous positive rational lower bound on the coefficient."],
     ["from a positive rational `lo` the caller supplies as a lower bound on the coefficient (nothing here computes "
      "or checks it)."]),
    ("W-24", "emit_li_positivity", "",
     ["is an EXTERNAL numeric input (Arb / mpmath interval arithmetic on ξ's Taylor coefficient at 0)",
      "The kernel proves only the trivial"],
     ["is an EXTERNAL input: `lo` is the caller's number (meant to come from interval arithmetic on ξ's Taylor "
      "coefficient at 0; nothing here computes or checks it)",
      "The emitted theorem's own step is only the trivial `0 ≤ lo ⟹ 0 ≤ coeff` (Lean checks it only when someone "
      "builds the text);"]),
    ("W-25", "emit_li_positivity", "_exact_rational", ["The heuristic path is kept only for strings."],
     ["Any other input (a string, a Decimal, a sympy Float, ...) is refused (TypeError), not converted (B-4b, "
      "GQ-17)."]),
    ("W-26", "emit_li_positivity", "LiPositivityLadderEmitter", ["(the Arb enclosure enters as hypothesis `hlo`)"],
     ["positive rational `lo` given by the caller (the fact `lo ≤ coefficient` is the hypothesis `hlo`)."]),
    ("W-30", "emit_weil_form_enclosure", "",
     ["`telperion.weil_form_eval` computes an outward-rounded RATIONAL enclosure"],
     ["An evaluator outside this package (`weil_form_eval`, a lab module; it is not in telperion) is meant to "
      "compute"]),
    ("W-31", "emit_weil_form_enclosure", "", ["checked rather than assumed"],
     ["ASSUMED through the box hypothesis `henc` (the box is the caller's), not checked here."]),
    ("W-32", "emit_weil_form_enclosure", "", ["that block is POSITIVE DEFINITE (Sylvester)"],
     ["so this does not show the block positive definite."]),
    ("W-33", "emit_weil_form_enclosure", "",
     ["Certified: a finite, kernel-checkable consequence of one Arb enclosure."],
     ["Emitted: Lean text for a finite consequence of one enclosure, the enclosure being the hypothesis (no Lean "
      "runs here)."]),
    ("W-34", "emit_weil_form_enclosure", "WeilFormEnclosureEmitter",
     ["positive-definiteness of a 2x2 Weil-Gram block"],
     ["the two Sylvester inequalities for the real parts of a 2x2 Weil-Gram block (not positive definiteness of the "
      "complex block)."]),
    ("W-37", "emit_window_form_floor", "",
     ["are multiprecision / interval-arithmetic outputs (Zhu uses mpmath"],
     ["are the caller's numbers: in the paper they are multiprecision outputs (mpmath with the gmpy2 backend at 50 "
      "digits); nothing in this package computes them."]),
    ("W-38", "emit_window_form_floor", "", ["runs through FOUR NAMED, UNDISCHARGED analytic hypotheses"],
     ["runs through ONE hypothesis of each emitted theorem, `hred : WindowFloor L (raw floor)`"]),
    ("W-39", "emit_window_form_floor", "", ["are recorded in the prelude as the discharge targets"],
     ["They are neither proved nor stated in the emitted prelude"]),
    ("W-40", "emit_window_form_floor", "", ["RE-DERIVES the two finite constants rather than trusting them"],
     ["checks the two DECLARED finite constants against an exact re-derivation"]),
    ("W-41", "emit_window_form_floor", "", ["Certified: a finite, kernel-checkable rational inequality"],
     ["Emitted: Lean text for a finite rational inequality (no Lean runs here)"]),
    ("W-42", "emit_window_form_floor", "WindowFormFloorData",
     ["re-derived and checked rather than trusted", "are the Arb/mpmath enclosures"],
     ["checked against an exact re-derivation within `const_tol` (the caller's field); the declared ones go into "
      "the Lean.", "are the caller's numbers (meant to be Arb/mpmath enclosures; nothing here computes them;"]),
    ("W-43", "emit_window_form_floor", "window_form_floor_prelude_lean", [],
     ["It quantifies over every complex-valued Weil test supported in `[-L, L]`, which is more than Theorem 1.1's "
      "'every real even f'"]),
    ("W-45", "emit_window_form_floor", "WindowFormFloorEmitter", ["carried as NAMED, UNDISCHARGED hypotheses"],
     ["carried as ONE undischarged hypothesis, `hred`"]),
    ("W-51", "emit_psd_form", "", ["Positive-definite quadratic-form emitter"],
     ["Positive-SEMIdefinite quadratic-form emitter (the theorem is `0 ≤ xᵀMx`; positive definiteness is never "
      "stated)"]),
    ("W-52", "emit_lfunction_product", "",
     ["This emitter COUPLES the nonneg-cosine", "emits kernel-ready Lean specialized to `riemannZeta`"],
     ["This emitter checks a cosine tuple's nonnegativity in Python",
      "The cosine certificate does not enter the Lean: the coupling is in comments only."]),
    ("W-53", "emit_lfunction_product", "",
     ["The VALUE-ADD is", "A non-(3,4,1) admissible tuple still CERTIFIES"],
     ["no Lean step uses the gate.", "no L-product bound is stated, proved or emitted for it"]),
    ("W-54", "emit_lfunction_product", "LFunctionProductCertificate",
     ["A verified nonneg-cosine / Fejér-admissible tuple + its L-product bound."],
     ["A nonneg-cosine / Fejér-admissible tuple, checked exactly in Python; its L-product bound is stated in Lean "
      "only for (3,4,1)"]),
    ("W-55", "emit_lfunction_product", "LFunctionProductEmitter",
     ["only reliable, kernel-verified tactics", "A non-(3,4,1) admissible tuple is CERTIFIED"],
     ["a fixed `rw`/`simp only`/`exact` wrapper with no search (nothing here builds it)",
      "has no L-product theorem and is NOT emitted"]),
    ("W-58", "emit_zero_sum_majorant", "",
     ["(the support fact must be the `zeroMult_eq_zero_of_not_nontrivial` rewrite, never a conditional claim)"],
     ["It is a label checked by equality, nothing more"]),
    ("W-60", "emit_zero_sum_majorant", "ZeroSumMajorantEmitter", ["the Lean kernel is the arbiter"],
     ["the Lean kernel decides when the text is built, and nothing here builds it."]),
    ("W-62", "emit_robin_growth", "", ["Each n verified is a finite, kernel-checkable shadow"],
     ["Each n is a finite instance, emitted as Lean text that nothing here builds, of temperedness"]),
    ("W-63", "emit_robin_growth", "", ["a rigorous rational LOWER bound ``Llo``"],
     ["a rational ``Llo`` the CALLER supplies as a lower bound",
      "but nothing on the certify path calls it or checks ``Llo`` against it."]),
    ("W-64", "emit_robin_growth", "", ["is an EXTERNAL numeric input (the Arb enclosure)"],
     ["is an EXTERNAL input (the caller's number; not checked here)"]),
    ("W-65", "emit_robin_growth", "", ["bound placed above the true R(n) must be refused."],
     ["A ``Llo`` above the true R(n) is NOT refused"]),
    ("W-66", "emit_robin_growth", "RobinGrowthCert", ["a rigorous rational lower bound ``Llo``"],
     ["the caller's rational ``Llo`` (meant as a lower bound"]),
    ("W-67", "emit_robin_growth", "RobinGrowthEmitter",
     ["the certified RHS carried as hypothesis", "and a certified rational lower bound"],
     ["from the exact σ(n) and the caller's rational ``Llo``"]),
    ("W-72", "emit_bagchi_recurrence", "",
     ["Each certified finite recurrence observation is a kernel-checkable shadow of this face."],
     ["Each finite recurrence observation is emitted as Lean text (not built here) about a free real `dev`."]),
    ("W-76", "emit_bragg_floor", "", ["are Arb-enclosed numeric inputs (python-flint)"],
     ["are the caller's numbers — the documented trust seam",
      "but nothing on the certify path calls it or checks the inputs against it."]),
    ("W-77", "emit_bragg_floor", "", ["certifies ONLY the finite, Arb-enclosed rational inequality above"],
     ["states ONLY a finite inequality between three rational literals (n, s₀, Λ and Γℝ do not appear in it)"]),
    ("W-78", "emit_bragg_floor", "BraggFloorEmitter", ["from Arb-enclosed rationals"],
     ["from the caller's three rationals"]),
    ("W-81", "emit_bragg_floor", "bragg_floor_family", ["the Arb-enclosed order-`n` data"],
     ["the caller's order-`n` data"]),
    ("W-82a", "emit_robin_growth", "robin_refutation_atom_lean", ["emitted ONCE per generated file."],
     ["Lean text for a generated file's preamble. No code in this package writes it into a file"]),
    ("W-82b", "emit_baez_duarte", "baez_duarte_refutation_atom_lean", ["emitted ONCE per generated file."],
     ["Lean text for a generated file's preamble. No code in this package writes it into a file"]),
    ("W-82c", "emit_bagchi_recurrence", "bagchi_refutation_atom_lean", ["emitted ONCE per file."],
     ["Lean text for a generated file's preamble. No code in this package writes it into a file"]),
    ("W-83", "emit_bragg_floor", "bragg_below_floor_refutes_rh_lean", ["emitted ONCE per generated file."],
     ["is not in this package."]),
    ("W-85", "emit_bagchi_recurrence", "", ["empty grid / degenerate box is also refused."],
     ["a degenerate box (τ = 0, σ outside (1/2, 1), a one-point grid) is NOT"]),
    ("W-86", "emit_li_positivity", "li_refutation_atom_lean", ["emitted ONCE per generated file."],
     ["No code in this package writes it into a file"]),
    ("W-87", "emit_weil_form_enclosure", "weil_form_prelude_lean", ["emitted ONCE per file."],
     ["No code in this package writes it into a file."]),
    ("W-95", "emit_weil_form_enclosure", "", ["and the kernel proves only its CONSEQUENCE."],
     ["and the emitted theorem's own step is only its CONSEQUENCE (Lean checks it only when someone builds the "
      "text)."]),
    ("W-96", "emit_window_form_floor", "", ["The kernel proves only the finite rational inequality"],
     ["The emitted theorem's own step (checked by Lean only when someone builds the text) is only the finite "
      "rational inequality"]),
    ("W-97", "emit_rayleigh_gram", "", ["a rational fact the Lean kernel closes by ``norm_num``"],
     ["a rational fact that ``norm_num`` closes when the text is built"]),
    ("W-98", "emit_rayleigh_gram", "", ["so the kernel re-does the entire Gram contraction"],
     ["so the proof, when built, re-does the entire Gram contraction"]),
    ("W-99", "emit_rayleigh_gram", "_sum_src", ["so the kernel re-does the contraction by ``norm_num``."],
     ["so ``norm_num`` re-does the contraction when the text is built."]),
    ("W-100", "emit_rayleigh_gram", "RayleighGramEmitter", ["the kernel re-does the contraction and closes the sign"],
     ["the proof re-does the contraction and closes the sign by ``norm_num`` when the text is built."]),
    ("W-101", "emit_robin_growth", "", ["The kernel proves only the trivial chain"],
     ["The emitted theorem's own step is only the trivial chain (Lean checks it only when someone builds the "
      "text)"]),
    # W-102 and W-103: the new phrases changed at GREEN so that each sentence reads whole with its next line (bb's
    # check on W-103); named in the GREEN console.
    ("W-102", "emit_baez_duarte", "", ["The kernel proves only the trivial rounding"],
     ["The emitted theorem's own step is only the trivial rounding ``Uexact ≤ U`` (norm_num; Lean checks it only "
      "when someone builds the text), chaining ``dN2 ≤ Uexact ≤ U``."]),
    ("W-103", "emit_bagchi_recurrence", "", ["The kernel proves only the trivial"],
     ["The emitted theorem's own step is only the trivial ``M ≤ ε`` (norm_num; Lean checks it only when someone "
      "builds the text), chaining ``dev ≤ M ≤ ε`` for a bound variable ``dev``."]),
    ("W-104a", "emit_bragg_floor", "BraggFloorCert", ["all rational (Arb-enclosed)"],
     ["all rational, given by the caller (meant as Arb enclosures; not computed here)"]),
    ("W-104b", "emit_bragg_floor", "bragg_floor_certificate", ["from Arb-enclosed data"],
     ["from the caller's data"]),
    # W-105 and W-107 (with EMIT's W-106): found at GREEN by a wider grep; they ride by bb's review of the staged
    # diff 5c38cca6 (the same fault as w-1 and S-2), rows first.
    ("W-105", "emit_window_form_floor", "window_form_floor_prelude_lean",
     ["The kernel here proves that the rounding is SOUND"],
     ["The emitted theorem's own step is only that the rounding is SOUND (Lean checks it only when someone builds "
      "the text); it proves nothing about the raw constant"]),
    ("W-107", "emit_rayleigh_gram", "", ["the kernel verifies the full"],
     ["the emitted theorem's own step is the full ``cᵀJc − θ·cᵀIc`` and ``cᵀIc`` contractions and their sign (Lean "
      "checks it only when someone builds the text)"]),
]


@pytest.mark.parametrize("rid,mod,qual,olds,news", DOC, ids=[d[0] for d in DOC])
def test_doc(rid, mod, qual, olds, news):
    obj = importlib.import_module(f"telperion.{mod}")
    for part in qual.split(".") if qual else []:
        obj = getattr(obj, part)
    _old_then_new(f"{rid} telperion.{mod}{'.' + qual if qual else ''}.__doc__", obj.__doc__ or "", olds, news)


# --------------------------------------------------------------------------------------------- SRC and FILE rows
# (id, path from the repository root, old phrases, new phrases); SRC reads with comment markers removed
SRC = [
    ("W-10", "src/telperion/emit_zero_free_cosine.py",
     ["Nonnegative-cosine cone data (the zero-free-region analytic content)."],
     ["Nonnegative-cosine cone data (Python only: no Lean statement mentions it)."]),
    ("W-18", "src/telperion/emit_mt_cosine.py",
     ["Verified degree-4 optimum", "Found by maximizing F over the Fejér cone"],
     ["A degree-4 polynomial from a local search (not shown optimal)",
      "Found by a seeded SLSQP search for large F over the Fejér cone"]),
    ("W-28", "src/telperion/certify.py", ["from a certified positive lower bound; feeds"],
     ["from a caller-supplied positive lower bound (hypothesis hlo); feeds"]),
    ("W-49", "src/telperion/certify.py",
     ["Arb-certified Legendre-block floor lam0", "The emitter RE-DERIVES A_L and beta* (the retraction guard)."],
     ["a caller-supplied Legendre-block floor lam0",
      "checks the declared A_L and beta* against their re-derivation within the caller's const_tol"]),
    ("W-59", "src/telperion/emit_zero_sum_majorant.py", ["The only support fact and near set the kind accepts."],
     ["The only support LABEL and near set the kind accepts"]),
    ("W-69", "src/telperion/certify.py", ["Exact σ(n) < certified Arb"],
     ["Exact σ(n) < the caller's lower bound Llo on the RHS (not checked; hypothesis hR)"]),
    ("W-74", "src/telperion/certify.py", ["a certified sup bound"],
     ["the max over a finite rational grid of Arb upper bounds on |ζ(s+iτ) − ζ(s)| is ≤ ε"]),
]

FILE = [
    ("W-88", "README.md",
     ["the nonneg-cosine → L-product lower bound `1 ≤ ∏ₖ ‖ζ(σ+i·k·t)‖^{aₖ}` (`Re s>1`) from a Fejér-admissible cosine "
      "tuple"],
     ["for the `(3,4,1)` tuple only, Mathlib's L-product lower bound",
      "but no L-product bound is stated or emitted for another tuple"]),
    ("W-89", "README.md",
     ["a rigorous rational lower bound `Llo` (flint/Arb)", "chained through the Arb enclosure hypothesis"],
     ["the caller's rational `Llo` (meant as a lower bound on the transcendental RHS",
      "a `Llo` above the true `R(n)` is not refused", "chained through the hypothesis `hR`"]),
    ("W-90", "README.md",
     ["over a compact rational box K (a σ×t grid inside `1/2 < Re s < 1`)", "the certified grid-max `M = max_grid"],
     ["over a finite rational σ×t grid (the strip `1/2 < Re s < 1` is not enforced)",
      "the ball built at the exact rational point", "scope = max over the GRID"]),
    ("W-91", "docs/NEW_EMITTERS_SUMMARY.md", ["`∏ₖ‖ζ(σ+ikt)‖^{aₖ} ≥ 1` from a Fejér-admissible cosine tuple"],
     ["for the (3,4,1) tuple only (Mathlib's lemma); another Fejér-admissible tuple is checked in Python, with no "
      "bound stated"]),
    ("W-92", "docs/NEW_EMITTERS_SUMMARY.md",
     ["flagship `MT_DEG4` beats the VP zero-free slice by 7.4% (F-functional)."],
     ["its F-functional exceeds the VP zero-free slice's by 7.4% (a float measurement of a local search, not a "
      "bound)."]),
    ("W-93", "docs/NEW_EMITTERS_SUMMARY.md",
     ["discovers a VP-beating admissible cosine polynomial at any degree",
      "The F-functional saturates ~0.0286 by degree 4–6. |"],
     ["raises when it finds none",
      "The F-functional saturates ~0.0286 by degree 4–6 (a float measurement of a local search, not a bound)."]),
    ("W-94", "docs/SECOND_PASS_EMITTER_CATALOG.md",
     ["`bragg_floor` certifies finite Bragg amplitudes against an archimedean"],
     ["`bragg_floor` emits inequalities between three caller literals, labelled Bragg amplitudes against an "
      "archimedean"]),
]


@pytest.mark.parametrize("rid,rel,olds,news", SRC, ids=[s[0] for s in SRC])
def test_src(rid, rel, olds, news):
    _old_then_new(f"{rid} {rel}", _src_text(rel), olds, news)


@pytest.mark.parametrize("rid,rel,olds,news", FILE, ids=[f[0] for f in FILE])
def test_file(rid, rel, olds, news):
    _old_then_new(f"{rid} {rel}", (ROOT / rel).read_text(encoding="utf-8"), olds, news)


# ------------------------------------------------------------------------------------------------------- EMIT rows

def _render_zfr():
    from telperion.emit_zero_free_region import ZeroFreeRegionCert, emit_zero_free_region_lean
    return emit_zero_free_region_lean(ZeroFreeRegionCert(sp.Integer(2), sp.Integer(5), sp.Integer(24)), "t")


def _render_zfc():
    from telperion.emit_zero_free_cosine import ZeroFreeCosineEmitter, certify_zero_free_cosine_point
    inst, _ = certify_zero_free_cosine_point(SimpleNamespace(special=("zero_free_cosine", lambda pt: (3, True))), {},
                                             "t")
    return ZeroFreeCosineEmitter().emit_body(_V(inst), None)[0]


def _render_li():
    from telperion.emit_li_positivity import LiPositivityLadderEmitter, li_rung_certificate
    return LiPositivityLadderEmitter().emit_body(_V(_inst(li_rung_certificate(2, sp.Rational(1, 100)))), _prof())[0]


def _weil_cert(shape):
    from telperion.emit_weil_form_enclosure import WeilBox, WeilFormEnclosureCert
    if shape == "positivity":
        boxes = (WeilBox(0, 0, "g", "g", sp.Rational(1, 10), sp.Rational(1, 5)),)
    else:
        boxes = (WeilBox(0, 0, "a", "a", sp.Integer(1), sp.Integer(2)),
                 WeilBox(1, 1, "b", "b", sp.Integer(1), sp.Integer(2)),
                 WeilBox(0, 1, "a", "b", sp.Rational(-1, 10), sp.Rational(1, 10)))
    return WeilFormEnclosureCert(shape=shape, boxes=boxes, max_width=sp.Integer(1), support_radius=sp.Integer(1),
                                 arch_T=100, n_byparts=4)


def _render_weil_pos():
    from telperion.emit_weil_form_enclosure import WeilFormEnclosureEmitter
    return WeilFormEnclosureEmitter().emit_body(_V(_inst(_weil_cert("positivity"))), _prof())[0]


def _render_weil_gram():
    from telperion.emit_weil_form_enclosure import WeilFormEnclosureEmitter
    return WeilFormEnclosureEmitter().emit_body(_V(_inst(_weil_cert("gram_minor"))), _prof())[0]


def _window_cert():
    from telperion.emit_window_form_floor import WindowFormFloorData, window_form_floor_certificate
    return window_form_floor_certificate(WindowFormFloorData(L="1/2", t_sharp=100, comb_mass=0, beta_star=2, lam0=1,
                                                             eps_d=0, eps_b=0, n_modes=68, const_tol=10))


def _render_window():
    from telperion.emit_window_form_floor import WindowFormFloorEmitter
    return WindowFormFloorEmitter().emit_body(_V(_inst(_window_cert(), "w")), _prof())[0]


def _render_window_prelude():
    from telperion.emit_window_form_floor import window_form_floor_prelude_lean
    return window_form_floor_prelude_lean()


def _render_rg():
    from telperion.emit_rayleigh_gram import RayleighGramEmitter, rayleigh_gram_certificate
    cert = rayleigh_gram_certificate([[10, 0], [0, 1]], [[1, 0], [0, 1]], [1, 0], 4)
    return RayleighGramEmitter().emit_body(_V(_inst(cert)), _prof())[0]


def _lfp(a):
    from telperion.emit_lfunction_product import lfunction_product_certificate
    return lfunction_product_certificate(a)


def _render_lfp():
    from telperion.emit_lfunction_product import LFunctionProductEmitter
    return LFunctionProductEmitter().emit_body(_V(_inst(_lfp([3, 4, 1]))), _prof())[0]


def _refusal_lfp():
    from telperion.emit_lfunction_product import LFunctionProductEmitter
    with pytest.raises(ValueError) as e:
        LFunctionProductEmitter().emit_body(_V(_inst(_lfp([6, 8, 2]))), _prof())
    return str(e.value)


def _render_robin():
    from telperion.emit_robin_growth import RobinGrowthEmitter, robin_growth_certificate
    return RobinGrowthEmitter().emit_body(_V(_inst(robin_growth_certificate(10080, F(40000)))), _prof())[0]


def _render_baez():
    from telperion.emit_baez_duarte import BaezDuarteEmitter, baez_duarte_certificate
    cert = baez_duarte_certificate({2: F(1, 2)}, delta=F(1, 1000))
    return BaezDuarteEmitter().emit_body(_V(_inst(cert)), _prof())[0]


def _render_bagchi():
    from telperion.emit_bagchi_recurrence import BagchiRecurrenceCert, BagchiRecurrenceEmitter
    cert = BagchiRecurrenceCert(tau=F(3), sigma_range=(F(3, 5), F(7, 10)), t_range=(F(10), F(12)), n_grid=9,
                                M=F(1, 10), eps=F(1, 5))
    return BagchiRecurrenceEmitter().emit_body(_V(_inst(cert)), _prof())[0]


def _render_bragg():
    from telperion.emit_bragg_floor import BraggFloorCert, BraggFloorEmitter
    cert = BraggFloorCert(n=3, s0=sp.Integer(2), cutoff=100, bragg_lo=sp.Integer(1), tail_hi=sp.Rational(1, 10),
                          floor_hi=sp.Rational(1, 2))
    return BraggFloorEmitter().emit_body(_V(_inst(cert)), _prof())[0]


EMIT = [
    ("W-5", _render_zfr, ["Zero-free-region assembly for `ζ`", "and the rate is `Re s > 1 - c/|t|^5`"],
     ["Region-constant arithmetic at `σ = 2 - β` for five real numbers (no ζ appears)",
      _NK("hprod, hpole, hstrip, hcauchy")]),
    ("W-12", _render_zfc, ["zero-free-region nonnegative-cosine polynomial P(θ)=(1+cos θ)^3."],
     ["the polynomial inequality 0 ≤ p(x) on [−1,1]; p is the Chebyshev form of P(θ)=(1+cos θ)^3, a reduction made "
      "in Python only (no θ, F or ζ in the theorem)."]),
    ("W-27", _render_li,
     ["witnessed by the certified lower bound lo=1/100", "(the Arb enclosure of ξ's Taylor coefficient) is a "
      "HYPOTHESIS"],
     ["IF hlo: lo ≤ that coefficient, with lo=1/100 the caller's number (nothing here computes or checks it).",
      _NK("hlo")]),
    ("W-35", _render_weil_pos, ["is Arb-enclosed in", "the kernel derives only the consequence 0 < weilForm."],
     ["IF henc puts the pairing of g's autocorrelation in", "nothing here evaluates the pairing.", _NK("henc")]),
    ("W-36", _render_weil_gram, ["i.e. the block is POSITIVE DEFINITE", "cross-correlation pairing is Arb-enclosed"],
     ["That is not positive definiteness of the complex", _NK("h00, h11, h01")]),
    ("W-44", _render_window_prelude,
     ["/-- The window floor predicate (Zhu eq. 1, written with the registry's E8 vocabulary). -/"],
     ["It ranges over every complex-valued Weil test in [-L, L], more than the paper's real even f."]),
    ("W-46", _render_window, ["RE-DERIVED by the emitter and never trusted"],
     ["FINITE constants as DECLARED by the caller, each within the caller's tolerance const_tol of its exact "
      "re-derivation"]),
    ("W-47", _render_window, ["certified least-eigenvalue floor"],
     ["is the caller's number (meant to be an Arb / mpmath least-eigenvalue floor for the leading Legendre block; "
      "nothing here computes it)"]),
    ("W-50", _render_rg, ["an explicit rational vector certifies a rigorous lower bound"],
     ["Read as λ_max(J,I) ≥ (cᵀJc)/(cᵀIc) > θ only when I is positive definite, which is neither checked here nor "
      "stated."]),
    ("W-56", _refusal_lfp, ["is admissible and CERTIFIED"],
     ["is admissible (its cosine polynomial is checked nonnegative), but no L-product bound exists for it here"]),
    ("W-57", _render_lfp, ["-- Coupled to DirichletCharacter.norm_LFunction_product_ge_one"],
     ["the cosine tuple and its witness above are checked in Python and do not enter the proof."]),
    ("W-68", _render_robin, ["the certified Arb lower bound (the trust seam)"],
     ["the caller's number (nothing here computes or checks it; hR is the trust seam).", _NK("hR")]),
    ("W-84", _render_robin, ["Kernel proves (σ:ℝ) < Llo"],
     ["The theorem's own step is (σ:ℝ) < Llo (norm_num on exact literals); ≤ R is the hypothesis hR."]),
    ("W-71", _render_baez, ["Kernel proves d²_N ≤ Uexact ≤ U (norm_num)."],
     ["The theorem's own step is Uexact ≤ U (norm_num); dN2 ≤ Uexact is the hypothesis hval, and dN2 is a free real "
      "in the theorem.", _NK("hval")]),
    ("W-73", _render_bagchi, ["Certified grid-max |ζ(s+iτ) − ζ(s)| ≤ M"],
     ["over the 9 grid points only (Arb acb_zeta upper bounds, computed here), carried as hypothesis hdev about a "
      "free real dev; M ≤ ε = 1/5 is the theorem's own step.", _NK("hdev")]),
    ("W-79", _render_bragg, ["Trust seam: braggLo/tailHi/floorHi are Arb (python-flint) enclosures"],
     ["the theorem compares three rational literals, floorHi=1/2 ≤ braggLo=1 − tailHi=1/10;",
      "nothing here computes or checks them."]),
    ("W-106", _render_window, ["What the kernel DOES prove is that the published rounding is"],
     ["The theorem's own step is only that the published rounding is sound (Lean checks it only when someone builds "
      "the text)."]),
]


@pytest.mark.parametrize("rid,render,olds,news", EMIT, ids=[e[0] for e in EMIT])
def test_emit(rid, render, olds, news):
    _old_then_new(f"{rid} rendered by {render.__name__}", render(), olds, news)


# (renderer, a theorem or proof line each emitted text keeps unchanged)
EMIT_KEEP = [
    (_render_zfr, ["theorem t {β γ Zσ Zσt Zσ2t : ℝ}", "nlinarith [h1]", "field_simp; ring"]),
    (_render_zfc, ["theorem t : ∀ x : ℝ,", "rw [hid]; linarith"]),
    (_render_li, ["theorem t (hlo : (", "le_trans (by norm_num : (0:ℝ) ≤", "li_criterion_rh_iff"]),
    (_render_weil_pos, ["theorem t (g : ℝ → ℂ) (_hg : WeilExplicit.IsWeilTest g)", "box_pos henc (by norm_num)"]),
    (_render_weil_gram, ["theorem t (g0 g1 : ℝ → ℂ)", "box_minor_pos h00 h11 h01"]),
    (_render_window, ["(hred : WindowFloor (", "windowFloor_of_le hred (by norm_num)", "eq. (2)", "Lemma 3.1",
                      "eqs. (6) and (12)", "block floor", "2608.24827", "Arb"]),
    (_render_window_prelude, ["def WindowFloor (L lam : ℝ) : Prop :=", "theorem windowFloor_of_le"]),
    (_render_rg, ["theorem t : ", ":= by norm_num", "conjecture1_proved = False"]),
    (_render_lfp, ["theorem t {x : ℝ} (hx : 0 < x) (y : ℝ) :", "DirichletCharacter.norm_LFunction_product_ge_one"]),
    (_render_robin, ["theorem t (R : ℝ) (hR : (", "lt_of_lt_of_le (by norm_num) hR", "5040"]),
    (_render_baez, ["theorem t (dN2 : ℝ) (hval : dN2 ≤ (", "le_trans hval (by norm_num)", "d²_N → 0", "Bagchi"]),
    (_render_bagchi, ["theorem t (dev : ℝ) (hdev : dev ≤ (", "le_trans hdev (by norm_num)", "GRID", "Bagchi"]),
    (_render_bragg, ["theorem t : (", ":= by norm_num", "CONDITIONAL",
                     "taylorCoeff_companion_bragg_of_exhaustion_limits", "conjecture1_proved = False"]),
]


@pytest.mark.parametrize("render,keep", EMIT_KEEP, ids=[k[0].__name__ for k in EMIT_KEEP])
def test_control_emitted_theorem_lines_are_kept(render, keep):
    text = render()
    for k in keep:
        assert k in text, (render.__name__, k)


# ------------------------------------------------------------------------------------------------------ PRINT row

def test_print_w6_self_test_line(capsys):
    from telperion import emit_zero_free_region
    emit_zero_free_region._self_test()
    last = capsys.readouterr().out.splitlines()[-1]
    print(f"MEASURED W-6: {last!r}")
    assert last != "emit_zero_free_region self-test: OK", f"old words present: {last!r}"
    assert last == ("emit_zero_free_region self-test: Python checks passed (the region arithmetic and substrings of "
                    "the Lean text); no Lean ran")


# -------------------------------------------------------------------------------------------------------- REG rows
REG = [
    ("W-29", "LiPositivityLadderEmitter",
     ["from a certified positive lower bound (hypothesis hlo = the Arb enclosure, the trust seam)"],
     ["from a caller-supplied positive lower bound lo"]),
    ("W-48", "WindowFormFloorEmitter",
     ["The certificate is IDENTITY-CARRYING", "are NAMED, UNDISCHARGED Lean hypotheses"],
     ["The certificate CHECKS ITS DECLARED CONSTANTS", "they stand behind the ONE hypothesis hred"]),
    ("W-70", "RobinGrowthEmitter", ["the exact σ(n) and the certified lower bound Llo ARE the statement"],
     ["the exact σ(n) and the caller's lower bound Llo (not checked against R(n)) ARE the statement"]),
    ("W-75", "BagchiRecurrenceEmitter", ["hypothesis hgrid"],
     ["carried as hypothesis hdev : dev ≤ M about a free real dev"]),
    ("W-80", "BraggFloorEmitter", ["braggLo/tailHi/floorHi are Arb (python-flint) enclosures"],
     ["nothing in the theorem ties them to Λ, Γℝ or n"]),
]


@pytest.mark.parametrize("rid,key,olds,news", REG, ids=[r[0] for r in REG])
def test_reg(rid, key, olds, news):
    from telperion.emitter_sensitivity import REGISTRY
    _old_then_new(f"{rid} REGISTRY[{key!r}].reason", REGISTRY[key].reason, olds, news)


def test_reg_w13_zero_free_cosine_is_not_claimed_wired():
    """GQ-7: the registry's `checked_in` claims a wired check the module never calls; wired_sensitive_emitters,
    which reads the source, already excludes it."""
    from telperion.emitter_sensitivity import REGISTRY, wired_sensitive_emitters
    s = REGISTRY["ZeroFreeCosineEmitter"]
    print(f"MEASURED W-13: checked_in={s.checked_in!r} wired={'ZeroFreeCosineEmitter' in wired_sensitive_emitters()}")
    assert "ZeroFreeCosineEmitter" not in wired_sensitive_emitters()
    assert s.checked_in is None, f"old field present: checked_in={s.checked_in!r}"


def test_control_reg_w13_the_wired_set_is_the_same():
    """Before and after W-13 the set of wired emitters is the same (the field change moves no emitter)."""
    from telperion.emitter_sensitivity import wired_sensitive_emitters
    got = wired_sensitive_emitters()
    print(f"MEASURED W-13c: {len(got)} wired")
    assert "ZeroFreeCosineEmitter" not in got and "ZeroSumMajorantEmitter" in got


# -------------------------------------------------------------------------------------------------------- HDR rows

def _nk_header():
    from telperion.trust.claims import nonkernel_line
    return "   " + nonkernel_line("header", n_theorems="1", n_checks="1") + "."


@pytest.mark.parametrize("kind", ["robin_growth", "zero_sum_majorant"])
def test_hdr_w61_header_for_a_b4b_kind(kind):
    from telperion.provenance import header
    line = header(SimpleNamespace(name="T", special=(kind, None)), "0" * 64, 1, 1).splitlines()[1]
    print(f"MEASURED W-61 {kind}: {line!r}")
    assert "generation-time self-checks passed" not in line, f"old words present: {line!r}"
    assert line == _nk_header()


def test_control_hdr_a_kind_outside_b4b_is_unchanged():
    """Q-4: li_positivity is recorded for B5; its header line stays the old one."""
    from telperion.provenance import header
    line = header(SimpleNamespace(name="T", special=("li_positivity", None)), "0" * 64, 1, 1).splitlines()[1]
    assert line == "   1 theorems, 1 generation-time self-checks passed."


FIVE_FOR_B5 = {"li_positivity": "emit_li_positivity", "weil_form_enclosure": "emit_weil_form_enclosure",
               "window_form_floor": "emit_window_form_floor", "rayleigh_gram": "emit_rayleigh_gram",
               "psd_form": "emit_psd_form"}


def test_pq4_the_five_kinds_build_nothing_and_are_recorded_for_b5():
    """Q-4 (a source read; passes before and after): the five part-2 kinds outside B-4b's header sets import nothing
    that runs Lean, and none is in B4_HEADER_KINDS or B-4b's set."""
    from telperion import provenance
    sets = set(provenance.B4_HEADER_KINDS) | set(getattr(provenance, "B4B_HEADER_KINDS", frozenset()))
    bad = {}
    for kind, mod in FIVE_FOR_B5.items():
        tree = ast.parse((ROOT / "src" / "telperion" / f"{mod}.py").read_text(encoding="utf-8"))
        names = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                names |= {a.name for a in node.names}
            elif isinstance(node, ast.ImportFrom):
                base = ("telperion." if node.level else "") + (node.module or "")
                names.add(base)
        hit = sorted(n for n in names if n == "subprocess" or n.startswith("telperion.checks")
                     or n.startswith("telperion.kernel") or n in ("checks", "kernel")
                     or n.startswith("checks.") or n.startswith("kernel."))
        if hit or kind in sets:
            bad[kind] = (hit, kind in sets)
    print(f"MEASURED P-Q4: {bad or 'none of the five imports a Lean runner or is in a header set'}")
    assert bad == {}
