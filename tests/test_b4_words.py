"""B-4 PART W (note v0.1 section 1, v0.2 sections 1, 2 and 5): the words over the RH-program families, written
FIRST.

Each row names the OLD words and the NEW words. It asserts first that the old words are gone ("old words present"
is the reason a row fails on today's text), then that the new words are there. Rows: the claims table (W-C1, W-C2);
the driver's printed lines (W-P); the stamped header (W-H); the returned "claim" (W-R); one row per corrected
docstring sentence (DOC), emitted text (EMIT, rendered), registry sentence (REG) and comment (SRC); our own public
files as dated corrections beside the old text (X1-1 to X1-4, bb x-1); and the x-2 guard (X2-G).
Each row prints "MEASURED <id>: ..." where it measures something.
"""
from __future__ import annotations

import importlib
import re
from fractions import Fraction as F
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _norm(text: str) -> str:
    return " ".join(text.split())


def _old_then_new(where: str, text: str, old: str, new: str):
    t = _norm(text)
    assert _norm(old) not in t, f"old words present in {where}: {old!r}"
    assert _norm(new) in t, f"new words missing in {where}: {new!r}"


class _V:
    def __init__(self, *instances):
        self.instances = list(instances)


# --------------------------------------------------------------------------------------------- W-C1, W-C2 (1.0)

def test_wc1_the_nonkernel_table():
    from telperion.trust.claims import SENTENCE, Status
    from telperion.trust import claims
    emitted = SENTENCE[Status.CERTIFICATE_EMITTED]
    assert claims.NONKERNEL_SENTENCE == {
        "header": "{n_theorems} theorem(s): " + emitted + "; {n_checks} generation-time Python self-check(s) passed",
        "conditional": emitted + ": a conditional theorem whose hypotheses {hyps} are inputs, not proved here",
        "ball_winding": "boundary winding N={n} by ball arithmetic (python-flint), not a Lean result",
        "regenerated": "{file} regenerates byte-for-byte (a text comparison; no Lean ran)",
        "not_certified": "NOT certified: {why}; nothing is claimed",
    }
    assert all(s.isascii() for s in claims.NONKERNEL_SENTENCE.values())
    assert claims.nonkernel_line("ball_winding", n="0") == (
        "boundary winding N=0 by ball arithmetic (python-flint), not a Lean result")
    with pytest.raises(ValueError):
        claims.nonkernel_line("ball_winding")                       # a missing field
    with pytest.raises(ValueError):
        claims.nonkernel_line("ball_winding", n="0", extra="x")     # an extra field


def test_wc2_the_statuses_are_unchanged():
    """Q-1: a table of its own. B-4 widened neither Status nor SENTENCE: the non-kernel words are a table of their own.
    R2-1a a-1 added CONDITIONAL and STATEMENT_UNSIGNED (12 statuses), which have no sentence until a door prints them;
    this pin (10, B-4's) met a-1's change only at the merge of main into telperion/r2-1a, and moved there by name."""
    from telperion.trust.claims import SENTENCE, Status, nonkernel_line  # noqa: F401
    assert len(Status) == 12 and set(SENTENCE) == set(Status) - {Status.CONDITIONAL, Status.STATEMENT_UNSIGNED}


def _nk(key, **fields):
    from telperion.trust.claims import nonkernel_line
    return nonkernel_line(key, **fields)


# ------------------------------------------------------------------------------------------------- W-P (W-14, W-15)

def test_wp_driver_words(monkeypatch, tmp_path, capsys):
    """GP-5: the driver's printed lines come from the claims table; no "zero-free", no "check: OK". The Arb
    enclosure is replaced by five exact boxes at 1 (winding 0), so no flint is needed."""
    from telperion import driver_empty_band as d
    one = ((F(1), F(1)), (F(0), F(0)))
    monkeypatch.setattr(d, "enclose_zeta_segments", lambda box, prec, n_seed=4: [(F(k, 4), one) for k in range(5)])
    d.run_empty_band("1/100", "99/100", "0", "55/16", out_dir=tmp_path)
    d.run_empty_band("1/100", "99/100", "0", "55/16", out_dir=tmp_path, check=True)
    out = capsys.readouterr().out.splitlines()
    print(f"MEASURED W-P: {out}")
    assert not any("zero-free" in ln or "check: OK" in ln for ln in out), "old words present: zero-free / check: OK"
    tag = "1d100_99d100_0_55d16"
    assert out[0] == ("run_empty_band [1/100,99/100]x[0,55/16]: " + _nk("ball_winding", n="0")
                      + f"; emitted no_zeros_in_box_{tag}: " + _nk("conditional", hyps="hwind, hArb"))
    assert out[-1] == ("regenerated: " + _nk("regenerated", file=f"NoZerosInBox_{tag}.lean") + "; "
                       + _nk("ball_winding", n="0"))


# ------------------------------------------------------------------------------------------------- W-H (W-16)

def _box_loc_family():
    from telperion.emit_box_localization import box_localization_family
    from telperion.family import GridSpec
    return box_localization_family("T", GridSpec([("case", [0])]), lambda pt: "b",
                                   spec=lambda pt: {"n_line": 1, "n_total": 1})


def test_wh_header_for_a_b4_kind():
    """GP-32, option (b): the header line of a B-4 kind says no Lean ran."""
    from telperion.provenance import header
    line = header(_box_loc_family(), "0" * 64, 1, 1).splitlines()[1]
    print(f"MEASURED W-H: {line!r}")
    assert "generation-time self-checks passed" not in line, f"old words present: {line!r}"
    assert line == "   " + _nk("header", n_theorems="1", n_checks="1") + "."


def test_control_wh_header_of_another_kind_is_unchanged():
    """The header of a family of another kind stays byte for byte (K-0a's T-1 holds it too)."""
    from telperion.family import GridSpec, InequalityFamily
    from telperion.provenance import header
    import sympy as sp
    fam = InequalityFamily(name="T", symbols=(), grid=GridSpec([("case", [0])]), lean_name=lambda pt: "t",
                           target=lambda pt: sp.Integer(1))
    assert header(fam, "0" * 64, 1, 1).splitlines()[1] == "   1 theorems, 1 generation-time self-checks passed."


# ------------------------------------------------------------------------------------------- W-R (W-17, W-18)

def test_wr_no_claim_sentence_beside_certified_false():
    """GP-36 (i), Q-5: the key stays and holds the not-certified sentence when certified is False."""
    pytest.importorskip("flint")
    from telperion import arb_dh, arb_fakes
    for where, d in (("arb_dh", arb_dh.dh_right_halfplane_nonvanishing("11/10")),
                     ("arb_fakes", arb_fakes.right_halfplane_nonvanishing("DH", "11/10"))):
        print(f"MEASURED W-R {where}: certified={d['certified']} tail_upper={d['tail_upper_float']} "
              f"claim={d['claim']!r}")
        assert d["certified"] is False
        assert "!= 0 for all Re s >=" not in d["claim"], f"old words present in {where}: {d['claim']!r}"
        assert d["claim"].startswith("NOT certified:")


def test_control_wr_certified_claim_unchanged():
    pytest.importorskip("flint")
    from telperion import arb_dh, arb_fakes
    assert arb_dh.dh_right_halfplane_nonvanishing(2)["claim"] == "D(s) != 0 for all Re s >= 2"
    assert arb_fakes.right_halfplane_nonvanishing("DH", 2)["claim"] == "DH(s) != 0 for all Re s >= 2"


# ------------------------------------------------------------------------------------------------------- DOC

# (id, module, attribute or None for the module docstring, old words, new words)
DOC = [
    ("W-1", "emit_box_localization", None, "the integral is already discharged upstream",
     "the total `n` is its hypothesis `hsum`"),
    ("W-2", "emit_box_localization", None, "this VERIFIES RH inside the box", "it names no zeta function and no box"),
    ("W-3", "emit_box_localization", "BoxLocalizationCertificate", "A verified box-localization certificate.",
     "nothing here counts zeros"),
    ("W-5a", "emit_box_localization", "EmptyBandCertificate", "A verified EMPTY-BAND certificate",
     "computes no winding and does not check that the box holds no zero"),
    ("W-5b", "emit_box_localization", "EmptyBandCertificate", "is the total winding count",
     "is the caller's ``n_total``"),
    ("S-8a", "emit_box_localization", "emit_empty_band_instantiation", "Emit a standalone Lean file certifying the box",
     "holds no zeta zero IF its hypotheses `hwind` and `hArb` hold"),
    ("S-8b", "emit_box_localization", "emit_empty_band_instantiation", "VERIFIES the box is zero-free",
     "an implication from `hwind` and `hArb`"),
    ("W-6", "emit_winding_count", "WindingCountCertificate", "A verified winding-count certificate.",
     "Nothing here encloses the function between two samples"),
    ("W-19a", "emit_winding_count", None, "the documented Arb-certified enclosure boxes bracketing each zero",
     "a theorem about an ABSTRACT function `Ld`"),
    ("W-19b", "emit_winding_count", None, "a forged enclosure falsifies a hypothesis",
     "the implication holds for every `N`"),
    ("S-1", "emit_winding_count", None, "emits a KERNEL-VERIFIED Lean theorem",
     "emits a Lean theorem (text; no Lean runs here)"),
    ("S-3", "emit_winding_count", "WindingCountEmitter", "Emit one kernel-verified boundary winding-count theorem",
     "(Lean text; no Lean runs here)"),
    ("S-4", "emit_winding_count", "winding_number", "The float accumulation is sufficient for the integer result",
     "is never recomputed exactly"),
    ("S-5", "emit_winding_count", "SegmentWindingCertificate", "A verified segment-winding certificate.",
     "endpoint hulls do not"),
    ("W-7a", "arb_enclosure", "enclose_lambda_segment",
     "Return a certified complex enclosure of Lambda over an axis-aligned segment.",
     "NOT an enclosure of Lambda on the segment"),
    ("W-7b", "arb_enclosure", "enclose_lambda_segment", "certified Fraction enclosure",
     "Fraction bounding box of the two endpoint enclosures"),
    ("W-8a", "arb_enclosure", "enclose_lambda_segments", "where each entry encloses Lambda over a sub-segment",
     "NOT an enclosure of Lambda on the sub-segment"),
    ("W-8b", "arb_enclosure", "enclose_lambda_segments", "produces SEGMENT enclosures rather than point enclosures",
     "the bounding box of its two endpoint enclosures"),
    ("W-9a", "emit_xi_line_zeros", None, "Given certified real enclosures of the completed Riemann zeta function",
     "the boxes are the family spec's"),
    ("W-9b", "emit_xi_line_zeros", None, "the documented Arb-certified (Task-1 `enclose_lambda`) box membership",
     "calls no enclosure routine"),
    ("W-9c", "emit_xi_line_zeros", None, "the kernel-honest IVT argument", "the IVT argument that, GIVEN those bounds"),
    ("S-10", "emit_xi_line_zeros", "XiLineZerosEmitter", "``(completedRiemannZeta (1/2 + t_i*I)).re in [lo_i, hi_i]``",
     "one one-sided bound per anchor sample"),
    ("W-12", "emit_turing_band", "turing_band_certificate", "the RvM-count == on-line-count cross-check",
     "this compares one input with another and computes neither count"),
    ("W-23", "emit_grid_modulus_nonvanishing", None, "remain OPEN hypotheses in the emitted Lean",
     "neither as a hypothesis nor as a theorem"),
    ("S-13a", "emit_grid_modulus_nonvanishing", None, "it SHIPS KERNEL THEOREMS", "it EMITS LEAN THEOREMS"),
    ("W-25", "emit_grid_modulus_nonvanishing", "GridModulusNonvanishingEmitter", "they remain open Lean hypotheses",
     "are in no emitted statement"),
    ("S-13b", "emit_grid_modulus_nonvanishing", "GridModulusNonvanishingEmitter",
     "certificate arithmetic (kernel theorems)", "(Lean theorems, as text)"),
    ("S-11a", "emit_grid_modulus_nonvanishing", "render_grid_modulus_nonvanishing",
     "produces a file whose ``norm_num`` goals FAIL", "only makes the gap goal easier"),
    ("W-26a", "emit_lehmer_pair", None, "Each certified pair is a finite, kernel-checkable shadow",
     "This module emits none of that"),
    ("W-26b", "emit_lehmer_pair", None, "carried as the emitted theorem's hypothesis",
     "No ``Lexact`` and no hypothesis ``hCNV`` is in it"),
    ("W-26c", "emit_lehmer_pair", None, "or a claimed ``L`` above the", "A spec key ``L`` is not read"),
    ("W-26d", "emit_lehmer_pair", None, "a certified LOWER bound Λ ≥ Λ_lo", "a LOWER bound Λ ≥ Λ_lo"),
    # bb's review of the staged diff 6259672d: the SCOPE NOTE paragraph too
    ("W-26e", "emit_lehmer_pair", None, "the emitted bounds are honestly weak", "This module emits no Λ bound"),
    ("W-26f", "emit_lehmer_pair", None, "carried, not re-derived in the kernel",
     "concerns only the separate WIP skeleton function"),
    ("W-27", "emit_lehmer_pair", "LehmerPairEmitter", "is emitted as a documented hypothesis-carrying skeleton",
     "is not part of this emitter's output"),
    ("S-7a", "emit_lehmer_pair", "lehmer_pair_quality", "the load-bearing, kernel-verifiable Face-5 fact",
     "This QUALITY is Python's computation"),
    ("S-7b", "emit_lehmer_pair", "lehmer_pair_quality", "for the certified ordinates",
     "for the ordinate enclosures (their midpoints are used)"),
    ("W-29a", "emit_full_argument_principle", None, "collapses to the zero count in a single step",
     "for an ABSTRACT `f` whose decomposition is the hypothesis `hf`"),
    ("W-29b", "emit_full_argument_principle", None, "the winding number = the zero count",
     "the theorem states no zero count"),
    ("W-31a", "emit_box_residue_sum", None, "leaving as the single explicit hypothesis", "under FIVE hypotheses"),
    ("W-31b", "emit_box_residue_sum", None, "delivers the full box argument principle",
     "it counts no function's zeros"),
    ("W-32a", "emit_argument_principle", None, "Argument-principle emitter — the winding/residue bridge",
     "Residue-sum emitter (kind `argument_principle`)"),
    ("W-32b", "emit_argument_principle", None, "the winding number = the zero count",
     "has no `ζ'/ζ`, no zero and no count"),
    ("W-34a", "emit_rect_argument_principle", None,
     "Combined with a box residue-sum it yields the argument principle on a strip.", "which is not a zero count"),
    ("W-34b", "emit_rect_argument_principle", None, "Rectangle argument-principle emitter", "Rectangle Cauchy emitter"),
    ("W-36", "emit_rect_winding", None, "they give the UNCONDITIONAL box argument principle",
     "and no zero count of any function"),
    ("W-37", "emit_slit_loop_winding_zero", None, "so `f` and `g` have the same number of zeros inside",
     "no statement about the zeros of any `f` or `g`"),
    ("S-9a", "driver_empty_band", None, "Empty-band (zero-free) box driver", "conditional on `hwind` and `hArb`"),
    ("S-9b", "driver_empty_band", "run_empty_band", "(sigma-range excludes 1/2, or the box reaches the pole s = 1)",
     "need NOT straddle 1/2 here"),
    ("S-15", "emit_winding_box_zero", "WindingBoxZeroCertificate", "A verified winding-number box certificate.",
     "a registered backend's labels are its registrant's"),
    ("S-16", "fakes_library", "_guarded", "it can never make a segment pass", "it can let a segment pass"),
]


@pytest.mark.parametrize("rid,mod,attr,old,new", DOC, ids=[r[0] for r in DOC])
def test_doc(rid, mod, attr, old, new):
    m = importlib.import_module(f"telperion.{mod}")
    obj = m if attr is None else getattr(m, attr)
    _old_then_new(f"{rid} telperion.{mod}{'.' + attr if attr else ''}.__doc__", obj.__doc__ or "", old, new)


# ------------------------------------------------------------------------------------------------------- EMIT

def _render_box_localization():
    from telperion.certify import CertifiedInstance
    from telperion.emit_box_localization import BoxLocalizationEmitter, box_localization_certificate
    from telperion.lean import LeanProfile
    inst = CertifiedInstance(point={"case": 0}, lean_name="box_loc_a", corners=(),
                             payload=box_localization_certificate(1, 1))
    return BoxLocalizationEmitter().emit_body(_V(inst), LeanProfile(namespace=("X",)))[0]


def _render_empty_band():
    from telperion.emit_box_localization import emit_empty_band_instantiation, empty_band_certificate
    return emit_empty_band_instantiation(empty_band_certificate("1/100", "99/100", "0", "55/16", n_total=0), "t")


def _render_xi_prelude():
    from telperion.emit_xi_line_zeros import XI_LINE_ZEROS_PRELUDE
    return XI_LINE_ZEROS_PRELUDE


def _render_turing_band():
    from telperion.emit_turing_band import emit_turing_band_instantiation
    edges = {"av2": (1, 1), "aht": (0, 0), "ahb": (0, 0), "ag1": (0, 0), "ag2": (0, 0)}
    return emit_turing_band_instantiation(n=1, re_lo="0", re_hi="1", im_lo="15", im_hi="16", edges=edges, tag="t")


def _render_lehmer():
    from telperion.certify import CertifiedInstance
    from telperion.emit_lehmer_pair import LehmerPairCert, LehmerPairEmitter
    from telperion.lean import LeanProfile
    cert = LehmerPairCert(n_index=1, gap=F(1, 2), curvature=F(1, 5), quality=F(1, 20), quality_short=F(1, 20),
                          qcap=F(1, 10))
    inst = CertifiedInstance(point={"case": 0}, lean_name="lehmer_n1", corners=(), payload=cert)
    return LehmerPairEmitter().emit_body(_V(inst), LeanProfile(namespace=("X",)))[0]


def _render_winding_prelude():
    from telperion.emit_winding_count import WINDING_COUNT_PRELUDE
    return WINDING_COUNT_PRELUDE


def _render_winding_lambda():
    from telperion.emit_winding_count import WindingCountEmitter, certify_winding_count_point, winding_count_family
    from telperion.family import GridSpec
    from telperion.lean import LeanProfile
    diamond = [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 0)]
    samples = [(F(k, 4), ((F(a), F(a)), (F(b), F(b)))) for k, (a, b) in enumerate(diamond)]
    fam = winding_count_family("T", GridSpec([("case", [0])]), lean_name=lambda pt: "wl",
                               spec=lambda pt: {"box": (F(2, 5), F(3, 5), 10, 35), "samples": samples,
                                                "mode": "lambda"})
    inst, _ = certify_winding_count_point(fam, {"case": 0}, "wl")
    return WindingCountEmitter().emit_body(_V(inst), LeanProfile(namespace=("X",)))[0]


def _render_grid():
    from telperion.emit_grid_modulus_nonvanishing import (GridModulusNonvanishingCertificate,
                                                          render_grid_modulus_nonvanishing)
    c = GridModulusNonvanishingCertificate(
        re0="1/4", re1="3/8", im0="6", im1="10", grid_re="5/16", grid_im=("13/2", "15/2", "17/2", "19/2"),
        half_width="1/16", half_height="1/2", delta="13/25", bound_M="3/10", bound_L="1/2", backend="riemannZeta",
        prec=40, sweep_nre=8, sweep_nim=40, observed_sup_second="0.1", observed_min_first="1.0")
    return render_grid_modulus_nonvanishing(c, name="X")


def _render_circle(modname, clsname, builder):
    from telperion.certify import CertifiedInstance
    from telperion.lean import LeanProfile
    m = importlib.import_module(f"telperion.{modname}")
    inst = CertifiedInstance(point={"case": 0}, lean_name="t", corners=(), payload=builder(m))
    return getattr(m, clsname)().emit_body(_V(inst), LeanProfile(namespace=("X",)))[0]


EMIT = [
    ("W-4", _render_box_localization, "The integral is already discharged upstream", "is the hypothesis `hsum`"),
    ("W-10a", _render_xi_prelude, "the documented Arb-certified NON-KERNEL input",
     "satisfies the one-sided bounds `henc_i`"),
    ("W-10b", _render_xi_prelude, "the critical line from certified enclosures; it does NOT prove RH.",
     "Under its hypotheses each theorem gives zeros ON"),
    ("W-11", _render_turing_band, "Arb non-kernel inputs:", "inputs given to the emitter"),
    ("W-13a", _render_lehmer, "certified LEHMER PAIR", "an inequality between two rational literals"),
    ("W-13b", _render_lehmer, "ordinates are Arb-certified", "MIDPOINTS of hardy_z_zeros enclosures"),
    ("W-20a", _render_winding_prelude, "GIVEN the 5 on-line zeros' enclosure brackets",
     "is about an abstract function `Ld`"),
    ("W-20b", _render_winding_prelude, "This localizes a winding count from certified enclosures",
     "a conditional theorem whose hypotheses hcard"),
    ("S-2", _render_winding_prelude, "Kernel-verified boundary winding count", "Boundary winding-count theorems"),
    ("W-21", _render_winding_lambda, "zeros' enclosure brackets (`hin`, the documented Arb non-kernel",
     "not per-zero brackets"),
    ("W-24", _render_grid, "The Lean obligations stay open.", "no statement about `f` is in it"),
    ("S-11b", _render_grid, "a forged certificate makes one of them FALSE and the kernel rejects this theorem",
     "a forged ``M`` or ``L`` keeps them true"),
    ("W-30", lambda: _render_circle("emit_full_argument_principle", "FullArgumentPrincipleEmitter",
                                    lambda m: m.full_argument_principle_certificate("3/2")),
     "FULL argument principle on the circle", "Circle integral of an abstract `f`"),
    ("W-33", lambda: _render_circle("emit_argument_principle", "ArgumentPrincipleEmitter",
                                    lambda m: m.argument_principle_certificate("3/2")),
     "for zeros `ρ` inside the disk", "any points, not zeros of a function"),
    ("W-35", lambda: _render_circle("emit_rect_argument_principle", "RectArgumentPrincipleEmitter",
                                    lambda m: m.rect_argument_principle_certificate(0, 2, 0, 1)),
     "Argument principle (analytic/Cauchy part)", "Cauchy's theorem on the rectangle"),
    ("S-8c", _render_empty_band, "Empty-band (zero-free) certificate", "Empty-band (conditional) file"),
    ("S-8d", _render_empty_band, "so the box holds no zeta zero.",
     "so the box holds no zeta zero IF `hwind` and `hArb` hold"),
    ("S-8e", _render_empty_band, "**Zero-free box", "free of zeta zeros IF `hwind` and `hArb` hold"),
]


@pytest.mark.parametrize("rid,render,old,new", EMIT, ids=[r[0] for r in EMIT])
def test_emit(rid, render, old, new):
    _old_then_new(f"{rid} (rendered)", render(), old, new)


def test_emit_conditional_sentences():
    """The S-marked emitted texts carry the claims table's "conditional" sentence with their hypotheses."""
    _old_then_new("W-4 conditional", _render_box_localization(), "discharged upstream",
                  _nk("conditional", hyps="hsum, hTcard, hd1, hline"))
    _old_then_new("W-10 conditional", _render_xi_prelude(), "Arb-certified", _nk("conditional", hyps="henc_i"))
    _old_then_new("W-11 conditional", _render_turing_band(), "Arb non-kernel inputs",
                  _nk("conditional", hyps="hLine, hArbT"))
    _old_then_new("W-20 conditional", _render_winding_prelude(), "from certified",
                  _nk("conditional", hyps="hcard, hm, hin, hb, ht, hr, hl, hdb, hdt, hdr, hdl"))


# -------------------------------------------------------------------------------------------------------- REG

REG = [
    ("W-22", "WindingCountEmitter", "leaving the argument-principle implication kernel-valid",
     "the implication holds for every N"),
    ("W-28", "_TuringBandEmitter", "Winding == line count is enforced at driver/certify time",
     "this module computes no winding and no line count"),
    ("S-6", "XiLineZerosEmitter", "leaving the IVT implication kernel-valid", "leaving the IVT implication valid"),
    ("S-12a", "GridModulusNonvanishingEmitter", "an understated delta or an inflated L yields a FALSE rational theorem",
     "an inflated L or a shrunk M only makes the gap easier"),
    ("S-12b", "GridModulusNonvanishingEmitter", "remain OPEN Lean hypotheses", "are in no emitted statement"),
]


@pytest.mark.parametrize("rid,key,old,new", REG, ids=[r[0] for r in REG])
def test_reg(rid, key, old, new):
    from telperion.emitter_sensitivity import REGISTRY
    _old_then_new(f"{rid} REGISTRY[{key!r}].reason", REGISTRY[key].reason, old, new)


# -------------------------------------------------------------------------------------------------------- SRC

def _comments(rel: str) -> str:
    """The file's comment text: each line's text after its first '#', the '#'s stripped."""
    out = []
    for ln in (ROOT / rel).read_text(encoding="utf-8").splitlines():
        i = ln.find("#")
        if i >= 0:
            out.append(ln[i:].lstrip("#").strip())
    return " ".join(out)


SRC = [
    ("S-7c", "src/telperion/emit_lehmer_pair.py", "load-bearing, kernel-verifiable Lehmer-pair signature",
     "Lehmer-pair signature as Python computes it"),
    ("S-7d", "src/telperion/emit_lehmer_pair.py", "from the Arb-certified ordinates",
     "from the MIDPOINTS of the hardy_z_zeros enclosures"),
    ("S-14a", "src/telperion/routing.py", "kernel-checkable shadows of four RH faces", "Lean texts for four RH faces"),
    ("S-14b", "src/telperion/routing.py", "facts stay OPEN Lean hypotheses", "facts are in no emitted statement"),
    ("S-14c", "src/telperion/routing.py", "a certified de Bruijn–Newman Λ", "no Λ bound is emitted"),
    ("S-14d", "src/telperion/routing.py", "Ships the exact rational arithmetic as kernel theorems",
     "Emits the exact rational arithmetic as Lean theorems (text)"),
]


@pytest.mark.parametrize("rid,rel,old,new", SRC, ids=[r[0] for r in SRC])
def test_src(rid, rel, old, new):
    _old_then_new(f"{rid} comments of {rel}", _comments(rel), old, new)


# ------------------------------------------------------------------------------------------- X1 (bb x-1, public)

CORR = "**Correction (2026-12-11, B-4):**"


def _lines(rel):
    return (ROOT / rel).read_text(encoding="utf-8").splitlines()


def test_x1_1_changelog_height_100():
    """The old text stays; the dated correction stands between the heading and its first bullet."""
    lines = _lines("CHANGELOG.md")
    h = lines.index("## Earlier -- ALL NONTRIVIAL ZEROS UP TO HEIGHT 100 ON THE LINE "
                    "(Turing verification, NOT a proof of RH)")
    b = next(i for i in range(h, len(lines)) if lines[i].startswith("- **CONCRETE T=100 certificate"))
    assert any("is kernel-verified: **ALL nontrivial zeros of the Riemann zeta function up to" in ln
               for ln in lines[b:b + 6]), "the old text is gone"
    block = _norm(" ".join(ln.lstrip("> ") for ln in lines[h + 1:b]))
    want = ("**Correction (2026-12-11, B-4):** `all_nontrivial_zeros_up_to_height_100` is an implication from `hLine` "
            "and `hArb`; no enclosure of zeta is checked by the kernel in it. The winding count 29 and the on-line "
            "zeros came from ball arithmetic outside the kernel. In this entry, \"kernel-verified\" and "
            "\"kernel-checked\" mean only that the kernel checked that implication.")
    assert want in block, "dated correction missing (CHANGELOG height 100)"


def test_x1_2_changelog_verifies_rh_inside_the_box():
    lines = _lines("CHANGELOG.md")
    i = next(i for i, ln in enumerate(lines) if "`conjecture1_proved = False`: this VERIFIES RH inside the box" in ln)
    j = next(k for k in range(i, len(lines)) if lines[k].startswith("- **`emit_box_localization.py`"))
    block = _norm(" ".join(lines[i:j]))
    want = ("**Correction (2026-12-11, B-4):** \"this VERIFIES RH inside the box\" says more than the theorem: "
            "`all_nontrivial_zeros_in_box_on_critical_line` is an implication from its hypotheses, which carry the "
            "winding integer 5, the edge non-vanishing and the value enclosures named above as Arb-certified "
            "NON-KERNEL input; no enclosure of zeta is checked by the kernel in it.")
    assert want in block, "dated correction missing (CHANGELOG 198)"


def _readme_row(prefix):
    rows = [ln for ln in _lines("README.md") if ln.startswith(prefix)]
    assert len(rows) == 1
    return rows[0]


def test_x1_3_readme_lehmer_row():
    row = _readme_row("| `LehmerPairEmitter` |")
    old = "from Arb-certified ordinates (`hardy_z_zeros`)"
    assert old in row, "the old text is gone"
    want = ("**Correction (2026-12-11, B-4):** the ordinates are the midpoints of `hardy_z_zeros` enclosures (their "
            "widths are not used, and that module calls its output hints only); the emitted theorem is one "
            "inequality between two rational literals and names no zero; the emitter ships neither "
            "`lehmer_lambda_bound_wip` nor `lehmer_neg_refutes` (two separate functions return them).")
    assert want in row, "dated correction missing (README 258)"
    assert row.index(old) < row.index(want) < row.index(" | `by norm_num`")


def test_x1_4_readme_winding_box_row():
    row = _readme_row("| `WindingBoxZeroEmitter` |")
    old = "Ships **no kernel theorem**"
    assert old in row, "the old text is gone"
    want = ("**Correction (2026-12-11, B-4):** the default backend counts the zeros of the Davenport-Heilbronn "
            "function only, and the stub does not name the function; a backend registered under another name "
            "carries the `method` and `trust_class` its registrant gives it, which nothing checks.")
    assert want in row, "dated correction missing (README 251)"
    assert row.index(old) < row.index(want) < row.index(" | none (Arb sidecar")


# ----------------------------------------------- X1-5 to X1-8 and X1-2f (bb's Q-A answer, review of R2-1a-22, item 4)

def _between(lines, start, stop_prefix):
    """The lines after the one equal to (or starting with) `start` and before the next line starting with
    `stop_prefix`."""
    i = next(k for k, ln in enumerate(lines) if ln == start or ln.startswith(start))
    j = next(k for k in range(i + 1, len(lines)) if lines[k].startswith(stop_prefix))
    return lines[i:j]


def test_x1_5_changelog_rh_verified_in_a_box_heading():
    lines = _lines("CHANGELOG.md")
    head = "## Earlier -- STAGE 3 CAPSTONE: RH VERIFIED IN A BOX (Turing-style, NOT a proof of RH)"
    assert head in lines, "the old text is gone"
    block = _norm(" ".join(ln.lstrip("> ") for ln in _between(lines, head, "- **Parameterized generic theorem")[1:]))
    want = (CORR + " \"RH VERIFIED IN A BOX\" says more than the theorems of this entry: they are implications whose "
            "hypotheses carry the analytic facts (for `rh_in_box_2d5_3d5_0_100`, `hLine` and `hArb`); no enclosure "
            "of zeta is checked by the kernel in them.")
    assert want in block, "dated correction missing (CHANGELOG 170)"


def test_x1_6_changelog_rh_verified_in_the_100_box():
    lines = _lines("CHANGELOG.md")
    block = _norm(" ".join(_between(lines, "- **Parameterized generic theorem", "- **`BoxLocalization.")))
    assert "RH VERIFIED IN `[2/5,3/5]x[0,100]`" in block, "the old text is gone"
    want = (CORR + " \"RH VERIFIED IN `[2/5,3/5]x[0,100]`\" says more than the theorem: `rh_in_box_2d5_3d5_0_100` is "
            "an implication from `hLine` and `hArb`; no enclosure of zeta is checked by the kernel in it. The winding "
            "`N == N_line == 29` and the on-line zeros came from ball arithmetic outside the kernel.")
    assert want in block, "dated correction missing (CHANGELOG 181)"


def _box_localization_bullet():
    return _norm(" ".join(_between(_lines("CHANGELOG.md"), "- **`BoxLocalization.", "- **`emit_box_localization.py`")))


def test_x1_7_changelog_kernel_verified_capstone():
    block = _box_localization_bullet()
    assert "-- kernel-verified capstone: EVERY nontrivial zero" in block, "the old text is gone"
    assert "The same holds for \"kernel-verified capstone\" above." in block, "dated correction missing (CHANGELOG 189)"


def test_x1_2f_changelog_198_says_its_lean_file_is_not_here():
    block = _box_localization_bullet()
    assert "Its Lean file, `examples/zeta_zero_localization/lean/BoxLocalization.lean`, is not in this repository." \
        in block, "dated correction missing (CHANGELOG 198: the file sentence)"


def test_x1_8_changelog_first_kernel_verified_count():
    lines = _lines("CHANGELOG.md")
    head = "## Unreleased -- MILESTONE: first kernel-verified on-line nontrivial-zero count for zeta"
    assert head in lines, "the old text is gone"
    block = _norm(" ".join(ln.lstrip("> ") for ln in _between(lines, head, "- **`XiLineZeros.")[1:]))
    want = (CORR + " \"first kernel-verified on-line nontrivial-zero count\" says more than the theorem: "
            "`XiLineZeros.lambda_five_zeros_10_35` is an implication from hypotheses that carry the Arb enclosures of "
            "`completedRiemannZeta` at its sample points; no enclosure of zeta is checked by the kernel in it. Its "
            "Lean file is not in this repository.")
    assert want in block, "dated correction missing (CHANGELOG 210)"


# --------------------------------------------------------------------------------------------- X2-G (bb x-2)

X2_FILES = (
    "src/telperion/emit_box_localization.py", "src/telperion/driver_empty_band.py",
    "src/telperion/emit_winding_count.py", "src/telperion/arb_enclosure.py", "src/telperion/emit_xi_line_zeros.py",
    "src/telperion/emit_turing_band.py", "src/telperion/emit_lehmer_pair.py",
    "src/telperion/emit_grid_modulus_nonvanishing.py", "src/telperion/emitter_sensitivity.py",
    "src/telperion/emit_full_argument_principle.py", "src/telperion/emit_box_residue_sum.py",
    "src/telperion/emit_argument_principle.py", "src/telperion/emit_rect_argument_principle.py",
    "src/telperion/emit_rect_winding.py", "src/telperion/emit_slit_loop_winding_zero.py", "src/telperion/provenance.py",
    "src/telperion/arb_dh.py", "src/telperion/arb_fakes.py", "src/telperion/certify.py",
    # R1C C-2c (bb's Q-6), a row following moved text: certify.py's certificate types moved to certificates.py
    "src/telperion/certificates.py",
    "src/telperion/fakes_library.py", "src/telperion/emit_winding_box_zero.py", "src/telperion/trust/claims.py",
    "README.md", "CHANGELOG.md",
)
_CANNOT = re.compile(r"cannot be met|cannot hold|cannot be satisfied|unsatisfiable|vacuous", re.IGNORECASE)


def test_x2g_no_file_says_harb_cannot_be_met():
    """A pin (bb x-2): until the user's Lean run has shown it, no file of B-4 says hArb cannot be met."""
    hits = [(rel, i) for rel in X2_FILES for i, ln in enumerate(_lines(rel), 1)
            if "hArb" in ln and _CANNOT.search(ln)]
    print(f"MEASURED X2-G: {hits}")
    assert hits == []
