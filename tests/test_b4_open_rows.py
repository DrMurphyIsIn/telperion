"""B-4 PART M (note v0.1 section 2, v0.2 sections 4 and 6): rows measured FIRST, pure Python, no Lean.

Every row whose docstring begins "OPEN (B5):" asserts what the function returns TODAY, exactly, and flips in the
commit of the B5 step that closes it. The GP-33 rows (M-33a to M-33e) are RED until B-4's refusal exists, then green.
Every row has a control: an input on which the function is right today. Rows that need python-flint import it with
pytest.importorskip; CI's `test` job installs python-flint, so they run there (note v0.2 section 3).
Each row prints "MEASURED <id>: ..." so the RED console can show the value it measured.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _pt(re, im):
    """An exact value as a degenerate sample box."""
    return ((F(re), F(re)), (F(im), F(im)))


def _cycle(values):
    """A closed cycle: the first value repeated at the end."""
    vals = list(values) + [values[0]]
    return [(F(k, len(values)), _pt(*v)) for k, v in enumerate(vals)]


def _open(values):
    """The same values with no closing entry."""
    return [(F(k, len(values)), _pt(*v)) for k, v in enumerate(values)]


class _V:
    def __init__(self, *instances):
        self.instances = list(instances)


# ------------------------------------------------------------------------------------------------------------- C-0

def test_c0_the_package_under_test_is_this_worktrees_src():
    import telperion
    assert Path(telperion.__file__).resolve().parent == ROOT / "src" / "telperion"


# ------------------------------------------------------------------------------------------------ GP-14 (M-14)

def test_open_b5_gp14_node_samples_of_z5_count_one():
    """OPEN (B5): winding_count_certificate bounds nothing between samples. The exact values of z^5 at the four
    corners of [-1, 1]^2 (z^5 has a zero of order 5 at 0) give n == 1."""
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((-1, 1, -1, 1), _cycle([(4, 4), (-4, 4), (-4, -4), (4, -4)]))
    print(f"MEASURED M-14: n={cert.n} witnesses={cert.step_witnesses}")
    assert cert.n == 1
    assert cert.step_witnesses == ((F(0), F(1)), (F(-1), F(0)), (F(0), F(-1)), (F(1), F(0)))


def test_control_gp14_corners_of_z_count_one():
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((-1, 1, -1, 1), _cycle([(-1, -1), (1, -1), (1, 1), (-1, 1)]))
    print(f"MEASURED C-14: n={cert.n}")
    assert cert.n == 1


# ------------------------------------------------------------------------------------------------ GP-15 (M-15)

def test_open_b5_gp15_tiny_diamond_counts_zero(monkeypatch):
    """OPEN (B5): n comes from float atan2 on box centres. The diamond a, ia, -a, -ia with a = 10^-200 winds once
    about 0; the products underflow and n == 0. s-1: the row also measures each step's atan2 (the list says every
    step is atan2(0.0, 0.0) = 0; the lane's reading says the third step has dot = -0.0 and gives pi)."""
    import telperion.emit_winding_count as ewc
    real = math.atan2
    calls = []

    def spy(y, x):
        r = real(y, x)
        calls.append((y, x, r))
        return r

    monkeypatch.setattr(ewc.math, "atan2", spy)
    a = F(1, 10**200)
    cert = ewc.winding_count_certificate((-1, 1, -1, 1), _cycle([(a, 0), (0, a), (-a, 0), (0, -a)]))
    print(f"MEASURED M-15: n={cert.n} steps(cross,dot,atan2)={calls} "
          f"dot_signs={[math.copysign(1.0, d) for _c, d, _r in calls]}")
    assert cert.n == 0
    assert [r for _c, _d, r in calls] == [0.0, 0.0, math.pi, 0.0]


def test_control_gp15_unit_diamond_counts_one():
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((-1, 1, -1, 1), _cycle([(1, 0), (0, 1), (-1, 0), (0, -1)]))
    print(f"MEASURED C-15: n={cert.n}")
    assert cert.n == 1


# ------------------------------------------------------------------------------------------------ GP-16 (M-16)

_DIAMOND = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def test_open_b5_gp16a_four_open_samples_count_one():
    """OPEN (B5): an open cycle is not refused. Four samples of the unit diamond with no closing entry make three
    steps of pi/2, 0.75 turns, and round() gives 1 (the lane's input)."""
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((-1, 1, -1, 1), _open(_DIAMOND))
    print(f"MEASURED M-16a: n={cert.n} witnesses={len(cert.step_witnesses)}")
    assert cert.n == 1 and len(cert.step_witnesses) == 3


def test_open_b5_gp16a3_three_open_samples_count_zero():
    """OPEN (B5): the list's input, three samples with no closing entry: two steps of pi/2, 0.5 turns, and round()
    gives 0 (the list predicted 1 for "three samples"; s-1)."""
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((-1, 1, -1, 1), _open(_DIAMOND[:3]))
    print(f"MEASURED M-16a3: n={cert.n}")
    assert cert.n == 0


def test_open_b5_gp16b_box_unrelated_to_the_samples():
    """OPEN (B5): the box is metadata only; one far from the samples is not refused."""
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((100, 101, 100, 101), _cycle(_DIAMOND))
    print(f"MEASURED M-16b: box={cert.box} n={cert.n}")
    assert cert.box == (F(100), F(101), F(100), F(101)) and cert.n == 1


@pytest.mark.parametrize("samples", [[], [(F(0), _pt(1, 0))]], ids=["none", "one"])
def test_open_b5_gp16c_fewer_than_two_samples(samples):
    """OPEN (B5): fewer than two samples are not refused: n == 0 with no witness."""
    from telperion.emit_winding_count import winding_count_certificate
    cert = winding_count_certificate((-1, 1, -1, 1), samples)
    print(f"MEASURED M-16c[{len(samples)}]: n={cert.n} witnesses={cert.step_witnesses}")
    assert cert.n == 0 and cert.step_witnesses == ()


def test_open_b5_gp16d_unknown_mode_takes_the_lambda_shape():
    """OPEN (B5): an unknown mode is kept and emitted in the lambda shape."""
    from telperion.emit_winding_count import WindingCountEmitter, certify_winding_count_point, winding_count_family
    from telperion.family import GridSpec
    from telperion.lean import LeanProfile
    fam = winding_count_family("T", GridSpec([("case", [0])]), lean_name=lambda pt: "wbogus",
                               spec=lambda pt: {"box": (-1, 1, -1, 1), "samples": _cycle(_DIAMOND), "mode": "bogus"})
    inst, _ = certify_winding_count_point(fam, {"case": 0}, "wbogus")
    body, nthm = WindingCountEmitter().emit_body(_V(inst), LeanProfile(namespace=("X",)))
    print(f"MEASURED M-16d: mode={inst.payload[1]!r} nthm={nthm} lambda_shape={'(Ld : ℂ → ℂ)' in body}")
    assert inst.payload[1] == "bogus" and nthm == 2 and "(Ld : ℂ → ℂ)" in body


def test_control_gp16_box_holding_zero_is_refused():
    from telperion.emit_winding_count import winding_count_certificate
    with pytest.raises(ValueError, match="contains 0"):
        winding_count_certificate((-1, 1, -1, 1), [(F(0), ((F(-1), F(1)), (F(-1), F(1)))), (F(1), _pt(1, 0))])


# ------------------------------------------------------------------------------------------------ GP-17 (M-17)

def test_open_b5_gp17_endpoint_hull_misses_two_zeros():
    """OPEN (B5): enclose_lambda_segment is the hull of two endpoint enclosures. On 1/2 + it, 14 <= t <= 43/2,
    Lambda is negative at both ends and positive at t = 17, so it vanishes at least twice on the segment; the
    returned box excludes 0."""
    pytest.importorskip("flint")
    from telperion.arb_enclosure import enclose_lambda, enclose_lambda_segment
    (lo, hi), (ilo, ihi) = enclose_lambda_segment("1/2", "14", "1/2", "43/2", 128)
    (mlo, mhi), _ = enclose_lambda(F(1, 2), F(17), 128)
    print(f"MEASURED M-17: re=[{float(lo):.6e}, {float(hi):.6e}] im=[{float(ilo):.3e}, {float(ihi):.3e}] "
          f"Lambda(1/2+17i).re=[{float(mlo):.6e}, {float(mhi):.6e}]")
    assert not (lo <= 0 <= hi)
    assert hi < 0 and mlo > 0


def test_control_gp17_one_sign_change_contains_zero():
    pytest.importorskip("flint")
    from telperion.arb_enclosure import enclose_lambda_segment
    (lo, hi), (ilo, ihi) = enclose_lambda_segment("1/2", "14", "1/2", "15", 128)
    print(f"MEASURED C-17: re=[{float(lo):.6e}, {float(hi):.6e}] im=[{float(ilo):.3e}, {float(ihi):.3e}]")
    assert lo <= 0 <= hi and ilo <= 0 <= ihi


# ------------------------------------------------------------------------------------- GP-33 (M-33a to M-33e): RED

def _refusal_row(call):
    try:
        res = call()
    except ValueError as e:
        assert "need sigma > 1" in str(e), f"refused, but not by sigma: {type(e).__name__}: {e}"
        return
    except Exception as e:  # noqa: BLE001  (the RED console records whatever happens today)
        pytest.fail(f"not the sigma refusal; raised {type(e).__name__}: {e}")
    pytest.fail(f"not refused; returned {res!r}")


@pytest.mark.parametrize("name,sigma", [("DH", "3/4"), ("EP5", "3/4"), ("DH", 1)], ids=["M-33a", "M-33b", "M-33c"])
def test_red_gp33_refuses_sigma_at_or_below_one(name, sigma):
    """RED in B-4, green after it: arb_fakes.right_halfplane_nonvanishing below sigma = 1 (GP-33)."""
    pytest.importorskip("flint")
    from telperion import arb_fakes
    _refusal_row(lambda: arb_fakes.right_halfplane_nonvanishing(name, sigma))


def test_red_gp33d_unknown_object_gets_the_sigma_refusal():
    """RED in B-4 (bb Q-11): an unknown object with sigma at or below 1 gets the sigma refusal. No flint needed."""
    from telperion import arb_fakes
    _refusal_row(lambda: arb_fakes.right_halfplane_nonvanishing("XX", "1/2"))


def test_red_gp33e_refusal_comes_before_the_flint_import(monkeypatch):
    """RED in B-4 (bb x-4): the refusal does not depend on python-flint being present."""
    from telperion import arb_fakes

    def no_flint():
        raise ImportError("python-flint withheld by the test")

    monkeypatch.setattr(arb_fakes, "_flint", no_flint)
    _refusal_row(lambda: arb_fakes.right_halfplane_nonvanishing("DH", "3/4"))


def test_control_gp33_sigma_two_still_certifies():
    pytest.importorskip("flint")
    from telperion import arb_fakes
    res = arb_fakes.right_halfplane_nonvanishing("DH", 2)
    print(f"MEASURED C-33: {res}")
    assert res["certified"] is True


# ------------------------------------------------------------------------------------------------ GP-34 (M-34)

def test_open_b5_gp34_acknowledged_pole_is_not_checked():
    """OPEN (B5): a pole the caller acknowledges adds 1 to the zero count; nothing checks that DH (entire) has a
    pole at 5/2 + i/2."""
    pytest.importorskip("flint")
    from telperion import arb_fakes
    d = arb_fakes.certify_zero_box("DH", 2, 3, 0, 1, expected=1, poles=[("5/2", "1/2")])
    print(f"MEASURED M-34: {d}")
    assert (d["winding"], d["poles_in_box"], d["zeros_in_box"], d["trust_class"]) == (0, 1, 1, "arb")


def test_control_gp34_no_pole_no_zero():
    pytest.importorskip("flint")
    from telperion import arb_fakes
    d = arb_fakes.certify_zero_box("DH", 2, 3, 0, 1, expected=0)
    print(f"MEASURED C-34: winding={d['winding']} poles={d['poles_in_box']} zeros={d['zeros_in_box']}")
    assert (d["winding"], d["poles_in_box"], d["zeros_in_box"]) == (0, 0, 0)


# ------------------------------------------------------------------------------------------------ GP-35 (M-35)

def _exp5000():
    from telperion import fakes_library
    return fakes_library._guarded(lambda s: (5000 * s).exp())


def _jet_and_value(x, y0, y1, prec=96):
    """The value at the midpoint (cap 1) and the jet on the segment's ball (cap 2), as _segment_arg_change takes
    them, through the guarded function: what the guard let through."""
    from flint import acb, arb, ctx
    from telperion import arb_fakes
    g = _exp5000()
    mid = (y0 + y1) / 2
    r = (y1 - y0) / 2
    old = ctx.prec
    try:
        ctx.prec = prec
        fm = arb_fakes._eval_point(g, x, mid, prec)
        ball = arb_fakes._acb_point(x, mid) + acb(0, arb(0, float(r) * (1 + 2.0 ** -40)))
        _, d = arb_fakes.fake_jet(g, ball, prec)
    finally:
        ctx.prec = old
    return fm, d


def test_open_b5_gp35_guarded_jet_lets_a_segment_pass():
    """OPEN (B5): at Re s = 137/1000, exp(5000 s) is about 1e297.5 (below the guard's 1e300) and its derivative
    about 1e301.2 (above it), so the jet becomes the 1e100 ball and the disc test passes. The true argument change
    on the segment to 137/1000 + i/8 is +625; the returned ball is near -3.318, 100 turns short.
    bb Q-B: this row calls private functions directly: fakes_library._guarded and arb_fakes._segment_arg_change,
    and (in _jet_and_value and for the bounds) arb_fakes._eval_point, arb_fakes._acb_point and
    arb_fakes._frac_interval; it flips with B5's step on the guard."""
    pytest.importorskip("flint")
    from telperion import arb_fakes
    fm, d = _jet_and_value(F(137, 1000), F(0), F(1, 8))
    out = arb_fakes._segment_arg_change(_exp5000(), (F(137, 1000), F(0)), (F(137, 1000), F(1, 8)), 96, {})
    assert out is not None, "the disc test failed: the segment did not pass"
    lo, hi = arb_fakes._frac_interval(out)
    print(f"MEASURED M-35: |f(m)| upper={float(abs(fm).upper()):.4e} |jet f'| upper={float(abs(d).upper()):.4e} "
          f"jet f' radius={float(d.real.rad()):.4e} arg change=[{float(lo):.6f}, {float(hi):.6f}] (true +625)")
    assert -4 < lo and hi < -3


def test_control_gp35_unguarded_segment_fails_the_disc_test():
    """At Re s = 1/10 the jet is genuine (about 1e220.8): the disc test fails and the routine returns None, right."""
    pytest.importorskip("flint")
    from telperion import arb_fakes
    fm, d = _jet_and_value(F(1, 10), F(0), F(1, 8))
    out = arb_fakes._segment_arg_change(_exp5000(), (F(1, 10), F(0)), (F(1, 10), F(1, 8)), 96, {})
    print(f"MEASURED C-35: |f(m)| upper={float(abs(fm).upper()):.4e} |jet f'| upper={float(abs(d).upper()):.4e} "
          f"returned={out}")
    assert out is None


# ------------------------------------------------------------------------------------------------- GP-6 (M-6)

@pytest.mark.parametrize("box", [("-3", "-1", "-1", "1"), ("0", "1", "14", "15")], ids=["trivial-zero", "first-zero"])
def test_open_b5_gp6_caller_zero_count_for_a_box_with_a_zero(box):
    """OPEN (B5): empty_band_certificate takes n_total from its caller and checks only the box and the pole.
    [-3,-1]x[-1,1] holds the trivial zero -2; [0,1]x[14,15] holds 1/2 + 14.1347...i. Both are accepted and the
    emitted conclusion says riemannZeta has no zero in the box."""
    from telperion.emit_box_localization import emit_empty_band_instantiation, empty_band_certificate
    cert = empty_band_certificate(*box, n_total=0)
    text = emit_empty_band_instantiation(cert, "t")
    print(f"MEASURED M-6[{box}]: n={cert.n} theorem={'theorem no_zeros_in_box_t' in text} "
          f"conclusion={'riemannZeta ρ ≠ 0' in text}")
    assert cert.n == 0
    assert "theorem no_zeros_in_box_t" in text and "riemannZeta ρ ≠ 0" in text


def test_open_b5_gp6p_no_ball_arithmetic_on_the_certificate_path(monkeypatch):
    """OPEN (B5), s-1: the certificate path computes nothing about zeta: with the Arb enclosure routines made to
    raise, it still accepts, and the call imports no module."""
    import telperion.arb_enclosure as ae
    from telperion.emit_box_localization import empty_band_certificate

    def boom(*a, **k):
        raise AssertionError("ball arithmetic reached")

    for fn in ("enclose_zeta_segment", "enclose_zeta_segments", "enclose_lambda", "enclose_lambda_segment"):
        monkeypatch.setattr(ae, fn, boom)
    before = set(sys.modules)
    cert = empty_band_certificate("0", "1", "14", "15", n_total=0)
    new = sorted(set(sys.modules) - before)
    print(f"MEASURED M-6p: n={cert.n} modules imported by the call={new}")
    assert cert.n == 0 and new == []


def test_control_gp6_nonzero_count_is_refused():
    from telperion.emit_box_localization import empty_band_certificate
    with pytest.raises(ValueError, match="n_total"):
        empty_band_certificate("0", "1", "14", "15", n_total=1)


# ------------------------------------------------------------------------------------------------ GP-18 (M-18)

def test_open_b5_gp18a_a_backend_labels_itself():
    """OPEN (B5): a backend's own labels are recorded. A constant function labelled with the segment method and
    trust class "arb" yields an Arb-trust-class stub that names no function."""
    from telperion.emit_winding_box_zero import (SEGMENT_METHOD, WindingBackend, render_winding_box_zero_stub,
                                                 winding_box_zero_certificate)
    be = WindingBackend(fn=lambda *a: 1, method=SEGMENT_METHOD, trust_class="arb")
    cert = winding_box_zero_certificate(re0=0, re1=1, im0=0, im1=1, expected_winding=1, winding_fn=be)
    stub = render_winding_box_zero_stub(cert, name="c1")
    print(f"MEASURED M-18a: trust={cert.trust_class} method_is_segment={cert.method == SEGMENT_METHOD} "
          f"winding={cert.winding}")
    assert (cert.trust_class, cert.method, cert.winding) == ("arb", SEGMENT_METHOD, 1)
    assert "Arb-trust-class, NOT kernel" in stub and "exactly 1 zero(s) strictly inside" in stub
    assert "SEGMENT enclosures" in stub
    assert not any(w in stub for w in ("Davenport", "DH", "zeta", "Lambda"))


def test_open_b5_gp18b_a_registered_backend_labels_itself(monkeypatch):
    """OPEN (B5): the list's path, register_winding_fn then the family's certify step."""
    import telperion.emit_winding_box_zero as ewbz
    from telperion.family import GridSpec
    monkeypatch.setattr(ewbz, "_WINDING_FNS", {})
    ewbz.register_winding_fn("c1", lambda *a: 1, method=ewbz.SEGMENT_METHOD, trust_class="arb")
    fam = ewbz.winding_box_zero_family(
        "T", GridSpec([("case", [0])]), lambda pt: "c1",
        spec=lambda pt: {"re0": 0, "re1": 1, "im0": 0, "im1": 1, "expected_winding": 1, "winding_fn": "c1"})
    inst, _ = ewbz.certify_winding_box_zero_point(fam, {"case": 0}, "c1")
    cert = inst.payload
    print(f"MEASURED M-18b: trust={cert.trust_class} method_is_segment={cert.method == ewbz.SEGMENT_METHOD}")
    assert (cert.trust_class, cert.method, cert.winding) == ("arb", ewbz.SEGMENT_METHOD, 1)


def test_control_gp18_bare_function_is_unverified():
    from telperion.emit_winding_box_zero import winding_box_zero_certificate
    cert = winding_box_zero_certificate(re0=0, re1=1, im0=0, im1=1, expected_winding=1, winding_fn=lambda *a: 1)
    assert cert.trust_class == "unverified"


# ------------------------------------------------------------------------------------------------ GP-24 (M-24)

_EDGES = {"av2": (1, 1), "aht": (0, 0), "ahb": (0, 0), "ag1": (0, 0), "ag2": (0, 0)}


def test_open_b5_gp24_caller_count_and_edges_accepted():
    """OPEN (B5): n and the five edge intervals are the caller's. [0,1]x[15,16] holds no zeta zero, and n = 1 is
    accepted, its edge sums pinning 1 against the rational pi bounds."""
    from telperion.emit_turing_band import emit_turing_band_instantiation, turing_band_certificate
    cert = turing_band_certificate(n=1, re_lo="0", re_hi="1", im_lo="15", im_hi="16", edges=_EDGES)
    text = emit_turing_band_instantiation(n=1, re_lo="0", re_hi="1", im_lo="15", im_hi="16", edges=_EDGES, tag="t")
    print(f"MEASURED M-24: n={cert.n} edges={cert.edges} theorem={'theorem rh_in_box_t' in text}")
    assert cert.n == 1 and cert.edges["av2"] == (F(1), F(1))
    assert "theorem rh_in_box_t" in text


def test_control_gp24_unpinned_count_is_refused():
    from telperion.emit_turing_band import turing_band_certificate
    with pytest.raises(ValueError, match="do not pin"):
        turing_band_certificate(n=2, re_lo="0", re_hi="1", im_lo="15", im_hi="16", edges=_EDGES)


# ------------------------------------------------------------------------------------------------ GP-27 (M-27)

def _grid_cert(**over):
    from telperion.emit_grid_modulus_nonvanishing import GridModulusNonvanishingCertificate
    base = dict(re0="1/4", re1="3/8", im0="6", im1="10", grid_re="5/16", grid_im=("13/2", "19/2"),
                half_width="1/16", half_height="1/2", delta="13/25", bound_M="0", bound_L="1000000",
                backend="riemannZeta", prec=40, sweep_nre=8, sweep_nim=40,
                observed_sup_second="0", observed_min_first="0")
    return GridModulusNonvanishingCertificate(**{**base, **over})


def test_open_b5_gp27_forged_M_and_L_render_true_goals():
    """OPEN (B5): the renderer takes the certificate as given. M = 0 and L = 10^6 (Python's builder would refuse
    both, and the middle row gap) render, and the four stated rational facts are TRUE in exact arithmetic. Whether
    Lean's norm_num closes them is a prediction: no Lean in B-4."""
    from telperion.emit_grid_modulus_nonvanishing import render_grid_modulus_nonvanishing
    body = render_grid_modulus_nonvanishing(_grid_cert(), name="X")
    hw, hh, d, M, L = F(1, 16), F(1, 2), F(13, 25), F(0), F(10**6)
    facts = {"cover": hw**2 + hh**2 <= d**2, "gap": M * d < L,
             "column": F(5, 16) - F(1, 4) <= hw and F(3, 8) - F(5, 16) <= hw,
             "row(first,last)": F(13, 2) - hh <= 6 and F(19, 2) + hh >= 10,
             "middle gap > 2*half_height": F(19, 2) - F(13, 2) > 2 * hh}
    print(f"MEASURED M-27: {facts}")
    assert "def X_boundM : ℚ := 0" in body and "def X_boundL : ℚ := 1000000" in body
    assert all(facts.values())


def test_control_gp27_understated_delta_makes_the_cover_goal_false():
    from telperion.emit_grid_modulus_nonvanishing import render_grid_modulus_nonvanishing
    body = render_grid_modulus_nonvanishing(_grid_cert(delta="1/10"), name="X")
    assert "def X_delta : ℚ := 1/10" in body
    assert not (F(1, 16) ** 2 + F(1, 2) ** 2 <= F(1, 10) ** 2)


# ------------------------------------------------------------------------------------------------- Q-12 (M-Q12)

def test_open_b5_q12_grid_hands_back_its_theorem_count_as_its_check_count(monkeypatch):
    """OPEN (B5), bb Q-12: certify_grid_modulus_nonvanishing_point returns 5 as its check count, which is the
    emitter's theorem count, so the header stamps "5 theorems, 5 ... self-checks" for 5 theorems."""
    import telperion.emit_grid_modulus_nonvanishing as egmn
    from telperion.family import GridSpec
    monkeypatch.setitem(egmn._BACKENDS, "b4_flat", lambda order, re, im, prec: {1: 1.0, 2: 0.1, 3: 0.0}[order])
    spec = dict(re0="1/4", re1="3/8", im0="6", im1="10", grid_re="5/16",
                grid_im=("25/4", "27/4", "29/4", "31/4", "33/4", "35/4", "37/4", "39/4"),
                half_width="1/16", half_height="1/4", delta="13/50", bound_M="3/10", bound_L="1/10",
                backend="b4_flat", prec=30, sweep_nre=4, sweep_nim=8)
    fam = egmn.grid_modulus_nonvanishing_family("T", GridSpec([("case", [0])]), lambda pt: "g", spec=lambda pt: spec)
    inst, n_checks = egmn.certify_grid_modulus_nonvanishing_point(fam, {"case": 0}, "g")
    _body, nthm = egmn.GridModulusNonvanishingEmitter().emit_body(_V(inst))
    print(f"MEASURED M-Q12: n_checks={n_checks} nthm={nthm}")
    assert n_checks == 5 and nthm == 5


# -------------------------------------------------------------------------------------------- GP-31 (P-31, s-1)

def test_pin_gp31_the_skeleton_exists_and_the_emitter_does_not_ship_it():
    """s-1 for GP-31: emit_body's text holds neither lehmer_lambda_bound_wip nor hCNV; a separate function returns a
    theorem holding both. A pin: true today and after B-4."""
    from telperion.certify import CertifiedInstance
    from telperion.emit_lehmer_pair import LehmerPairCert, LehmerPairEmitter, lehmer_lambda_bound_wip_lean
    from telperion.lean import LeanProfile
    cert = LehmerPairCert(n_index=1, gap=F(1, 2), curvature=F(1, 5), quality=F(1, 20), quality_short=F(1, 20),
                          qcap=F(1, 10))
    inst = CertifiedInstance(point={"case": 0}, lean_name="lehmer_n1", corners=(), payload=cert)
    body, nthm = LehmerPairEmitter().emit_body(_V(inst), LeanProfile(namespace=("X",)))
    wip = lehmer_lambda_bound_wip_lean()
    print(f"MEASURED P-31: nthm={nthm} body_has_wip={'lehmer_lambda_bound_wip' in body} "
          f"body_has_hCNV={'hCNV' in body} wip_has_both={'lehmer_lambda_bound_wip' in wip and 'hCNV' in wip}")
    assert nthm == 1 and "lehmer_lambda_bound_wip" not in body and "hCNV" not in body
    assert "theorem lehmer_lambda_bound_wip" in wip and "hCNV" in wip


def test_control_flint_presence_is_recorded():
    """Not a row: prints whether python-flint imports in this session (bb x-3)."""
    try:
        import flint
        print(f"MEASURED ENV: python {sys.version.split()[0]}, python-flint {flint.__version__} imported")
    except ImportError as e:  # pragma: no cover
        print(f"MEASURED ENV: python {sys.version.split()[0]}, python-flint NOT imported ({e})")
