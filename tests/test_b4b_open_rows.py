"""B-4b PART M (note v0.1 section 2, v0.2 section 3): rows measured FIRST, pure Python unless marked [flint], no Lean.

Every row whose docstring begins "OPEN (B5):" asserts what the function returns TODAY, exactly, and flips in the
commit of the B5 step that closes it. Three (M-44, M-17, M-28) measured the predicted behaviour at RED and were
fixed in B-4b itself: their M rows were removed in the fix's commit (bb's Q-9), their measured values kept in the RED
console (B4B_RED_console.txt), and their F rows ("RED in B-4b", now green) hold the fix. Every row has a control.
Rows that need python-flint import it with pytest.importorskip. Each row prints "MEASURED <id>: ..." so the console
shows the value it measured.
"""
from __future__ import annotations

import importlib.util
import shutil
import sys
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace

import pytest
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]


class _V:
    def __init__(self, *instances):
        self.instances = list(instances)


def _inst(payload, name="t"):
    from telperion.certify import CertifiedInstance
    return CertifiedInstance(point={}, lean_name=name, corners=(), payload=payload)


def _prof():
    from telperion.lean import LeanProfile
    return LeanProfile(namespace=("X",))


# ------------------------------------------------------------------------------------------------------------- C-0

def test_c0_the_package_under_test_is_this_worktrees_src():
    import telperion
    assert Path(telperion.__file__).resolve().parent == ROOT / "src" / "telperion"


def test_control_flint_presence_is_recorded():
    """Not a row: prints whether python-flint imports in this session."""
    try:
        import flint
        print(f"MEASURED ENV: python {sys.version.split()[0]}, python-flint {flint.__version__} imported")
    except ImportError as e:  # pragma: no cover
        print(f"MEASURED ENV: python {sys.version.split()[0]}, python-flint NOT imported ({e})")


# ------------------------------------------------------------------------------------------------ GQ-44 (M-44, F-44)

def _at_prec(fn, prec=160):
    from flint import ctx
    old = ctx.prec
    try:
        ctx.prec = prec
        return fn()
    finally:
        ctx.prec = old


def _dev(p1, p0):
    from telperion.arb_enclosure import _arb_ball_to_fractions
    return _at_prec(lambda: F(_arb_ball_to_fractions((p1().zeta() - p0().zeta()).abs_upper())[1]))


def _three(s, t, tau):
    from flint import acb
    from telperion.arb_winding import _acb_point
    from telperion.emit_bagchi_recurrence import _zeta_self_dev_upper
    got = _zeta_self_dev_upper(s, t, tau)
    at_doubles = _dev(lambda: acb(float(s), float(t) + float(tau)), lambda: acb(float(s), float(t)))
    at_exact = _dev(lambda: _acb_point(s, t + tau), lambda: _acb_point(s, t))
    return got, at_doubles, at_exact


def test_control_gq44_a_dyadic_point_is_the_same_either_way():
    pytest.importorskip("flint")
    got, at_doubles, at_exact = _three(F(3, 4), F(10), F(1, 2))
    print(f"MEASURED M-44c: got={got} at_doubles={at_doubles} at_exact={at_exact}")
    assert got == at_doubles == at_exact


def test_red_gq44_the_ball_is_built_at_the_exact_point():
    """RED in B-4b, green after the fix (if M-44 measured as predicted): the bound is the exact point's."""
    pytest.importorskip("flint")
    got, at_doubles, at_exact = _three(F(3, 5), F(1), F(1, 3))
    print(f"MEASURED F-44: got={got} at_exact={at_exact} at_doubles={at_doubles}")
    assert got == at_exact, f"not the exact point's bound: got {got}, exact {at_exact}"


# ----------------------------------------------------------------------------------------------------- GQ-40 (M-40)

def test_open_b5_gq40_a_lower_bound_far_above_R_is_accepted():
    """OPEN (B5): Llo is the caller's; one far above R(n) is accepted (R(10080) < 2*10080*3: e^gamma < 2,
    log log 10080 < 3)."""
    from telperion.emit_robin_growth import robin_growth_certificate, sigma_exact
    cert = robin_growth_certificate(10080, F(10**9))
    print(f"MEASURED M-40: {cert}")
    assert (cert.n, cert.sigma, cert.Llo) == (10080, sigma_exact(10080), F(10**9))
    assert 2 * 10080 * 3 < 10**9


def test_control_gq40_llo_at_sigma_is_refused():
    from telperion.emit_robin_growth import robin_growth_certificate, sigma_exact
    with pytest.raises(ValueError, match="REFUSED"):
        robin_growth_certificate(10080, F(sigma_exact(10080)))


# ----------------------------------------------------------------------------------------------------- GQ-16 (M-16)

def test_open_b5_gq16_any_positive_lo_is_accepted():
    """OPEN (B5): lo is the caller's number; 10**100 is accepted and is the theorem's literal."""
    from telperion.emit_li_positivity import LiPositivityLadderEmitter, li_rung_certificate
    from telperion.expr import rat_lean
    cert = li_rung_certificate(1, F(10**100))
    body, n = LiPositivityLadderEmitter().emit_body(_V(_inst(cert)), _prof())
    print(f"MEASURED M-16: lo={cert.lo} n={n}")
    assert cert.lo == 10**100 and n == 1
    assert f"theorem t (hlo : ({rat_lean(cert.lo)} : ℝ) ≤ (taylorCoeff riemannXi 1).re)" in body


def test_control_gq16_zero_is_refused():
    from telperion.emit_li_positivity import li_rung_certificate
    with pytest.raises(ValueError, match="REFUSED"):
        li_rung_certificate(1, 0)


# ------------------------------------------------------------------------------------------------ GQ-17 (M-17, F-17)
INEXACT_LO = ["0.333333333333333", Decimal("0.333333333333333"), sp.Float("0.333333333333333", 15)]
INEXACT_IDS = ["str", "Decimal", "sympy-Float"]


def test_control_gq17_exact_inputs_and_the_float_refusal():
    from telperion.emit_li_positivity import _exact_rational
    assert _exact_rational(F(1, 3)) == sp.Rational(1, 3)
    assert _exact_rational(sp.Rational(1, 3)) == sp.Rational(1, 3)
    assert _exact_rational(7) == 7
    with pytest.raises(TypeError, match="REFUSED"):
        _exact_rational(0.0230957)


@pytest.mark.parametrize("lo", INEXACT_LO, ids=INEXACT_IDS)
def test_red_gq17_inexact_inputs_are_refused(lo):
    """RED in B-4b, green after the fix (bb Q-1: strings too)."""
    from telperion.emit_li_positivity import _exact_rational
    try:
        got = _exact_rational(lo)
    except TypeError as e:
        assert "REFUSED" in str(e)
    else:
        pytest.fail(f"not refused; returned {got!r}")


# ------------------------------------------------------------------------------------------------ GQ-28 (M-28, F-28)

def test_control_gq28_exact_entries_certify_unchanged():
    from telperion.emit_psd_form import psd_certificate
    from telperion.emit_rayleigh_gram import rayleigh_gram_certificate
    rg = rayleigh_gram_certificate(sp.Matrix([[10, 0], [0, 1]]), [[1, 0], [0, 1]], [F(1), 0], sp.Integer(4))
    assert rg.J == ((10, 0), (0, 1)) and rg.c == (1, 0)
    assert psd_certificate([[2, 1], [1, 2]]).matrix == ((2, 1), (1, 2))


F28_CASES = {
    "rayleigh-J-float": lambda: __import__("telperion.emit_rayleigh_gram", fromlist=["x"]).rayleigh_gram_certificate(
        [[0.1]], [[1]], [1], F(1, 20)),
    "rayleigh-J-str": lambda: __import__("telperion.emit_rayleigh_gram", fromlist=["x"]).rayleigh_gram_certificate(
        [["0.333333333333333"]], [[1]], [1], F(1, 20)),
    "rayleigh-I-float": lambda: __import__("telperion.emit_rayleigh_gram", fromlist=["x"]).rayleigh_gram_certificate(
        [[1]], [[0.5]], [1], F(1, 20)),
    "rayleigh-c-float": lambda: __import__("telperion.emit_rayleigh_gram", fromlist=["x"]).rayleigh_gram_certificate(
        [[1]], [[1]], [0.5], F(1, 20)),
    "rayleigh-theta-float": lambda: __import__("telperion.emit_rayleigh_gram", fromlist=["x"]).rayleigh_gram_certificate(
        [[1]], [[1]], [1], 0.05),
    "psd-float": lambda: __import__("telperion.emit_psd_form", fromlist=["x"]).psd_certificate([[0.1]]),
    "psd-str": lambda: __import__("telperion.emit_psd_form", fromlist=["x"]).psd_certificate(
        [["0.333333333333333"]]),
}


@pytest.mark.parametrize("case", list(F28_CASES))
def test_red_gq28_inexact_entries_are_refused(case):
    """RED in B-4b, green after the fix (bb Q-2: ValueError with REFUSED), one row per entry point."""
    try:
        got = F28_CASES[case]()
    except ValueError as e:
        assert "REFUSED" in str(e)
    else:
        pytest.fail(f"not refused; returned {got!r}")


# ----------------------------------------------------------------------------------------------------- GQ-24 (M-24)

def test_open_b5_gq24_a_caller_tolerance_lets_wrong_constants_through():
    """OPEN (B5): const_tol is a field of the caller's data; with 10, comb_mass 0 (exact: about 0.98) and beta* 2
    (exact: about 1.78) pass, and the DECLARED beta* is the Lean's."""
    from telperion.emit_window_form_floor import (WindowFormFloorData, WindowFormFloorEmitter,
                                                  window_form_floor_certificate)
    from telperion.expr import rat_lean
    d = WindowFormFloorData(L="1/2", t_sharp=100, comb_mass=0, beta_star=2, lam0=1, eps_d=0, eps_b=0, n_modes=68,
                            const_tol=10)
    cert = window_form_floor_certificate(d)
    body, _ = WindowFormFloorEmitter().emit_body(_V(_inst(cert, "w")), _prof())
    print(f"MEASURED M-24: comb_mass={cert.comb_mass} beta_star={cert.beta_star} floor={cert.floor}")
    assert (cert.comb_mass, cert.beta_star, cert.floor) == (0, 2, 1)
    one, two, zero = (rat_lean(sp.Integer(v)) for v in (1, 2, 0))
    assert f"(min ({one}) (({two}) - ({zero})) - ({zero}))" in body


def test_control_gq24_the_default_tolerance_refuses_them():
    from telperion.emit_window_form_floor import WindowFormFloorData, window_form_floor_certificate
    d = WindowFormFloorData(L="1/2", t_sharp=100, comb_mass=0, beta_star=2, lam0=1, eps_d=0, eps_b=0, n_modes=68)
    with pytest.raises(ValueError, match="THE RETRACTION GUARD"):
        window_form_floor_certificate(d)


# ----------------------------------------------------------------------------------------------------- GQ-50 (M-50)

def test_open_b5_gq50_trend_check_does_not_run_below_17(monkeypatch):
    """OPEN (B5): the archimedean floors' only external check runs at n = 16 and 24, so count <= 16 skips it."""
    pytest.importorskip("flint")
    from telperion import bragg_coeff
    monkeypatch.setattr(bragg_coeff, "_ARCH_TREND_REL", F(-1))     # a tolerance no enclosure can meet
    floors = bragg_coeff.enclose_arch_floors(16)
    print(f"MEASURED M-50: {len(floors)} floors, no check ran")
    assert len(floors) == 16


def test_control_gq50_the_patch_bites_when_the_check_runs(monkeypatch):
    pytest.importorskip("flint")
    from telperion import bragg_coeff
    monkeypatch.setattr(bragg_coeff, "_ARCH_TREND_REL", F(-1))
    with pytest.raises(ValueError, match="ARCH SELF-CHECK FAILED at n=16"):
        bragg_coeff.enclose_arch_floors(17)


# ----------------------------------------------------------------------------------------------------- GQ-14 (M-14)

def test_open_b5_gq14_watch_is_silent_on_an_empty_feed_and_a_region_title(tmp_path):
    """OPEN (B5): an empty feed and a 'zero-free region' title both give 'nothing new'."""
    from telperion import zero_free_watch as w
    hits = w.poll(tmp_path / "seen.json", openai_entries=[], arxiv_entries=[])
    c = w.classify("An explicit zero-free region for the Riemann zeta-function")
    print(f"MEASURED M-14: hits={hits} report={w.report(hits)!r} classify={c}")
    assert hits == []
    assert w.report([]) == "zero-free watch: nothing new."
    assert c is None


def test_control_gq14_a_strip_title_is_a_hit():
    from telperion import zero_free_watch as w
    assert w.classify("A zero-free strip for the Riemann zeta-function") == ("strip", "zero-free strip")


# ------------------------------------------------------------------------------------------------------ GQ-8 (M-08)

def test_open_b5_gq8_degree_one_is_not_refused():
    """OPEN (B5): n = 1 gives a = [1, 1], F = 0 (no region), p = x + 1 (the box constraint itself)."""
    from telperion.emit_zero_free_cosine import certify_zero_free_cosine_point
    inst, _ = certify_zero_free_cosine_point(SimpleNamespace(special=("zero_free_cosine", lambda pt: (1, True))), {},
                                             "d1")
    n, a, p, _c, _t, scale, Fv = inst.payload
    print(f"MEASURED M-08: n={n} a={a} F={Fv} p={p} scale={scale}")
    assert (n, list(a), scale, Fv) == (1, [1, 1], 1, 0)
    assert sp.expand(p - (sp.Symbol("x") + 1)) == 0


def test_control_gq8_degree_two_has_positive_F():
    from telperion.emit_zero_free_cosine import certify_zero_free_cosine_point
    inst, _ = certify_zero_free_cosine_point(SimpleNamespace(special=("zero_free_cosine", lambda pt: (2, True))), {},
                                             "d2")
    assert inst.payload[6] > 0


# ----------------------------------------------------------------------------------------------------- GQ-12 (M-12)

def test_open_b5_gq12_zero_and_equal_vectors_pass_the_gate():
    """OPEN (B5): b = (0, 0) emits `0 ≤ 0`; b = (1, 1) gives a_1 = a_0 = 2 (F = 0) and is emitted."""
    from telperion.emit_mt_cosine import fejer_riesz_sos, mt_cosine_cert_lean
    z = mt_cosine_cert_lean("z", [0, 0])
    e = mt_cosine_cert_lean("e", [1, 1])
    a = list(fejer_riesz_sos([1, 1])[3])
    print(f"MEASURED M-12: zero={z.splitlines()[1]!r} a(1,1)={a}")
    assert "(0:ℝ) ≤ 0 := by" in z
    assert a == [2, 2]
    assert e.startswith("theorem e (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) :")


def test_control_gq12_a1_below_a0_is_refused():
    """b = (2, 1): a_0 = 5, a_1 = 4, every a_k >= 0 and a_1 < a_0, so the degenerate-branch refusal is reached. (RED's
    control took b = (1, -1), whose a_1 = -2 is refused earlier, as a negative coefficient; bb accepted the change.)"""
    from telperion.emit_mt_cosine import fejer_riesz_sos, mt_cosine_cert_lean
    assert list(fejer_riesz_sos([2, 1])[3]) == [5, 4]
    with pytest.raises(ValueError, match="degenerate branch") as e:
        mt_cosine_cert_lean("d", [2, 1])
    print(f"MEASURED C-12: b=(2, 1) refused with {str(e.value)!r}")


# ----------------------------------------------------------------------------------------------------- GQ-46 (M-46)

@pytest.mark.parametrize("tau,sigmas", [(0, [F(3, 5)]), (F(1, 2), [F(2)])], ids=["tau-zero", "sigma-two"])
def test_open_b5_gq46_degenerate_inputs_are_not_refused(tau, sigmas):
    """OPEN (B5): tau = 0, sigma outside (1/2, 1) and a one-point grid are accepted."""
    pytest.importorskip("flint")
    from telperion.emit_bagchi_recurrence import bagchi_recurrence_certificate
    cert = bagchi_recurrence_certificate(tau, sigmas, [F(10)])
    print(f"MEASURED M-46: tau={cert.tau} n_grid={cert.n_grid} sigma_range={cert.sigma_range} M={cert.M}")
    assert (cert.tau, cert.n_grid, cert.eps == cert.M) == (F(tau), 1, True)


def test_control_gq46_an_empty_grid_is_refused():
    from telperion.emit_bagchi_recurrence import bagchi_recurrence_certificate
    with pytest.raises(ValueError, match="non-empty"):
        bagchi_recurrence_certificate(1, [], [F(10)])


# -------------------------------------------------------------------- S-1 (M-S1a to M-S1d; OPEN, fixes in B5)

def test_open_b5_s1a_robin_llo_float_goes_through_nsimplify():
    """OPEN (B5): a float Llo becomes nsimplify's rational, not the float's exact value (sigma(10080) = 39312)."""
    from telperion.emit_robin_growth import robin_growth_certificate
    cert = robin_growth_certificate(10080, 39312.1)
    print(f"MEASURED M-S1a: Llo={cert.Llo}")
    assert cert.Llo == F(393121, 10)
    assert cert.Llo != F(39312.1)


def test_open_b5_s1b_baez_float_coefficients_and_U_go_through_nsimplify():
    """OPEN (B5): float coefficients and a float U become nsimplify's rationals."""
    from telperion.emit_baez_duarte import baez_duarte_certificate
    cert = baez_duarte_certificate({2: 0.1}, U=10.1, delta=F(1, 1000))
    print(f"MEASURED M-S1b: coeffs={cert.coeffs} U={cert.U}")
    assert cert.coeffs == ((2, F(1, 10)),)
    assert cert.U == F(101, 10)


def test_open_b5_s1c_bagchi_float_grid_goes_through_nsimplify():
    """OPEN (B5): a float shift and grid become nsimplify's rationals."""
    pytest.importorskip("flint")
    from telperion.emit_bagchi_recurrence import bagchi_recurrence_certificate
    cert = bagchi_recurrence_certificate(0.1, [0.6], [1.0])
    print(f"MEASURED M-S1c: tau={cert.tau} sigma_range={cert.sigma_range} t_range={cert.t_range}")
    assert cert.tau == F(1, 10)
    assert cert.sigma_range == (F(3, 5), F(3, 5))


def test_open_b5_s1d_window_rat_of_a_float():
    """OPEN (B5): `_rat` sends a float through nsimplify(rational=True); predicted the decimal repr's rational."""
    from telperion.emit_window_form_floor import _rat
    got = _rat(0.1)
    print(f"MEASURED M-S1d: _rat(0.1) = {got}")
    assert got == sp.Rational(1, 10)


def test_control_s1_exact_inputs_pass_unchanged():
    from telperion.emit_robin_growth import robin_growth_certificate
    from telperion.emit_window_form_floor import _rat
    assert robin_growth_certificate(10080, F(393121, 10)).Llo == F(393121, 10)
    assert _rat(7) == 7 and _rat("1/3") == sp.Rational(1, 3) and _rat(F(1, 3)) == sp.Rational(1, 3)


# ------------------------------------------------------------------------------------------------------ P-Q3 (Q-3)

def test_pq3_the_import_edge_is_allowed_by_the_layer_rules(tmp_path):
    """Q-3 (measured at RED; passes before and after): adding `from .arb_winding import _acb_point` to
    emit_bagchi_recurrence leaves test_layers' violation set unchanged."""
    spec = importlib.util.spec_from_file_location("b4b_layers", ROOT / "tests" / "test_layers.py")
    layers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(layers)
    copy = tmp_path / "telperion"
    shutil.copytree(ROOT / "src" / "telperion", copy, ignore=shutil.ignore_patterns("__pycache__"))
    f = copy / "emit_bagchi_recurrence.py"
    f.write_text(f.read_text(encoding="utf-8") + "\nfrom .arb_winding import _acb_point  # noqa\n", encoding="utf-8")
    before, after = layers.violations(), layers.violations(copy)
    print(f"MEASURED P-Q3: before={sorted(before)} after={sorted(after)}")
    assert after == before
