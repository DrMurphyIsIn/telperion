"""B-2 (B2_DELTA_NOTE v0.2; bb's review c774cc76): no OK word over zero items, at `recheck` and at
`mission audit-crosscheck`. No Lean.

EM-5: `recheck` printed "recheck OK: 0 certificate(s) ... verified", exit 0, over a file with nothing to check. It now
counts what it checked (corners plus identity equations: an identity family exports no corners but its equations ARE
checked), and over nothing it prints "recheck EMPTY: <path as given>: ... nothing was verified" and exits 2.
EM-5b: an item whose every draw is a pole had no identity sample evaluated; it is now a problem (RECHECK FAILED, 1).
Q-7: a file whose `format` is not "telperion-certificates-v1" is refused, exit 2.
MI-11: `mission audit-crosscheck` printed "OK: 0 theorem(s) agree", exit 0, with nothing on either side; it now prints
"nothing to compare: ..." and exits 2. MI-11b: a closure target that is not an object with a string name was dropped
in silence; it is now an input error, exit 2.

Rows E-* and M-* are RED before the change; rows C-* are controls that pass before and after."""
from __future__ import annotations

import json

import pytest
import sympy as sp

from telperion import recheck as rc_mod
from telperion.certify import certify
from telperion.cli import main
from telperion.family import GridSpec, InequalityFamily
from telperion.interchange import export_certificates
from telperion.prove import _base_family

u = sp.Symbol("u", nonnegative=True)
FMT = "telperion-certificates-v1"
POLE = ["/", {"rat": "1"}, ["+", {"sym": "u"}, ["*", {"rat": "-1"}, {"sym": "u"}]]]   # 1/(u - u): a pole at every draw


def _doc(instances, fmt=FMT):
    d = {"family": "X", "input_hash": "0" * 16, "symbols": ["u"], "instances": instances}
    if fmt is not None:
        d["format"] = fmt
    return d


def _recheck(tmp_path, capsys, doc, name="c.json"):
    p = tmp_path / name
    p.write_text(json.dumps(doc), encoding="utf-8")
    code = rc_mod.main([str(p)])
    return code, capsys.readouterr().out


def _polya_export():
    cf = certify(_base_family(1 + u, (u,), "Goal"))
    return export_certificates(cf, "0" * 64)


def _identity_export():
    def poly_eq(pt):            # as tests/test_identity_facts.py: true, and the denominator survives construction
        a = pt["a"]
        return ((u**2 + (a + 1) * u + a) / (u + 1), u + a)
    fam = InequalityFamily(name="Id", symbols=(u,), grid=GridSpec([("a", [1, 2])]),
                           lean_name=lambda pt: f"id_a{pt['a']}", equation=poly_eq)
    return export_certificates(certify(fam), "e" * 64)


# ---------------------------------------------------------------- E-1, E-2: nothing to check
def test_E1_recheck_empty_instances(tmp_path, capsys):
    code, out = _recheck(tmp_path, capsys, _doc([]))
    assert code == 2, out
    assert out.startswith("recheck EMPTY: ") and "nothing was verified" in out and "OK" not in out
    assert str(tmp_path / "c.json") in out                    # s-2: the path as given


def test_E2_recheck_instance_with_neither_corners_nor_equation(tmp_path, capsys):
    code, out = _recheck(tmp_path, capsys, _doc([{"lean_name": "w", "point": {}, "corners": [], "witness": "x"}]))
    assert code == 2 and out.startswith("recheck EMPTY: "), out


# ---------------------------------------------------------------- E-3: no sample evaluated (EM-5b)
def test_E3_equation_at_a_pole_at_every_draw(tmp_path, capsys):
    inst = {"lean_name": "p", "point": {}, "corners": [], "equation": {"lhs": POLE, "rhs": {"rat": "0"}}}
    code, out = _recheck(tmp_path, capsys, _doc([inst]))
    assert code == 1 and "no identity sample evaluated" in out, out


def test_E3b_corner_at_a_pole_at_every_draw(tmp_path, capsys):
    corner = {"expr": POLE, "numerator": {"0": "1"}, "denominator_factors": [{"poly": {"0": "1"}, "power": 1}]}
    code, out = _recheck(tmp_path, capsys, _doc([{"lean_name": "q", "point": {}, "corners": [corner]}]))
    assert code == 1 and "no identity sample evaluated" in out, out


# ---------------------------------------------------------------- E-4: the format key (Q-7)
@pytest.mark.parametrize("fmt", ["telperion-certificates-v0", None])
def test_E4_recheck_refuses_another_format(fmt, tmp_path, capsys):
    doc = _polya_export()
    if fmt is None:
        del doc["format"]
    else:
        doc["format"] = fmt
    code, out = _recheck(tmp_path, capsys, doc)
    assert code == 2 and "not a telperion-certificates-v1 file" in out and "OK" not in out, out


# ---------------------------------------------------------------- E-5: identity equations are counted
def test_E5_identity_export_counts_its_equations(tmp_path, capsys):
    code, out = _recheck(tmp_path, capsys, _identity_export())
    assert code == 0, out
    assert out.startswith("recheck OK: 0 certificate(s) and 2 identity equation(s) of family Id verified"), out


# ---------------------------------------------------------------- controls (recheck)
def test_C1_recheck_polya_export_is_ok(tmp_path, capsys):
    code, out = _recheck(tmp_path, capsys, _polya_export())
    assert code == 0 and out.startswith("recheck OK: 1 certificate(s)"), out


def test_C2_recheck_function_on_real_exports_is_unchanged():
    assert rc_mod.recheck(_polya_export(), trials=15) == []
    assert rc_mod.recheck(_identity_export(), trials=15) == []


# ---------------------------------------------------------------- M-1, M-2: audit-crosscheck
def _crosscheck(tmp_path, capsys, transcript, closure):
    a = tmp_path / "print_axioms.txt"
    a.write_text(transcript, encoding="utf-8")
    c = tmp_path / "closure.json"
    c.write_text(json.dumps(closure), encoding="utf-8")
    code = main(["mission", "audit-crosscheck", "--print-axioms-out", str(a), "--closure-json", str(c)])
    return code, capsys.readouterr().out


def test_M1_crosscheck_nothing_on_either_side(tmp_path, capsys):
    code, out = _crosscheck(tmp_path, capsys, "", {"targets": []})
    assert code == 2 and "nothing to compare" in out and "OK" not in out, out


@pytest.mark.parametrize("case", ["only_nameless", "beside_a_named_one"])
def test_M2_crosscheck_refuses_a_nameless_target(case, tmp_path, capsys):
    if case == "only_nameless":
        transcript, targets = "", [{"x": 1}]
    else:
        transcript = "'T' does not depend on any axioms\n"
        targets = [{"name": "T", "axioms": []}, {"x": 1}]
    code, out = _crosscheck(tmp_path, capsys, transcript, {"targets": targets})
    assert code == 2 and 'is not an object with a string "name"' in out and "OK" not in out, out


# ---------------------------------------------------------------- controls (audit-crosscheck)
def test_C3_crosscheck_one_theorem_agrees(tmp_path, capsys):
    code, out = _crosscheck(tmp_path, capsys, "'T' does not depend on any axioms\n",
                            {"targets": [{"name": "T", "axioms": []}]})
    assert code == 0 and out.startswith("OK: 1 theorem(s) agree"), out


def test_C4_crosscheck_one_side_empty_is_a_mismatch(tmp_path, capsys):
    code, out = _crosscheck(tmp_path, capsys, "", {"targets": [{"name": "T", "axioms": []}]})
    assert code == 1 and "MISMATCH" in out, out
