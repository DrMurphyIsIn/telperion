"""R1C certification-cache item (F-1): a stored certificate is a proposal, never an answer.

The note: arch/r2/r1c/CERTCACHE_NOTE_v0.1_scratch.md (e6a62c7e; v0.2 ed6ab4d0). bb's FIT for RED:
REVIEW_R1C_CERTCACHE_NOTE_v0.1_bb.md (f968ba10), c-1 to c-5. The finding, at main 08c78025: polya_certify's cache key
(cache.py cert_key) holds the expression, lift_max and a stamp that never moves, but not the symbols; a hit
(certify.py :938-951) returns the stored pair before the symbols are read; stored text is parsed by sympify (an
eval); certify() sets the module global and never resets it.

The rows:
- R-1: the Lead's measured pair (x*y under (x, y), then under (x,)), and x*y + 1 the same way: the second call gets
  what it gets with no cache (a TypeError today, uncached).
- R-1b: the other direction, a cached refusal: x**2 - x + 1 with lift_max 1, refused under (x, z), certified under
  (x,).
- R-2: the order of the symbols gives its own refusal text. R-3: a superset of symbols gets its own answer.
- R-4 and R-142a: a certify() with a cache leaves later calls off it, and the global is None after certify() returns
  AND after it raises. R-142b: the control of the suite-frame row (tests/conftest.py's _certify_cache_frame).
- R-5: a planted wrong certificate under the right key is not returned; an older-format entry is a miss.
- R-6: no stored text is evaluated (a planted numerator whose evaluation would write a marker in this test's tmp
  folder, and nothing else).
- Q-3: a truncated entry is a miss; an entry is written to a temporary file and moved into place.
- c-1: the fresh path and the hit path call ONE acceptance predicate (certify.polya_pair_certifies).
- c-2: a stored refusal is replayed only for the identical call, the source digest included.
- c-4: diagnose_expr and the probe command print, after a certify() with a cache holding a wrong entry, what they
  print with no cache.
- R-7: the worker path writes entries a serial run reads (the first test of that path with a cache).
- Q-4: memoize's docstring says what it does not key on.

Every row sets the global through monkeypatch, so it is restored at teardown and no row leaks it. No Lean.
"""
from __future__ import annotations

import importlib
import json
import os
import pathlib
import sys

import pytest
import sympy as sp

# the MODULE: under C-4's lazy init, `telperion.certify` the attribute is the function
C = importlib.import_module("telperion.certify")
# R1C C-2c: the cache global and the acceptance check polya_certify calls live in certificates; the rows patch and
# read them there (a row following moved text). Through C, every other name is the same object as before.
CT = importlib.import_module("telperion.certificates")
K = importlib.import_module("telperion.cache")

x, y, z = sp.symbols("x y z")


# ---------------------------------------------------------------- helpers
def _outcome(expr, syms, lift=0):
    """What polya_certify does, as data: ("cert", srepr num, srepr den, lift_n) or ("raise", type, message)."""
    try:
        c = C.polya_certify(expr, syms, lift_max=lift)
        return ("cert", sp.srepr(c.numerator), sp.srepr(c.denominator), c.lift_n)
    except Exception as exc:  # noqa: BLE001 - the outcome is the datum
        return ("raise", type(exc).__name__, str(exc))


def _fresh(monkeypatch, expr, syms, lift=0):
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    return _outcome(expr, syms, lift)


def _cache_on(monkeypatch, d: pathlib.Path):
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", K.DiskCache(d))


def _entries(d: pathlib.Path) -> list[pathlib.Path]:
    return sorted(d.glob("*.json"))


def _only_entry(d: pathlib.Path) -> pathlib.Path:
    files = _entries(d)
    assert len(files) == 1, files
    return files[0]


def _set_num(entry: dict, wrong, syms) -> None:
    """Replace a stored numerator by `wrong`, in whichever form the entry stores it (text today; exact data after)."""
    if isinstance(entry["num"], str):
        entry["num"] = sp.srepr(wrong)
    else:
        entry["num"] = [[list(m), str(c)] for m, c in sp.Poly(wrong, *syms).terms()]


def _direct_family(expr, syms, name="CC"):
    from telperion import GridSpec, InequalityFamily
    return InequalityFamily(name=name, symbols=tuple(syms), grid=GridSpec([("a", [1])]),
                            lean_name=lambda pt: f"{name.lower()}_a1", target=lambda pt: expr)


# ---------------------------------------------------------------- R-1, R-1b, R-2, R-3: the key and the hit
def test_R1_measured_pair_xy_then_x_alone_gets_no_stored_certificate(monkeypatch, tmp_path):
    want = _fresh(monkeypatch, x * y, (x,))
    assert want[0] == "raise", want                 # the Lead's probe: a TypeError with no cache
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(x * y, (x, y))[0] == "cert"
    assert _outcome(x * y, (x,)) == want


def test_R1_xy_plus_1_then_x_alone_gets_no_stored_certificate(monkeypatch, tmp_path):
    want = _fresh(monkeypatch, x * y + 1, (x,))
    assert want[0] == "raise", want
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(x * y + 1, (x, y))[0] == "cert"
    assert _outcome(x * y + 1, (x,)) == want


def test_R1b_other_direction_a_cached_refusal_does_not_refuse_a_certifiable_call(monkeypatch, tmp_path):
    e = x ** 2 - x + 1
    want = _fresh(monkeypatch, e, (x,), 1)
    assert want[0] == "cert" and want[3] == 1, want
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(e, (x, z), 1)[0] == "raise"
    assert _outcome(e, (x,), 1) == want


def test_R2_the_symbols_order_gives_its_own_refusal_text(monkeypatch, tmp_path):
    e = x ** 2 * y - x + 1
    want = _fresh(monkeypatch, e, (y, x))
    assert want[0] == "raise", want
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(e, (x, y))[0] == "raise"
    assert _outcome(e, (y, x)) == want


def test_R3_a_superset_of_symbols_gets_its_own_answer(monkeypatch, tmp_path):
    e = x ** 2 - x + 1
    want = _fresh(monkeypatch, e, (x, z), 1)
    assert want[0] == "raise", want
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(e, (x,), 1)[0] == "cert"
    assert _outcome(e, (x, z), 1) == want


# ---------------------------------------------------------------- R-4, R-142: one certify() call, then off
def test_R4_a_certify_with_a_cache_leaves_later_calls_off_it(monkeypatch, tmp_path):
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    d = tmp_path / "c"
    C.certify(_direct_family(x * y + 1, (x, y)), cache_dir=d)
    before = [p.name for p in _entries(d)]
    C.polya_certify(x * y + 3, (x, y))
    C.certify(_direct_family(x + 5, (x,), name="CD"))
    assert [p.name for p in _entries(d)] == before


def test_R142a_the_global_is_none_after_certify_returns(monkeypatch, tmp_path):
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    C.certify(_direct_family(x * y + 1, (x, y)), cache_dir=tmp_path / "c")
    assert CT._ACTIVE_CACHE is None


def test_R142a_the_global_is_none_after_certify_raises(monkeypatch, tmp_path):
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    with pytest.raises(C.CertificationError):
        C.certify(_direct_family(x - 3, (x,), name="CR"), cache_dir=tmp_path / "c")
    assert CT._ACTIVE_CACHE is None


def test_R142b_control_the_frame_check_reports_a_set_global(monkeypatch, tmp_path):
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import conftest
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    assert conftest.certify_cache_left_set() is None
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", K.DiskCache(tmp_path / "planted"))
    said = conftest.certify_cache_left_set()
    assert said is not None and "_ACTIVE_CACHE" in said and "planted" in said


# ---------------------------------------------------------------- R-5, R-6, Q-3: what a stored entry may do
def _planted_wrong(monkeypatch, tmp_path, wrong_entry):
    """A genuine entry for x*y + 1 over (x, y), then replaced by wrong_entry(genuine) under the same file name."""
    want = _fresh(monkeypatch, x * y + 1, (x, y))
    d = tmp_path / "c"
    _cache_on(monkeypatch, d)
    assert _outcome(x * y + 1, (x, y)) == want
    f = _only_entry(d)
    f.write_text(json.dumps(wrong_entry(json.loads(f.read_text()))))
    return want


def test_R5_a_planted_wrong_certificate_under_the_right_key_is_not_returned(monkeypatch, tmp_path):
    def wrong(entry):
        _set_num(entry, x * y + 2, (x, y))
        return entry
    want = _planted_wrong(monkeypatch, tmp_path, wrong)
    assert _outcome(x * y + 1, (x, y)) == want


def test_R5_an_older_format_entry_is_a_miss(monkeypatch, tmp_path):
    def older(_entry):
        return {"ok": True, "num": sp.srepr(x * y + 2), "den": "Integer(1)", "lift_n": 0}   # format 1, a wrong pair
    want = _planted_wrong(monkeypatch, tmp_path, older)
    assert _outcome(x * y + 1, (x, y)) == want


def test_R6_no_stored_text_is_evaluated(monkeypatch, tmp_path):
    marker = tmp_path / "marker"

    def with_side_effect(entry):
        entry["num"] = f"Integer(__import__('pathlib').Path(r'{marker}').write_text('m'))"
        return entry
    want = _planted_wrong(monkeypatch, tmp_path, with_side_effect)
    got = _outcome(x * y + 1, (x, y))
    assert not marker.exists(), "a stored text was evaluated: its marker was written"
    assert got == want


def test_Q3_a_truncated_entry_is_a_miss(monkeypatch, tmp_path):
    want = _fresh(monkeypatch, x * y + 1, (x, y))
    d = tmp_path / "c"
    _cache_on(monkeypatch, d)
    _outcome(x * y + 1, (x, y))
    f = _only_entry(d)
    data = f.read_bytes()
    f.write_bytes(data[: len(data) // 2])
    assert _outcome(x * y + 1, (x, y)) == want


def test_Q3_an_entry_is_written_to_a_temporary_file_and_moved_into_place(monkeypatch, tmp_path):
    d = tmp_path / "c"
    d.mkdir()
    _cache_on(monkeypatch, d)
    direct, moved = [], []
    real_write_text, real_write_bytes = pathlib.Path.write_text, pathlib.Path.write_bytes
    real_os_replace, real_path_replace = os.replace, pathlib.Path.replace

    def write_text(self, *a, **k):
        direct.append(pathlib.Path(self))
        return real_write_text(self, *a, **k)

    def write_bytes(self, *a, **k):
        direct.append(pathlib.Path(self))
        return real_write_bytes(self, *a, **k)

    def os_replace(src, dst, *a, **k):
        moved.append(pathlib.Path(dst))
        return real_os_replace(src, dst, *a, **k)

    def path_replace(self, target):
        moved.append(pathlib.Path(target))
        return real_path_replace(self, target)
    monkeypatch.setattr(pathlib.Path, "write_text", write_text)
    monkeypatch.setattr(pathlib.Path, "write_bytes", write_bytes)
    monkeypatch.setattr(os, "replace", os_replace)
    monkeypatch.setattr(pathlib.Path, "replace", path_replace)
    _outcome(x * y + 1, (x, y))
    f = _only_entry(d)
    assert f not in direct, "the entry was written in place"
    assert f in moved, "no temporary file was moved into place"


# ---------------------------------------------------- c-1, c-2: one predicate; a refusal only for the same call
def test_c1_fresh_and_hit_paths_call_the_one_acceptance_predicate(monkeypatch, tmp_path):
    real = C.polya_pair_certifies
    calls = []

    def spy(*a, **k):
        calls.append(a)
        return real(*a, **k)
    monkeypatch.setattr(CT, "polya_pair_certifies", spy)
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(x * y + 1, (x, y))[0] == "cert"            # fresh
    assert len(calls) == 1
    assert _outcome(x * y + 1, (x, y))[0] == "cert"            # a hit
    assert len(calls) == 2


def _count_lift(monkeypatch):
    lift = importlib.import_module("telperion.lift")
    calls = []
    real = lift.polya_lift

    def spy(*a, **k):
        calls.append(a)
        return real(*a, **k)
    monkeypatch.setattr(lift, "polya_lift", spy)
    return calls


def test_c2_an_identical_call_replays_a_stored_refusal_without_the_search(monkeypatch, tmp_path):
    e = x ** 2 - x + 1
    _cache_on(monkeypatch, tmp_path / "c")
    first = _outcome(e, (x, z), 1)
    assert first[0] == "raise"
    calls = _count_lift(monkeypatch)
    assert _outcome(e, (x, z), 1) == first
    assert calls == []


def test_c2_a_stored_refusal_with_another_source_digest_is_a_miss(monkeypatch, tmp_path):
    e = x ** 2 - x + 1
    d = tmp_path / "c"
    _cache_on(monkeypatch, d)
    first = _outcome(e, (x, z), 1)
    f = _only_entry(d)
    entry = json.loads(f.read_text())
    entry["inputs"]["source_digest"] = "0" * 64
    f.write_text(json.dumps(entry))
    calls = _count_lift(monkeypatch)
    assert _outcome(e, (x, z), 1) == first
    assert calls != [], "the stored refusal was replayed across a different source digest"


# ---------------------------------------------------------------- c-4: the two commands that print CERTIFIABLE
def _wrong_entry_after_certify(monkeypatch, tmp_path, expr, syms):
    """certify() with a cache folder (as a library user turns it on), then that folder's entry for expr made wrong."""
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    d = tmp_path / "c"
    C.certify(_direct_family(expr, syms), cache_dir=d)
    f = _only_entry(d)
    entry = json.loads(f.read_text())
    _set_num(entry, expr + 1, syms)
    f.write_text(json.dumps(entry))


def test_c4_diagnose_prints_what_it_prints_with_no_cache(monkeypatch, tmp_path):
    from telperion.diagnose import diagnose_expr
    from telperion.parsing import parse_goal
    expr, syms = parse_goal("x*y + 1", "x,y")
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    want = diagnose_expr(expr, syms)
    _wrong_entry_after_certify(monkeypatch, tmp_path, expr, syms)
    assert diagnose_expr(expr, syms) == want


def test_c4_probe_prints_what_it_prints_with_no_cache(monkeypatch, tmp_path, capsys):
    from telperion.cli import main
    from telperion.parsing import parse_goal
    expr, syms = parse_goal("x*y + 1", "x,y")
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    rc0 = main(["probe", "x*y + 1", "--symbols", "x,y"])
    want = capsys.readouterr().out
    _wrong_entry_after_certify(monkeypatch, tmp_path, expr, syms)
    rc1 = main(["probe", "x*y + 1", "--symbols", "x,y"])
    assert (rc1, capsys.readouterr().out) == (rc0, want)


# ---------------------------------------------------------------- R-7: the worker path with a cache
def test_R7_the_worker_path_writes_entries_a_serial_run_reads(monkeypatch, tmp_path):
    import multiprocessing as mp
    try:
        mp.get_context("fork")
    except ValueError:
        pytest.skip("no fork context here: certify's worker path falls back to serial")
    from telperion import GridSpec, InequalityFamily
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    fam = InequalityFamily(name="CW", symbols=(x,), grid=GridSpec([("a", [1, 2, 3])]),
                           lean_name=lambda pt: f"cw_a{pt['a']}", target=lambda pt: x + pt["a"])
    d = tmp_path / "c"
    par = C.certify(fam, workers=2, cache_dir=d)
    assert len(_entries(d)) == 3
    hits = []
    real_get = K.DiskCache.get

    def get(self, key, *a, **k):
        got = real_get(self, key, *a, **k)
        if got is not None:
            hits.append(key)
        return got
    monkeypatch.setattr(K.DiskCache, "get", get)
    ser = C.certify(fam, cache_dir=d)
    assert len(hits) == 3
    assert [(i.lean_name, sp.srepr(i.corners[0].numerator), sp.srepr(i.corners[0].denominator))
            for i in par.instances] == [(i.lean_name, sp.srepr(i.corners[0].numerator),
                                         sp.srepr(i.corners[0].denominator)) for i in ser.instances]


# ---------------------------------------------------------------- the second staging (R1C-A46): gaps A and B
BIG = "9" * 5000            # past the interpreter's 4300-digit limit on int() of a string


def _plant(monkeypatch, tmp_path, expr, syms, lift, mutate=None, raw=None):
    """The fresh answer of (expr, syms, lift); then a genuine entry for it, and that entry's file changed by
    mutate(entry) (as JSON) or replaced by the bytes `raw`. Returns the fresh answer."""
    want = _fresh(monkeypatch, expr, syms, lift)
    d = tmp_path / "c"
    _cache_on(monkeypatch, d)
    assert _outcome(expr, syms, lift) == want
    f = _only_entry(d)
    if raw is not None:
        f.write_bytes(raw(json.loads(f.read_text())) if callable(raw) else raw)
    else:
        entry = json.loads(f.read_text())
        mutate(entry)
        f.write_text(json.dumps(entry))
    return want


def _set(path, value):
    """mutate(entry): entry[path[0]]...[path[-1]] = value."""
    def mutate(entry):
        node = entry
        for k in path[:-1]:
            node = node[k]
        node[path[-1]] = value
    return mutate


NAN = float("nan")
#: kind: (mutate, raw); x*y + 1 over (x, y), lift_max 0; the genuine num is [[[1, 1], "1"], [[0, 0], "1"]]
HOSTILE = {
    "oversized_num_coefficient": (_set(("num", 0, 1), BIG), None),
    "oversized_den_coefficient": (_set(("den", 0, 1), BIG), None),
    "oversized_rational_denominator": (_set(("num", 0, 1), "1/" + BIG), None),
    "deep_nesting": (None, b"[" * 100000 + b"]" * 100000),
    "number_for_list": (_set(("num",), 5), None),
    "item_not_pair": (_set(("num",), [5]), None),
    "monom_not_list": (_set(("num", 0, 0), 5), None),
    "wrong_arity_monom": (_set(("num", 0, 0), [1]), None),
    "negative_exponent": (_set(("num", 0, 0), [-1, 1]), None),
    "bool_exponent": (_set(("num", 0, 0), [True, True]), None),
    "float_exponent": (_set(("num", 0, 0), [1.0, 1.0]), None),
    "nan_exponent": (_set(("num", 0, 0), [NAN, 1]), None),
    "non_string_coefficient": (_set(("num", 0, 1), 1), None),
    "nan_coefficient": (_set(("num", 0, 1), NAN), None),
    "malformed_coefficient_string": (_set(("num", 0, 1), "1.5"), None),
    "zero_denominator_coefficient": (_set(("num", 0, 1), "1/0"), None),
    "inputs_not_dict": (_set(("inputs",), 5), None),
    "inputs_with_nan": (_set(("inputs", "lift_max"), NAN), None),
    "ok_not_bool": (_set(("ok",), 1), None),
    "entry_not_object": (None, b"[]"),
    "binary_garbage": (None, b"\xff\xfe\x00garbage"),
    "huge_json_integer": (None, lambda e: json.dumps(e).replace('"lift_max": 0', '"lift_max": ' + BIG).encode()),
}


@pytest.mark.parametrize("kind", list(HOSTILE))
def test_A_a_hostile_entry_is_a_miss_and_the_fresh_answer(monkeypatch, tmp_path, kind):
    """No exception raised while reading or decoding a stored entry escapes polya_certify: each hostile shape is a
    miss, and the call gets its fresh answer (a ValueError escaping would be a false refusal)."""
    mutate, raw = HOSTILE[kind]
    want = _plant(monkeypatch, tmp_path, x * y + 1, (x, y), 0, mutate, raw)
    assert _outcome(x * y + 1, (x, y)) == want
    assert CT._ACTIVE_CACHE.rejected == 1          # not silent: the rejected entry is counted


def test_A_a_huge_exponent_builds_no_polynomial_beyond_the_degree_bound(monkeypatch, tmp_path):
    """The bound: no term of a stored pair may exceed the total degree of the call's own normal form plus lift_max (a
    genuine pair IS that normal form times (1 + sum of syms)^lift_n, lift_n <= lift_max). Here 2 + 0."""
    want = _plant(monkeypatch, tmp_path, x * y + 1, (x, y), 0, _set(("num", 0, 0), [100000, 1]))
    degrees, real = [], sp.Poly

    def poly(*a, **k):
        p = real(*a, **k)
        degrees.append(p.total_degree())
        return p
    monkeypatch.setattr(sp, "Poly", poly)
    got = _outcome(x * y + 1, (x, y))
    monkeypatch.setattr(sp, "Poly", real)
    assert got == want
    assert max(degrees, default=0) <= 2, max(degrees)
    assert CT._ACTIVE_CACHE.rejected == 1


LIFT_PLANTS = {   # kind: (expr, syms, lift_max, the planted lift_n); x**2 - x + 1 certifies at lift 1 exactly
    "seven_at_lift_max_0": (x + 1, (x,), 0, 7),
    "negative": (x + 1, (x,), 0, -1),
    "true_bool": (x + 1, (x,), 0, True),
    "huge": (x + 1, (x,), 0, 10 ** 100),
    "two_within_lift_max_2": (x ** 2 - x + 1, (x,), 2, 2),
    "zero_within_lift_max_2": (x ** 2 - x + 1, (x,), 2, 0),
    "nan": (x + 1, (x,), 0, NAN),
    "float_one": (x + 1, (x,), 0, 1.0),
}


@pytest.mark.parametrize("kind", list(LIFT_PLANTS))
def test_B_a_planted_lift_n_is_not_returned(monkeypatch, tmp_path, kind):
    """No field of a stored entry reaches the returned certificate unchecked: a planted lift_n is a miss, and the
    call gets its fresh answer (lift_n included)."""
    expr, syms, lift, value = LIFT_PLANTS[kind]
    want = _plant(monkeypatch, tmp_path, expr, syms, lift, _set(("lift_n",), value))
    assert _outcome(expr, syms, lift) == want
    assert CT._ACTIVE_CACHE.rejected == 1


def test_B_the_one_predicate_checks_lift_n():
    """bb's c-1 with lift_n: the ONE predicate takes lift_n and lift_max, so a planted entry meets exactly the test a
    fresh answer meets. The pair for x**2 - x + 1 lifted once is accepted at lift_n 1 and refused at any other."""
    e = x ** 2 - x + 1
    num, den = sp.expand(e * (1 + x)), 1 + x
    assert C.polya_pair_certifies(e, (x,), num, den, lift_n=1, lift_max=2)
    for bad in (0, 2, 3, -1, True):
        assert not C.polya_pair_certifies(e, (x,), num, den, lift_n=bad, lift_max=2), bad


# ---------------------------------------------------------------- bb's ruling on the restage (RULING ecb9a37d)
def test_A_an_over_size_entry_is_a_miss_without_being_parsed(monkeypatch, tmp_path):
    """Bounded before it is parsed: an entry above cache.MAX_ENTRY_BYTES is a miss, counted, and json.loads never
    sees it (here a genuine entry padded past the bound)."""
    def pad(entry):
        entry["pad"] = " " * K.MAX_ENTRY_BYTES
    want = _plant(monkeypatch, tmp_path, x * y + 1, (x, y), 0, pad)
    parsed = []
    real_json = K.json

    class _Spy:
        dumps = staticmethod(real_json.dumps)

        @staticmethod
        def loads(s, *a, **k):
            parsed.append(len(s))
            return real_json.loads(s, *a, **k)
    monkeypatch.setattr(K, "json", _Spy)
    assert _outcome(x * y + 1, (x, y)) == want
    assert all(n <= K.MAX_ENTRY_BYTES for n in parsed), parsed
    assert CT._ACTIVE_CACHE.rejected == 1


CORPUS = {   # the row file's corpus: name -> (expr, syms, lift_max); certificates and stored refusals
    "xy_plus_1": (x * y + 1, (x, y), 0),
    "xy": (x * y, (x, y), 0),
    "x_plus_1": (x + 1, (x,), 0),
    "lifted_once_lift_max_1": (x ** 2 - x + 1, (x,), 1),
    "lifted_once_lift_max_2": (x ** 2 - x + 1, (x,), 2),
    "with_a_denominator": ((x + 1) / (x + 2), (x,), 0),
    "a_constant": (sp.Integer(2), (), 0),
    "refused_numerator": (x ** 2 * y - x + 1, (x, y), 0),
    "refused_after_lift": (x ** 2 - x + 1, (x, z), 1),
}


def test_A_the_size_bound_holds_the_corpus_with_margin(monkeypatch, tmp_path):
    """The bound's margin, measured: every entry the corpus writes is at most a hundredth of MAX_ENTRY_BYTES."""
    sizes = []
    for i, (expr, syms, lift) in enumerate(CORPUS.values()):
        d = tmp_path / f"c{i}"
        _cache_on(monkeypatch, d)
        _outcome(expr, syms, lift)
        sizes += [f.stat().st_size for f in _entries(d)]
    assert sizes and max(sizes) * 100 <= K.MAX_ENTRY_BYTES, (max(sizes), K.MAX_ENTRY_BYTES)


def test_A_a_file_not_owned_by_this_user_is_a_miss(monkeypatch, tmp_path):
    """(i) The owner check, as the kernel cache's: an entry must be a regular file owned by this process's user
    (os.getuid()). Independent of who runs it: the row makes this process's uid look like another one."""
    want = _plant(monkeypatch, tmp_path, x * y + 1, (x, y), 0, lambda e: None)
    real = os.getuid()
    monkeypatch.setattr(K.os, "getuid", lambda: real + 1)
    assert _outcome(x * y + 1, (x, y)) == want
    assert CT._ACTIVE_CACHE.rejected == 1


def _no_temporary_file_after(monkeypatch, tmp_path, name, broken):
    d = tmp_path / "c"
    _cache_on(monkeypatch, d)
    monkeypatch.setattr(K.os, name, broken)
    with pytest.raises(OSError):
        C.polya_certify(x * y + 1, (x, y))              # the write fails, as the fake file system says
    assert sorted(p.name for p in d.iterdir()) == []


def test_A_a_failed_move_leaves_no_temporary_file(monkeypatch, tmp_path):
    """(ii) A write whose move into place fails leaves no temporary file behind (a fake file system: os.replace
    raises)."""
    def broken(*a, **k):
        raise OSError("planted: the move fails")
    _no_temporary_file_after(monkeypatch, tmp_path, "replace", broken)


def test_A_a_failed_write_leaves_no_temporary_file(monkeypatch, tmp_path):
    """(ii) A write that fails before its move leaves no temporary file behind (a fake file system: os.fdopen
    raises)."""
    def broken(*a, **k):
        raise OSError("planted: the write fails")
    _no_temporary_file_after(monkeypatch, tmp_path, "fdopen", broken)


def test_B_a_true_pair_at_a_higher_power_than_fresh_is_a_miss(monkeypatch, tmp_path):
    """A planted pair that is TRUE but lifted one power more than fresh (lift 2 where the least is 1): a hit must
    equal the fresh answer in every field, so it is a miss, counted."""
    e = x ** 2 - x + 1
    lifter2 = sp.expand((1 + x) ** 2)

    def higher(entry):
        entry["num"] = K.encode_poly(sp.expand(e * lifter2), (x,))
        entry["den"] = K.encode_poly(lifter2, (x,))
        entry["lift_n"] = 2
    want = _plant(monkeypatch, tmp_path, e, (x,), 2, higher)
    assert want[3] == 1
    assert _outcome(e, (x,), 2) == want
    assert CT._ACTIVE_CACHE.rejected == 1


def test_B_the_one_predicate_checks_leastness():
    """Leastness (lift.py returns the least exponent): lift_n is 0, or the numerator one power lower has a failing
    coefficient. The pair for x**2 - x + 1 lifted twice is refused at lift_n 2; lifted once it is accepted at 1."""
    e = x ** 2 - x + 1
    once, twice = 1 + x, sp.expand((1 + x) ** 2)
    assert C.polya_pair_certifies(e, (x,), sp.expand(e * once), once, lift_n=1, lift_max=2)
    assert not C.polya_pair_certifies(e, (x,), sp.expand(e * twice), twice, lift_n=2, lift_max=2)


@pytest.mark.parametrize("item", list(CORPUS))
def test_B_a_hit_equals_the_fresh_answer_in_every_field(monkeypatch, tmp_path, item):
    """The invariant: over the row file's corpus, the answer from a hit equals the fresh one in every field (the
    pair, lift_n; or the refusal's type and text), and the second call IS a hit (nothing rejected)."""
    expr, syms, lift = CORPUS[item]
    want = _fresh(monkeypatch, expr, syms, lift)
    _cache_on(monkeypatch, tmp_path / "c")
    assert _outcome(expr, syms, lift) == want
    assert _outcome(expr, syms, lift) == want
    cache = CT._ACTIVE_CACHE
    assert (cache.hits, getattr(cache, "rejected", 0)) == (1, 0)


def test_iii_importing_certify_imports_neither_the_cache_nor_the_lifting_module():
    """bb's amended Q-2: the digest is taken at the cache's FIRST USE, so importing certify (in a fresh interpreter)
    imports neither telperion.cache nor telperion.lift."""
    import subprocess
    from child_env import child_env
    code = ("import importlib, json, sys; importlib.import_module('telperion.certify'); "
            "print(json.dumps([m in sys.modules for m in ('telperion.cache', 'telperion.lift')]))")
    r = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True, timeout=300,
                       env=child_env())
    assert r.returncode == 0, r.stderr[-2000:]
    assert json.loads(r.stdout.strip().splitlines()[-1]) == [False, False]


# ---------------------------------------------------------------- bb's review of 0eb4beb2: k-1 and k-2
def test_k1_a_fresh_answer_that_fails_its_own_check_is_loud_and_not_stored(monkeypatch, tmp_path,
                                                                           certifier_fault_expected):
    """k-1: a fresh answer that its own acceptance check refuses is a fault of the tool, not a claim with no such
    form: the fresh path raises CertifierInconsistencyError (NOT a ValueError, so no caller takes it for a refusal)
    and stores nothing. It DECLARES its rise of the fault count (k-4's frame)."""
    d = tmp_path / "c"
    _cache_on(monkeypatch, d)
    monkeypatch.setattr(CT, "polya_pair_certifies", lambda *a, **k: False)
    with pytest.raises(C.CertifierInconsistencyError) as exc:
        C.polya_certify(x * y + 1, (x, y))
    assert not isinstance(exc.value, ValueError) and not isinstance(exc.value, sp.PolynomialError)
    assert _entries(d) == []


def test_k2_a_named_pipe_under_the_right_key_is_a_miss_and_the_call_returns(monkeypatch, tmp_path):
    """k-2: a named pipe under the right key is a miss, counted, and the call RETURNS. Bounded, never a hang: the call
    runs in a thread; if it is still blocked after 10 seconds (the read waiting for a writer, as without O_NONBLOCK),
    the row opens the pipe's writer end to release it, then fails."""
    import threading
    if not hasattr(os, "mkfifo"):
        pytest.skip("no named pipes on this platform")
    want = _fresh(monkeypatch, x * y + 1, (x, y))
    d = tmp_path / "c"
    d.mkdir()
    _cache_on(monkeypatch, d)
    key = K.cert_key(K.cert_inputs(x * y + 1, (x, y), 0, C._certifier_digest()))
    fifo = d / f"{key}.json"
    os.mkfifo(fifo)
    got = []
    t = threading.Thread(target=lambda: got.append(_outcome(x * y + 1, (x, y))), daemon=True)
    t.start()
    t.join(10)
    blocked = t.is_alive()
    if blocked:                                   # release the blocked reader, then report
        w = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
        os.close(w)
        t.join(10)
    assert not blocked, "the read of a named pipe blocked (no O_NONBLOCK)"
    assert got == [want]
    assert CT._ACTIVE_CACHE.rejected == 1


# ------------------------------------------------ k-4: the fault is counted; the frame fails an undeclared rise
def _conftest():
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import conftest
    return conftest


def test_k4_control_the_frame_reports_an_undeclared_rise_by_name(monkeypatch, request, certifier_fault_expected):
    """The frame's reading and its verdicts: a forced fault raises the count by one (read from the loaded module); an
    undeclared rise is reported with the test's name; a declared rise that did not happen is reported (a stale
    declaration cannot hide a later one); a declared rise and a quiet test pass. This row's own rise is declared."""
    cf = _conftest()
    before = cf.certify_fault_count()
    monkeypatch.setattr(CT, "polya_pair_certifies", lambda *a, **k: False)
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    with pytest.raises(C.CertifierInconsistencyError):
        C.polya_certify(x + 1, (x,))
    assert cf.certify_fault_count() == before + 1
    said = cf.certify_fault_frame_verdict(1, False, request.node.nodeid)
    assert said is not None and request.node.nodeid in said
    stale = cf.certify_fault_frame_verdict(0, True, request.node.nodeid)
    assert stale is not None and request.node.nodeid in stale
    assert cf.certify_fault_frame_verdict(1, True, request.node.nodeid) is None
    assert cf.certify_fault_frame_verdict(0, False, request.node.nodeid) is None


def test_k4_a_worker_s_fault_reaches_the_parent_as_the_error_and_the_count(monkeypatch, tmp_path,
                                                                          certifier_fault_expected):
    """The multi-worker path: a fork worker's count is not the parent's. A worker's CertifierInconsistencyError comes
    back through the pool as the error itself, and the parent counts it where it crosses, so the frame sees it."""
    import multiprocessing as mp
    try:
        mp.get_context("fork")
    except ValueError:
        pytest.skip("no fork context here: certify's worker path falls back to serial")
    from telperion import GridSpec, InequalityFamily
    cf = _conftest()
    monkeypatch.setattr(CT, "_ACTIVE_CACHE", None)
    monkeypatch.setattr(CT, "polya_pair_certifies", lambda *a, **k: False)   # inherited by the fork workers
    fam = InequalityFamily(name="CF", symbols=(x,), grid=GridSpec([("a", [1, 2])]),
                           lean_name=lambda pt: f"cf_a{pt['a']}", target=lambda pt: x + pt["a"])
    before = cf.certify_fault_count()
    with pytest.raises(C.CertifierInconsistencyError):
        C.certify(fam, workers=2)
    assert cf.certify_fault_count() >= before + 1


def test_k4_control_a_declaration_belongs_to_its_own_test(request):
    """A declaration marks only the test that makes it (this row runs after the declaring rows above and declares
    nothing): a declaration that leaked would swallow an undeclared rise in another test."""
    assert _conftest().certifier_fault_declared(request) is False


# ---------------------------------------------------------------- Q-4: memoize's limits, documented
def test_Q4_memoize_documents_what_it_does_not_key_on():
    doc = " ".join((K.memoize.__doc__ or "").split()).lower()
    assert "keyword" in doc and "assumption" in doc, doc
