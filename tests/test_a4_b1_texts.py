"""a-4 c7: the generator of b-1's Lean texts, telperion.interval_v2_texts (R2_1A_A4_NOTE v0.2, 4a2bb56b, section 3.8;
Q-7).

It WRITES, for fixed generic inputs, the texts b-1 compiles; it compiles nothing and runs no Lean. The texts:
- S-4's forgeries and twins, S4-1 to S4-12, one decide per file (a forgery must fail at b-1, a twin must compile);
- the Lean twins of Q-7: LT-1 to LT-3 (Lean's Euclidean `/` on -7, 7 and 2, -2) and LT-4 to LT-7 (one equality per
  op, and RI.logOK true on S4-7's twin), each by `decide +kernel`, each with a failing twin (the hi value plus one, or
  false);
- the small generic example, each op (inv, sqrt, pi, log) once, closed by lowerOK and upperOK.

The rows: each output's sha256 pinned (tests/fixtures/a4_b1_texts_sha256.json); each value in a text equal to what the
Python mirrors compute; every cap applied (the guard, the k bound, the A/S bound, the r cap); never q = 0 in lowerOK or
upperOK (bb's note on c5); one theorem per file but the example; nothing written into the repository; one command that
writes them all and prints the md5 list for b-1's gate; no Lean run. Generic numbers only (bb n-3).

a-4 c8 (bb's Q-5, REVIEW_W1A_B1_NOTE_v0.1_bb.md 099f69f7): for each of the 20 texts expected to fail, the generator
also writes a REFUTATION, expected to compile: the forged fact's negation, by the same `decide +kernel` (`… = false`,
`¬ (…)`, `… ≠ ⟨…⟩`); lt_7_fails' refutation is lt_7 itself, named in the manifest, with no file of its own. A forgery
MATCHes when its refutation built clean AND the forgery did not build; the first error's kind and words are MEASURED,
never gated. The rows R1 to R4: each forgery's refutation is its forged fact negated (not restated, not another fact),
and the Python mirrors, run on the texts' own numbers, find the forged fact false and the refutation true; the manifest
pairs each forgery with its twin and its refutation; the rule is written in the manifest and the docstring; a
refutation is refused for a fact its mirror decides true."""
from __future__ import annotations

import hashlib
import importlib
import json
import re
from pathlib import Path

import mpmath as mp
import pytest

from telperion.emit_scaled_interval_eval import sie_exp
from telperion.interval_ops_v2 import (sie_inv, sie_log, sie_log_ok, sie_nonneg_ok, sie_pi, sie_pos_ok, sie_sqrt,
                                       sie_subset)

from a4_ref import reference
from test_a4_rows import lean_div

ROOT = Path(__file__).resolve().parents[1]
SHA_FIXTURE = Path(__file__).resolve().parent / "fixtures" / "a4_b1_texts_sha256.json"
FORM = "scaled_interval_eval REFUSED: "

NAMES = (["s4_1_forgery", "s4_1_twin", "s4_2_forgery", "s4_2_twin", "s4_3_forgery", "s4_3_twin", "s4_4_forgery",
          "s4_4_twin", "s4_5_forgery", "s4_5_twin", "s4_6_forgery", "s4_6_twin", "s4_7_forgery", "s4_7_twin",
          "s4_8_forgery", "s4_8_twin", "s4_9_forgery_lo_zero", "s4_9_forgery_lo_negative", "s4_9_twin",
          "s4_10_forgery", "s4_10_twin", "s4_11_forgery", "s4_11_twin", "s4_12_forgery", "s4_12_twin"]
         + [f"lt_{k}{s}" for k in range(1, 8) for s in ("", "_fails")]
         + ["example_each_op"])
#: c8: the refutation texts, after the 40 of c7, in their forgeries' order (19 files; lt_7 serves lt_7_fails)
REFUTATIONS = ([f"s4_{k}_refutation" for k in range(1, 9)]
               + ["s4_9_refutation_lo_zero", "s4_9_refutation_lo_negative"]
               + [f"s4_{k}_refutation" for k in (10, 11, 12)]
               + [f"lt_{k}_refutation" for k in range(1, 7)])
NAMES = NAMES + REFUTATIONS
#: each of the 20 forgeries, in the texts' order: (its twin, its refutation)
PAIRS = {**{f"s4_{k}_forgery": (f"s4_{k}_twin", f"s4_{k}_refutation") for k in range(1, 9)},
         "s4_9_forgery_lo_zero": ("s4_9_twin", "s4_9_refutation_lo_zero"),
         "s4_9_forgery_lo_negative": ("s4_9_twin", "s4_9_refutation_lo_negative"),
         **{f"s4_{k}_forgery": (f"s4_{k}_twin", f"s4_{k}_refutation") for k in (10, 11, 12)},
         **{f"lt_{k}_fails": (f"lt_{k}", f"lt_{k}_refutation") for k in range(1, 7)},
         "lt_7_fails": ("lt_7", "lt_7")}


def _G():
    """The new module, imported when called, so that the other rows run while it does not exist (RED)."""
    return importlib.import_module("telperion.interval_v2_texts")


def _texts() -> dict:
    return {t.name: t for t in _G().b1_texts()}


def _prop(text: str) -> str:
    """The one theorem's statement: between `theorem <name> :` and `:= by decide +kernel`."""
    m = re.search(r"^theorem \w+ : (.*) := by decide \+kernel$", text, re.M)
    assert m, text
    return m.group(1)


# ---------------------------------------------------------------- the set, the pins, the one-theorem rule
def test_T1_the_generator_makes_exactly_the_named_texts():
    assert [t.name for t in _G().b1_texts()] == NAMES


def test_T2_each_texts_sha256_is_pinned():
    pins = json.loads(SHA_FIXTURE.read_text(encoding="utf-8"))
    got = {t.name: hashlib.sha256(t.body.encode("utf-8")).hexdigest() for t in _G().b1_texts()}
    assert got == pins


def test_T3_one_theorem_per_file_but_the_example():
    for name, t in _texts().items():
        if name == "example_each_op":
            continue
        assert len(re.findall(r"(?m)^theorem ", t.body)) == 1, name
        assert t.body.count(":= by decide +kernel") == 1, name


# ---------------------------------------------------------------- each value equals the mirror's
def _box(a) -> str:
    return f"⟨{a[0]}, {a[1]}⟩"


def _arg(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


SUBSET_ROWS = {  # row: (op term, the mirror's box, the side moved in)
    1: ("RI.inv 10 ⟨3, 3⟩", lambda: sie_inv(10, (3, 3)), "lo"),
    2: ("RI.inv 10 ⟨3, 3⟩", lambda: sie_inv(10, (3, 3)), "hi"),
    3: ("RI.sqrt 100 ⟨5, 5⟩", lambda: sie_sqrt(100, (5, 5)), "lo"),
    4: ("RI.sqrt 100 ⟨5, 5⟩", lambda: sie_sqrt(100, (5, 5)), "hi"),
    5: ("RI.pi 100000", lambda: sie_pi(10 ** 5), "lo"),
    6: ("RI.pi 100000", lambda: sie_pi(10 ** 5), "hi"),
}


@pytest.mark.parametrize("row", list(SUBSET_ROWS))
def test_T4_s4_subset_texts_hold_the_mirrors_boxes(row):
    term, box, side = SUBSET_ROWS[row]
    T = box()
    F = (T[0] + 1, T[1]) if side == "lo" else (T[0], T[1] - 1)      # the twin moved one unit inward at one side
    texts = _texts()
    tw, fo = texts[f"s4_{row}_twin"], texts[f"s4_{row}_forgery"]
    assert _prop(tw.body) == f"RI.subset ({term}) {_box(T)} = true" and tw.expect == "compiles"
    assert _prop(fo.body) == f"RI.subset ({term}) {_box(F)} = true" and fo.expect == "fails"


def _log_case(S, a):
    (A, B), ((ka, na, ra), (kb, nb, rb)) = sie_log(S, a)
    return A, B, ka, na, kb, nb, ra, rb


def _logok(S, a, A, B, ka, na, kb, nb, ra, rb) -> str:
    return (f"RI.logOK {S} {_box(a)} {_arg(A)} {_arg(B)} {ka} {na} {kb} {nb} {_arg(ra)} {_arg(rb)}")


@pytest.mark.parametrize("side", ["lo", "hi"])
def test_T4_s4_log_texts_hold_the_mirrors_values(side):
    S, a = 10 ** 6, (7 * 10 ** 6, 7 * 10 ** 6)
    A, B, ka, na, kb, nb, ra, rb = _log_case(S, a)
    with reference(S, *a, A, B):
        v = mp.log(7) * S
        fl, ce = int(mp.floor(v)), int(mp.ceil(v))
    if side == "lo":
        A2 = fl + 1
        k2, n2, r2 = sie_exp(S, (A2, A2))[1]
        forged = (S, a, A2, B, k2, n2, kb, nb, r2, rb)
    else:
        B2 = ce - 1
        k2, n2, r2 = sie_exp(S, (B2, B2))[1]
        forged = (S, a, A, B2, ka, na, k2, n2, ra, r2)
    row = 7 if side == "lo" else 8
    texts = _texts()
    assert sie_log_ok(S, a, A, B, ka, na, kb, nb, ra, rb) is True and sie_log_ok(*forged) is False
    assert _prop(texts[f"s4_{row}_twin"].body) == _logok(S, a, A, B, ka, na, kb, nb, ra, rb) + " = true"
    assert _prop(texts[f"s4_{row}_forgery"].body) == _logok(*forged) + " = true"
    assert texts[f"s4_{row}_twin"].expect == "compiles" and texts[f"s4_{row}_forgery"].expect == "fails"


def test_T4_s4_refusal_texts():
    t = _texts()
    assert _prop(t["s4_9_forgery_lo_zero"].body) == "RI.posOK ⟨0, 5⟩ = true"
    assert _prop(t["s4_9_forgery_lo_negative"].body) == "RI.posOK ⟨-3, 7⟩ = true"
    assert _prop(t["s4_9_twin"].body) == "RI.posOK ⟨1, 5⟩ = true"
    assert _prop(t["s4_10_forgery"].body) == "RI.nonnegOK ⟨-1, 5⟩ = true"
    assert _prop(t["s4_10_twin"].body) == "RI.nonnegOK ⟨0, 5⟩ = true"
    S = 10 ** 6
    twin_box = (S, 5 * S)
    A, B, ka, na, kb, nb, ra, rb = _log_case(S, twin_box)
    assert sie_log_ok(S, (0, 5 * S), A, B, ka, na, kb, nb, ra, rb) is False
    assert _prop(t["s4_11_forgery"].body) == _logok(S, (0, 5 * S), A, B, ka, na, kb, nb, ra, rb) + " = true"
    assert _prop(t["s4_11_twin"].body) == _logok(S, twin_box, A, B, ka, na, kb, nb, ra, rb) + " = true"
    assert _prop(t["s4_12_forgery"].body) == "(0 : ℤ) < 0" and _prop(t["s4_12_twin"].body) == "(0 : ℤ) < 1"
    for name in ("s4_9_forgery_lo_zero", "s4_9_forgery_lo_negative", "s4_10_forgery", "s4_11_forgery",
                 "s4_12_forgery"):
        assert t[name].expect == "fails", name
    for name in ("s4_9_twin", "s4_10_twin", "s4_11_twin", "s4_12_twin"):
        assert t[name].expect == "compiles", name


LT_EUCLID = {1: (-7, 2), 2: (7, -2), 3: (-7, -2)}


@pytest.mark.parametrize("k", list(LT_EUCLID))
def test_T5_lt_euclidean_twins_hold_lean_division(k):
    a, b = LT_EUCLID[k]
    q = lean_div(a, b)
    t = _texts()
    lhs = f"({a} : ℤ) / {b}"
    assert _prop(t[f"lt_{k}"].body) == f"{lhs} = {q}" and t[f"lt_{k}"].expect == "compiles"
    assert _prop(t[f"lt_{k}_fails"].body) == f"{lhs} = {q + 1}" and t[f"lt_{k}_fails"].expect == "fails"


LT_OPS = {4: ("RI.inv 10 ⟨3, 3⟩", lambda: sie_inv(10, (3, 3))),
          5: ("RI.sqrt 100 ⟨5, 5⟩", lambda: sie_sqrt(100, (5, 5))),
          6: ("RI.pi 100000", lambda: sie_pi(10 ** 5))}


@pytest.mark.parametrize("k", list(LT_OPS))
def test_T5_lt_op_twins_hold_the_mirrors_boxes(k):
    term, box = LT_OPS[k]
    lo, hi = box()
    t = _texts()
    assert _prop(t[f"lt_{k}"].body) == f"{term} = ⟨{lo}, {hi}⟩" and t[f"lt_{k}"].expect == "compiles"
    assert _prop(t[f"lt_{k}_fails"].body) == f"{term} = ⟨{lo}, {hi + 1}⟩" and t[f"lt_{k}_fails"].expect == "fails"


def test_T5_lt_7_log_ok_on_s4_7s_twin():
    S, a = 10 ** 6, (7 * 10 ** 6, 7 * 10 ** 6)
    A, B, ka, na, kb, nb, ra, rb = _log_case(S, a)
    t = _texts()
    assert _prop(t["lt_7"].body) == _logok(S, a, A, B, ka, na, kb, nb, ra, rb) + " = true"
    assert _prop(t["lt_7_fails"].body) == _logok(S, a, A, B, ka, na, kb, nb, ra, rb) + " = false"
    assert t["lt_7"].expect == "compiles" and t["lt_7_fails"].expect == "fails"


# ---------------------------------------------------------------- every cap, and never q = 0
def _refused(fn, *args) -> bool:
    try:
        fn(*args)
    except ValueError as exc:
        return str(exc).startswith(FORM)
    return False


def test_T6_never_q_zero():
    G = _G()
    assert _refused(G.lowerok_prop, 10 ** 6, (1, 2), 1, 0) and _refused(G.upperok_prop, 10 ** 6, (1, 2), 1, 0)
    assert _refused(G.lowerok_prop, 10 ** 6, (1, 2), 1, -3)
    found = 0
    for t in G.b1_texts():
        for m in re.finditer(r"RI\.(lowerOK|upperOK) \S+ \S+ \(?(-?\d+)\)? (\d+) = true", t.body):
            found += 1
            assert int(m.group(3)) > 0, (t.name, m.group(0))
    assert found >= 2                                   # the example's two closing facts


@pytest.mark.parametrize("cap", ["the guard", "the k bound", "the A/S bound", "the r cap"])
def test_T7_the_generator_applies_every_cap(cap):
    G = _G()
    S, a = 10 ** 6, (7 * 10 ** 6, 7 * 10 ** 6)
    A, B, ka, na, kb, nb, ra, rb = _log_case(S, a)
    args = {"the guard": (S, (7.0e6, 7.0e6), A, B, ka, na, kb, nb, ra, rb),
            "the k bound": (S, a, A, B, ka + 3, na, kb, nb, ra, rb),
            "the A/S bound": (S, a, 2 ** 13 * S, B, sie_exp(S, (2 ** 13 * S,) * 2)[1][0], na, kb, nb, ra, rb),
            "the r cap": (S, a, A, B, ka, na, kb, nb, 2 ** 12 + 1, rb)}[cap]
    assert _refused(G.logok_prop, *args), cap


# ---------------------------------------------------------------- the example, the writer, the command, no Lean
def test_T8_the_example_has_each_op_once_and_its_two_closing_facts():
    body = _texts()["example_each_op"].body
    for op in ("RI.inv ", "RI.sqrt ", "RI.pi ", "RI.logOK "):
        assert body.count(op) == 1, op
    assert body.count("RI.lowerOK ") == 1 and body.count("RI.upperOK ") == 1


def test_T9_the_writer_writes_into_its_folder_only(tmp_path):
    G = _G()
    listed = G.write_b1_texts(tmp_path / "run")
    files = sorted(p.name for p in (tmp_path / "run").iterdir())
    assert sorted(name for _, name in listed) == files and len(files) == len(NAMES) + 1     # and MANIFEST.json
    for md5, name in listed:
        assert hashlib.md5((tmp_path / "run" / name).read_bytes()).hexdigest() == md5
    with pytest.raises(ValueError):
        G.write_b1_texts(tmp_path / "run")             # nothing is overwritten
    inside = ROOT / "b1_texts_must_not_be_written_here"
    with pytest.raises(ValueError):
        G.write_b1_texts(inside)                       # nothing is written into the repository
    assert not inside.exists()


def test_T10_one_command_writes_them_all_and_prints_the_md5_list(tmp_path, capsys):
    G = _G()
    assert G.main([str(tmp_path / "run")]) == 0
    lines = [ln for ln in capsys.readouterr().out.splitlines() if ln.strip()]
    pairs = [ln.split() for ln in lines]
    assert len(pairs) == len(NAMES) + 1
    for md5, name in pairs:
        assert hashlib.md5((tmp_path / "run" / name).read_bytes()).hexdigest() == md5


def test_T11_the_module_runs_no_lean():
    src = Path(_G().__file__).read_text(encoding="utf-8")
    for word in ("subprocess", "os.system", "Popen", "lake ", "\"lean\"", "'lean'"):
        assert word not in src, word


def test_T12_the_mirrors_of_posOK_and_nonnegOK():
    """RI.posOK a = decide (0 < a.lo) and RI.nonnegOK a = decide (0 <= a.lo) (the v2 prelude), mirrored for the
    generator's expected outcomes of S4-9 and S4-10."""
    from telperion import interval_ops_v2 as ops
    pos, nonneg = getattr(ops, "sie_pos_ok"), getattr(ops, "sie_nonneg_ok")
    assert pos((0, 5)) is False and pos((-3, 7)) is False and pos((1, 5)) is True
    assert nonneg((-1, 5)) is False and nonneg((0, 5)) is True
    assert _refused(pos, (1.0, 5)) and _refused(nonneg, (1, 2, 3))


# ---------------------------------------------------------------- c8: the refutation texts (bb's Q-5)
_BOX = r"⟨(-?\d+), (-?\d+)⟩"
RULE_WORDS = ("forgery MATCHes when its refutation built clean AND the forgery did not build",
              "MEASURED, never gated")


def _int(tok: str) -> int:
    return int(tok.strip("()"))


def _op_box(term: str):
    """The box an op term denotes, by the Python mirror, from the term's own numbers."""
    m = re.fullmatch(rf"RI\.(inv|sqrt) (\d+) {_BOX}", term)
    if m:
        return (sie_inv if m[1] == "inv" else sie_sqrt)(int(m[2]), (int(m[3]), int(m[4])))
    m = re.fullmatch(r"RI\.pi (\d+)", term)
    assert m, term
    return sie_pi(int(m[1]))


def _bool(lhs: str) -> bool:
    """A Bool-valued check, by its Python mirror, from the text's own numbers."""
    m = re.fullmatch(rf"RI\.subset \((.+)\) {_BOX}", lhs)
    if m:
        return sie_subset(_op_box(m[1]), (int(m[2]), int(m[3])))
    m = re.fullmatch(rf"RI\.logOK (\d+) {_BOX} (.+)", lhs)
    if m:
        rest = [_int(x) for x in m[4].split()]
        assert len(rest) == 8, lhs
        return sie_log_ok(int(m[1]), (int(m[2]), int(m[3])), *rest)
    m = re.fullmatch(rf"RI\.(posOK|nonnegOK) {_BOX}", lhs)
    assert m, lhs
    return (sie_pos_ok if m[1] == "posOK" else sie_nonneg_ok)((int(m[2]), int(m[3])))


def _holds(prop: str) -> bool:
    """Whether a text's proposition is true, by the Python mirrors (lean_div for Lean's `/`), from its own numbers."""
    m = re.fullmatch(r"¬ \((.*)\)", prop)
    if m:
        return not _holds(m[1])
    m = re.fullmatch(r"(.*) = (true|false)", prop)
    if m:
        return _bool(m[1]) == (m[2] == "true")
    m = re.fullmatch(r"\((-?\d+) : ℤ\) < (-?\d+)", prop)
    if m:
        return int(m[1]) < int(m[2])
    m = re.fullmatch(r"\((-?\d+) : ℤ\) / (-?\d+) = (-?\d+)", prop)
    if m:
        return lean_div(int(m[1]), int(m[2])) == int(m[3])
    m = re.fullmatch(rf"(RI\..+) (=|≠) {_BOX}", prop)
    assert m, prop
    equal = _op_box(m[1]) == (int(m[3]), int(m[4]))
    return equal if m[2] == "=" else not equal


def _negation(prop: str) -> str:
    """The forged fact negated, as bb's Q-5 gives it: `= true` <-> `= false`, a box equality as `≠`, else `¬ (…)`."""
    if prop.endswith(" = true"):
        return prop[: -len(" = true")] + " = false"
    if prop.endswith(" = false"):
        return prop[: -len(" = false")] + " = true"
    m = re.fullmatch(rf"(RI\..+) = ({_BOX})", prop)
    if m:
        return f"{m[1]} ≠ {m[2]}"
    return f"¬ ({prop})"


@pytest.mark.parametrize("forgery", list(PAIRS))
def test_R1_each_forgerys_refutation_is_its_forged_fact_negated_and_the_mirror_holds_it(forgery):
    twin, refutation = PAIRS[forgery]
    t = _texts()
    fo, ref = t[forgery], t[refutation]
    assert (fo.role, fo.expect, fo.twin, fo.refutation) == ("forgery", "fails", twin, refutation)
    assert ref.expect == "compiles" and ref.refutes == forgery
    assert ref.role == ("twin" if refutation == "lt_7" else "refutation")
    P, R = _prop(fo.body), _prop(ref.body)
    assert R == _negation(P), (P, R)                    # the forged fact itself, negated; not restated, not another
    assert _holds(P) is False and _holds(R) is True, (P, R)


def _manifest(tmp_path) -> dict:
    _G().write_b1_texts(tmp_path / "run")
    return json.loads((tmp_path / "run" / "MANIFEST.json").read_text(encoding="utf-8"))


def test_R2_the_manifest_pairs_each_forgery_with_its_twin_and_its_refutation(tmp_path):
    entries = {e["name"]: e for e in _manifest(tmp_path)["texts"]}
    assert list(entries) == NAMES
    assert {e["role"] for e in entries.values()} == {"forgery", "twin", "refutation", "example"}
    forgeries = [n for n, e in entries.items() if e["role"] == "forgery"]
    assert forgeries == list(PAIRS)
    assert forgeries == [n for n, e in entries.items() if e["expect"] == "fails"]          # every "fails" text
    for f in forgeries:
        twin, refutation = PAIRS[f]
        assert (entries[f]["twin"], entries[f]["refutation"]) == (twin, refutation), f
        assert entries[twin]["expect"] == "compiles" and entries[refutation]["expect"] == "compiles", f
        assert entries[refutation]["refutes"] == f, f
    assert [n for n, e in entries.items() if e["role"] == "refutation"] == REFUTATIONS       # 19 files, no duplicate
    assert entries["lt_7"]["role"] == "twin" and entries["lt_7"]["refutes"] == "lt_7_fails"


def test_R3_the_outcome_rule_is_written_in_the_manifest_and_the_docstring(tmp_path):
    rule = _manifest(tmp_path)["rule"]
    doc = " ".join(_G().__doc__.split())
    for words in RULE_WORDS:
        assert words in rule and words in doc, words


def test_R4_a_refutation_is_refused_for_a_fact_its_mirror_decides_true():
    G = _G()
    assert _refused(G.refutation_text, "x_refutation", "x_forgery", "RI.posOK ⟨1, 5⟩ = false", True)
    t = G.refutation_text("x_refutation", "x_forgery", "RI.posOK ⟨0, 5⟩ = false", False)
    assert (t.name, t.expect, t.role, t.refutes) == ("x_refutation", "compiles", "refutation", "x_forgery")
    assert _prop(t.body) == "RI.posOK ⟨0, 5⟩ = false"
