"""Every emitter class's code fingerprint equals main's recorded value, unless an item declares the move (R1C, the
public-claims train's follow-up; bb's ruling on that train's first commit, h-1 to h-6).

Why: the header of every emitted file carries an input-hash, and part of it is each emitter's code fingerprint
(workflow.Emitter.code_fingerprint: a hash of the class's source text and of every telperion base up the MRO, through
config_fingerprint). A change to an emitter's class body moves that hash, a comment or a docstring included, so it
changes emitted bytes. The first commit of this train changed one emitter's class docstring and moved its hash
while it said "no behaviour changes". This row makes such a move visible.

Rows:
- THE FINGERPRINT ROW. ONE test that always runs. For every Emitter subclass in the telperion package (the registry's
  own discovery, emitter_sensitivity.discover_emitters, plus a walk of every module whose syntax tree defines a class
  with a base named ...Emitter), the value of the product's own code_fingerprint() equals the record made at main
  ed8aee9b (tests/fixtures/r1c_emitter_fingerprints.json, by tests/fixtures/make_r1c_emitter_fingerprints.py), and
  the classes it cannot read are the record's, named with their reasons. A class named in DECLARED_MOVES is held
  to the NEW fingerprint its entry declares, not left out: a later change to a declared class fails as any other.
- DECLARED_MOVES: empty when the row came; the untyped-statements item's seven are its first entries, and the
  emitted-claims item's 21 follow (no class is in both). Each entry names the class, the item that moves its
  fingerprint, that item's [BC] line, and the class's NEW fingerprint. An entry whose new value equals the record's
  is refused (a needless declaration), as is one with an empty item or a [BC] line that does not start "[BC]".
  (bb's f-1.)
- LIVENESS. The row found at least as many classes as the registry's discovery, at least 150; the record holds every
  class of the registry; and every fingerprint has the base class Emitter among its MRO parts. A walk that found
  nothing fails here.

Limits:
- h-5: the fingerprint covers CLASS BODIES only. A module-level helper function or constant that an emitter uses is
  not seen; this is the function's own stated residual. So the row shows that no FINGERPRINT moved, not that no
  emitted byte moved.
- h-6: inspect's source text is what is hashed. The record was made under Python 3.14. ci.yml's test job runs this row
  under 3.11 (two legs: sympy 1.12 and the latest) and 3.14 (with the mcp extra). If inspect returns a different
  text for a class under 3.11 (a decorated class is the case to doubt), the row FAILS there, naming the class. That
  is a STOP, and a product finding of its own: a header hash that depends on the interpreter.
"""
from __future__ import annotations

import functools
import importlib.util
import json
from pathlib import Path

from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "tests" / "fixtures" / "r1c_emitter_fingerprints.json"
MAKER = ROOT / "tests" / "fixtures" / "make_r1c_emitter_fingerprints.py"
MAIN = "ed8aee9be6d887a56ed15ca261bf542bb6b85ff1"
#: "module:qualname" -> (the item that moves this class's fingerprint, that item's [BC] line, the NEW fingerprint the
#: class is held to). The untyped-statements item declares its seven (bb's f-1; its CHANGELOG section holds the
#: lines).
#: The item "claims inside emitted Lean" (R1C, F-1; bb's e-3) declares its 21: the twenty emitters whose class
#: body holds a corrected comment line, and PseudoExpectationDualityEmitter, whose class docstring line P22 it
#: corrects (bb's R-251), each counted once.
_UNTYPED = "R1C untyped statements (F-1)"
_UNTYPED_BC = ("[BC] An emitted statement one side of which is built of numerals only now carries the type its "
               "emitter states for its claim")
_EMITCLAIMS = "R1C claims inside emitted Lean (F-1)"
_EMITCLAIMS_BC = ("[BC] Comments inside the Lean text this emitter writes change (claims of a check are bounded to "
                  "whose check it was); statements, proofs and names are unchanged; the header's input-hash moves.")
DECLARED_MOVES: dict[str, tuple[str, str, str]] = {
    "telperion.emit:DirectPolyaEmitter": (
        _UNTYPED, _UNTYPED_BC + " (a constant goal, ℝ, its own skeleton; every first-route prove output gets "
                                "another input-hash)",
        "DirectPolyaEmitter=e46e5dbec5f1ac6a|Emitter=353fde948bcfa470"),
    "telperion.emit_facts:IdentityEmitter": (
        _UNTYPED, _UNTYPED_BC + " (ℝ)",
        "IdentityEmitter=57b32f402fdc710b|Emitter=353fde948bcfa470"),
    "telperion.emit_finite_decide:FiniteDecideEmitter": (
        _UNTYPED, _UNTYPED_BC + " (ℤ, or ℕ for a side with ^^^ or %)",
        "FiniteDecideEmitter=7da5dfde77fc68ae|Emitter=353fde948bcfa470"),
    "telperion.emit_integrality_gate:IntegralityGateEmitter": (
        _UNTYPED, _UNTYPED_BC + " (the _valuation copy, ℤ)",
        "IntegralityGateEmitter=23116eec82512b27|Emitter=353fde948bcfa470"),
    "telperion.emit_ns_ledger:AffineLedgerEmitter": (
        _UNTYPED, _UNTYPED_BC + " (ℝ)",
        "AffineLedgerEmitter=eb659858a8617453|Emitter=353fde948bcfa470"),
    "telperion.emit_padic:PadicValuationEmitter": (
        _UNTYPED, _UNTYPED_BC + " (ℤ; valuation_facts_lean writes integer-typed divisibility)",
        "PadicValuationEmitter=e8aef47d96a1d76d|Emitter=353fde948bcfa470"),
    "telperion.emit_spacing_tail:SpacingTailBoundEmitter": (
        _UNTYPED, _UNTYPED_BC + " (ℚ)",
        "SpacingTailBoundEmitter=1b661d5c3db4305e|Emitter=353fde948bcfa470"),
    "telperion.emit_affine_hull_dominance:AffineHullDominanceEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "AffineHullDominanceEmitter=9ebfff616f81436c|Emitter=353fde948bcfa470"),
    "telperion.emit_anchored_monotone_extension:AnchoredMonotoneExtensionEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "AnchoredMonotoneExtensionEmitter=71ad00340799ec48|Emitter=353fde948bcfa470"),
    "telperion.emit_baez_duarte:BaezDuarteEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "BaezDuarteEmitter=1bbf203eb730004f|Emitter=353fde948bcfa470"),
    "telperion.emit_bragg_amplitude:BraggAmplitudeEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "BraggAmplitudeEmitter=a15a1972f57c32da|Emitter=353fde948bcfa470"),
    "telperion.emit_complex_re_im_split:ComplexReImSplitEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "ComplexReImSplitEmitter=928e313237b07c42|Emitter=353fde948bcfa470"),
    "telperion.emit_concave_pooled_induction:ConcavePooledInductionEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "ConcavePooledInductionEmitter=05d793df527e830e|Emitter=353fde948bcfa470"),
    "telperion.emit_continuous_barrier:ContinuousBarrierEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "ContinuousBarrierEmitter=b6ec139d9355e7dd|Emitter=353fde948bcfa470"),
    "telperion.emit_disjoint_discs:DisjointDiscsEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "DisjointDiscsEmitter=c6ce09925238caa6|Emitter=353fde948bcfa470"),
    "telperion.emit_exp_enclosure:ExpEnclosureEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "ExpEnclosureEmitter=5bf76aab351eaad2|Emitter=353fde948bcfa470"),
    "telperion.emit_exp_laurent_identity:ExpLaurentIdentityEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "ExpLaurentIdentityEmitter=39f39ef3bba30ca7|Emitter=353fde948bcfa470"),
    "telperion.emit_gevrey_majorant:GevreyMajorantEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "GevreyMajorantEmitter=b59e2a05a8335e9d|Emitter=353fde948bcfa470"),
    "telperion.emit_interval_gram_inertia:IntervalGramInertiaEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "IntervalGramInertiaEmitter=6802a1f5591501df|Emitter=353fde948bcfa470"),
    "telperion.emit_leakage_dictionary:LeakageDictionaryEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "LeakageDictionaryEmitter=801f73a760ba17d0|Emitter=353fde948bcfa470"),
    "telperion.emit_logconvex_interp:LogConvexInterpEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "LogConvexInterpEmitter=7cddb873630bd300|Emitter=353fde948bcfa470"),
    "telperion.emit_monomial_ladder:MonomialLadderEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "MonomialLadderEmitter=c2289d0ad63bbcf9|Emitter=353fde948bcfa470"),
    "telperion.emit_pe_duality:PseudoExpectationDualityEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "PseudoExpectationDualityEmitter=7e97e5b6ffc15740|Emitter=353fde948bcfa470"),
    "telperion.emit_recursion_closure:RecursionClosureEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "RecursionClosureEmitter=a8ca33b99a9b7ddb|Emitter=353fde948bcfa470"),
    "telperion.emit_rpow_budget:RpowBudgetEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "RpowBudgetEmitter=c46e32d4e946921d|Emitter=353fde948bcfa470"),
    "telperion.emit_transcendental_enclosure:TranscendentalEnclosureEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "TranscendentalEnclosureEmitter=e139fcd04476e702|Emitter=353fde948bcfa470"),
    "telperion.emit_twofreq_offline:TwoFreqOfflineEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "TwoFreqOfflineEmitter=3a89f0ffe50c3a78|Emitter=353fde948bcfa470"),
    "telperion.emit_twopoint_moment:TwoPointMomentEmitter":
        (_EMITCLAIMS, _EMITCLAIMS_BC, "TwoPointMomentEmitter=d8c83667bd1f3f53|Emitter=353fde948bcfa470"),
}


def moved(recorded: dict, now: dict, declared: dict) -> list:
    """The classes whose fingerprint now differs from what they are held to: the declared NEW value for a declared
    class, the record for every other (a class in one table only counts as differing)."""
    want = {**recorded, **{k: v[2] for k, v in declared.items()}}
    return [k for k in sorted(set(want) | set(now)) if want.get(k) != now.get(k)]


def bad_declarations(recorded: dict, declared: dict) -> list:
    """Declared entries that are malformed or needless: an empty item, a [BC] line not starting "[BC]", a new value
    with no "Emitter=" part, or a new value equal to the record's."""
    out = []
    for k, (item, bc, new) in declared.items():
        if not item.strip() or not bc.startswith("[BC]") or not any(p.startswith("Emitter=") for p in new.split("|")):
            out.append((k, "malformed"))
        elif recorded.get(k) == new:
            out.append((k, "needless: the new value equals the record's"))
    return out


def _maker():
    spec = importlib.util.spec_from_file_location("make_r1c_emitter_fingerprints", MAKER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@functools.lru_cache(maxsize=1)
def _now() -> dict:
    """This tree's record, from a fresh interpreter (the maker's own compute(), with the suite's child environment)."""
    return _maker().compute(child_env(PYTHONDONTWRITEBYTECODE="1"))


def _record() -> dict:
    return json.loads(RECORD.read_text(encoding="utf-8"))


def test_every_emitter_fingerprint_equals_the_record_but_for_declared_moves():
    rec, now = _record(), _now()
    held = {**rec["fingerprints"], **{k: v[2] for k, v in DECLARED_MOVES.items()}}
    diff = moved(rec["fingerprints"], now["fingerprints"], DECLARED_MOVES)
    assert diff == [], (f"{len(diff)} emitter class(es) whose code fingerprint differs from main's record (a change "
                        f"inside the class body moves the header's input-hash): " + "; ".join(
                            f"{k}: {held.get(k, '(absent)')} -> {now['fingerprints'].get(k, '(absent)')}"
                            for k in diff))
    assert now["not_read"] == rec["not_read"], ("the classes or modules not read differ from the record",
                                                 now["not_read"], rec["not_read"])


def test_declared_moves_name_an_item_its_bc_line_and_a_new_fingerprint():
    assert bad_declarations(_record()["fingerprints"], DECLARED_MOVES) == []


def test_control_a_declared_class_is_held_to_its_new_value_not_left_out():
    """bb's f-1, on made-up tables: a declared class at its new value passes; changed once more, it fails."""
    rec = {"m:A": "A=1|Emitter=0", "m:B": "B=1|Emitter=0"}
    declared = {"m:A": ("item X", "[BC] A's text changes", "A=2|Emitter=0")}
    assert moved(rec, {"m:A": "A=2|Emitter=0", "m:B": "B=1|Emitter=0"}, declared) == []
    assert moved(rec, {"m:A": "A=3|Emitter=0", "m:B": "B=1|Emitter=0"}, declared) == ["m:A"]
    assert moved(rec, {"m:A": "A=2|Emitter=0", "m:B": "B=2|Emitter=0"}, declared) == ["m:B"]


def test_control_a_needless_or_malformed_declaration_is_refused():
    rec = {"m:A": "A=1|Emitter=0"}
    assert bad_declarations(rec, {"m:A": ("item X", "[BC] text", "A=1|Emitter=0")}) == [
        ("m:A", "needless: the new value equals the record's")]
    assert bad_declarations(rec, {"m:A": ("", "[BC] text", "A=2|Emitter=0")}) == [("m:A", "malformed")]
    assert bad_declarations(rec, {"m:A": ("item X", "no tag", "A=2|Emitter=0")}) == [("m:A", "malformed")]
    assert bad_declarations(rec, {"m:A": ("item X", "[BC] text", "A=2")}) == [("m:A", "malformed")]


def test_fingerprint_row_is_live():
    rec, now = _record(), _now()
    assert rec["made_at"] == MAIN, rec["made_at"]
    assert now["registry_count"] >= 150, now["registry_count"]
    assert len(now["fingerprints"]) >= now["registry_count"], (len(now["fingerprints"]), now["registry_count"])
    assert set(rec["registry"]) <= set(rec["fingerprints"]) | set(rec["not_read"]), "a registry class is not recorded"
    no_base = [k for k, v in now["fingerprints"].items() if not any(p.startswith("Emitter=") for p in v.split("|"))]
    assert no_base == [], f"fingerprints without the base class Emitter among their MRO parts: {no_base}"
