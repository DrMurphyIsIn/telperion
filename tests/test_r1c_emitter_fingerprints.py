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
  the classes it cannot read are the record's, named with their reasons. The only exceptions are the entries of
  DECLARED_MOVES.
- DECLARED_MOVES: empty in this commit. Each later entry names the class, the item that moves its fingerprint, and
  that item's [BC] line.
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
#: "module:qualname" -> (the item that moves this class's fingerprint, that item's [BC] line). Empty in this commit.
DECLARED_MOVES: dict[str, tuple[str, str]] = {}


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
    keys = sorted(set(rec["fingerprints"]) | set(now["fingerprints"]))
    moved = [k for k in keys if rec["fingerprints"].get(k) != now["fingerprints"].get(k) and k not in DECLARED_MOVES]
    assert moved == [], (f"{len(moved)} emitter class(es) whose code fingerprint differs from main's record (a change "
                         f"inside the class body moves the header's input-hash): " + "; ".join(
                             f"{k}: {rec['fingerprints'].get(k, '(absent)')} -> {now['fingerprints'].get(k, '(absent)')}"
                             for k in moved))
    assert now["not_read"] == rec["not_read"], ("the classes or modules not read differ from the record",
                                                 now["not_read"], rec["not_read"])


def test_declared_moves_name_a_recorded_class_an_item_and_its_bc_line():
    rec = _record()
    for key, (item, bc) in DECLARED_MOVES.items():
        assert key in rec["fingerprints"], key
        assert item.strip() and bc.startswith("[BC]"), (key, item, bc)


def test_fingerprint_row_is_live():
    rec, now = _record(), _now()
    assert rec["made_at"] == MAIN, rec["made_at"]
    assert now["registry_count"] >= 150, now["registry_count"]
    assert len(now["fingerprints"]) >= now["registry_count"], (len(now["fingerprints"]), now["registry_count"])
    assert set(rec["registry"]) <= set(rec["fingerprints"]) | set(rec["not_read"]), "a registry class is not recorded"
    no_base = [k for k, v in now["fingerprints"].items() if not any(p.startswith("Emitter=") for p in v.split("|"))]
    assert no_base == [], f"fingerprints without the base class Emitter among their MRO parts: {no_base}"
