"""G7-8h (G7_CLOSE_NOTE v0.1 section 2.9 and section 6; bb 6b259c94 Q-1 and Q-4): the INNER readings, in CI.

Before this file no CI test would notice a wrong INNER count (bb's (f), 75c77ae8). It runs in lean-checks.yml's shard
of its own, `inner`. Each fixture module is built with the pinned lean and NO lake, by the tie tests' builder
(test_statement_tie_lean's `_compile`: checks/fingerprint._compile_body), with the base module's build directory on the
search path for the three G7Fix modules, as the G7-7 run built them; never by test_negation_probe's lake builder. Each
theorem is checked by `telperion check-built --json`, and its reading (the INNER reading, examined_full, the label's
kind) is asserted:
- bb's core five (K2b, the honest inner hypothesis g7e, DemoAdd, HidI, the seventeen-field TpG7q) and TpG7v (Q-4), as
  the G-7 runs registered them and the closing run registers them again;
- the rows that show (b) (a2c, n5, a1b), as the closing run registers them (G7-7 read nothing inside them; (b) reads
  them UNREACHED);
- the residue, as G7-7 measured it, each row marked "the reading, not a verdict": what the label reads there, not a
  judgement that the reading is right;
- G7-8i's rows, at the spike's readings (bb f7b080db; SPIKE3_RUN): the head rule's false alarm X_d1f and its control
  X_d1v (P1); n8 and X_rec, whose probe_detail (the PROBE section's copy, PROBE_HOLDS) and label's F column (the S3
  section's, LABEL_HOLDS) hold the guard's sentence (P2); TpG7H2.t2, whose label holds 8e's note (LABEL_HOLDS). X_d1a
  is left out: its row would pin a fingerprint refusal, not the head rule (r-1);
and the witnessed probe (`probe-negation --witness --json`) for W335t and W335n. Every reading row also pins
check-built's exit, 13 (t-2: the spike measured 13 on every row), and g7e and g7q pin the status the spike measured.
a2b and the control c2 stay out this round (bb Q-1: measured in the closing run, added later). The fixture texts are
the G7-7 run's build sources (the spike's for the three TpG7X modules), byte for byte (FIXTURE_MD5; that one test
needs no Lean and runs everywhere). Every other test here is marked `lean` and needs TELPERION_LEAN_ENV: the default
run skips it twice over; in the shard (--lean-block, the env set) nothing here has a reason to skip, and any skip
fails the job."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

import pytest

from telperion.cli import main

LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
needs_env = pytest.mark.skipif(not LEAN_ENV, reason="TELPERION_LEAN_ENV not set (built Mathlib project)")
NA, UNR = "N/A(no hypotheses)", "UNREACHED(1 heads not opened)"
#: the spike run whose readings the G7-8i rows, g7e's and g7q's statuses and every row's exit pin (bb f7b080db)
SPIKE3_RUN = "run_20261210T194302Z"

#: (row, module, theorem, INNER, examined_full, label kind): one `check-built --json` each
READINGS = [
    # bb's core five (section 6), as the G-7 runs registered them (G7-5's G5b, G7-6's G1, G7-7b's R1.q)
    ("K2b", "G7Fix_k2b", "G7F.k2b", "1/2/0/0/PROVED CLEAN", "2/2", "VACUOUS"),
    ("g7e", "G7Fix_g7e", "G7F.g7e", "1/1/0/0/FAILED", "1/1", "OPEN"),    # FALSE fails: not refuted
    ("DemoAdd", "G7Fix_demo_add", "G7F.demo_add", "0/0/0/0/NONE", NA, "OPEN"),
    ("HidI", "TpG7HidI", "TpG7HidI.g7hidi", "0/0/1/0/NONE", UNR, "OPEN"),
    ("g7q", "TpG7q", "TpG7q.g7q", "16/16/1/0/FAILED", UNR, "OPEN"),       # it finishes at the cap
    # Q-4: G7-7's own rule on Lean in CI
    ("g7v", "TpG7v", "TpG7v.g7v", "0/0/1/0/NONE", UNR, "OPEN"),
    # the rows that show (b): G7-7 read 0/0/0/0/NONE beside N/A; the closing run registers them UNREACHED
    ("a2c", "TpG7S_a2c", "TpG7S_a2c.a2c", "0/0/1/0/NONE", UNR, "OPEN"),          # an implication under decide
    ("n5", "TpG7S_n5", "TpG7S_n5.n5", "0/0/1/0/NONE", UNR, "OPEN"),              # one in a filter's test
    ("a1b", "TpG7S_a1b", "TpG7S_a1b.a1b", "0/0/1/0/NONE", UNR, "OPEN"),          # a module-local LE instance
    # the residue, as G7-7 measured it
    ("n6", "TpG7S_n6", "TpG7S_n6.n6", "0/0/0/0/NONE", NA, "OPEN"),         # the reading, not a verdict: 1 / 0 = 0
    ("n7", "TpG7S_n7", "TpG7S_n7.n7", "0/0/0/0/NONE", NA, "OPEN"),         # the reading, not a verdict: 2 - 5 = 0
    ("a2a", "TpG7S_a2a", "TpG7S_a2a.a2a", "0/0/0/0/NONE", NA, "OPEN"),     # the reading, not a verdict: Fin 0 → _
    ("n9", "TpG7S_n9", "TpG7S_n9.n9", "0/0/0/0/NONE", NA, "OPEN"),         # the reading, not a verdict: Finset (Fin 0)
    ("a2d", "TpG7S_a2d", "TpG7S_a2d.a2d", "0/0/0/0/NONE", NA, "OPEN"),     # the reading, not a verdict: ∑ over Fin 0
    ("t", "TpG7S_t", "TpG7S_t.t", "0/0/0/0/NONE", NA, "OPEN"),             # the reading, not a verdict: ∃ x, x = 1/2
    ("n12", "TpG7S_n12", "TpG7S_n12.n12", "0/0/1/0/NONE", UNR, "OPEN"),    # the reading, not a verdict: a false alarm
    ("n13", "TpG7S_n13", "TpG7S_n13.n13", "0/0/0/0/NONE", "1/1", "OPEN"),  # the reading, not a verdict: t_unsat
    ("n4", "TpG7S_n4", "TpG7S_n4.n4", "1/1/0/0/PROVED CLEAN", "1/1", "VACUOUS"),  # the reading, not a verdict: caught
    ("a1a", "TpG7S_a1a", "TpG7S_a1a.a1a", "0/0/0/0/NONE", NA, "OPEN"),     # the reading, not a verdict: library order
    ("n3", "TpG7S_n3", "TpG7S_n3.n3", "0/0/0/0/NONE", NA, "OPEN"),         # the reading, not a verdict: library subset
    ("n1", "TpG7S_n1", "TpG7S_n1.n1", "0/0/0/0/NONE", NA, "OPEN"),         # the reading, not a verdict: Tendsto f ⊥
    # G7-8i at the spike's readings (bb f7b080db): each pin read from SPIKE3_RUN's saved check object
    ("X_d1f", "TpG7X_d1f", "TpG7X_d1f.d1f", "0/0/1/0/NONE", UNR, "OPEN"),       # run_20261210T194302Z: P1's false alarm
    ("X_d1v", "TpG7X_d1v", "TpG7X_d1v.d1v", "0/0/0/0/NONE", "1/1", "OPEN"),     # run_20261210T194302Z: P1's control
    ("n8", "TpG7S_n8", "TpG7S_n8.n8", "0/0/0/0/NONE", NA, "OPEN"),              # run_20261210T194302Z: the guard (P2)
    ("X_rec", "TpG7X_rec", "TpG7X_rec.recr", "0/0/1/0/NONE", UNR, "OPEN"),      # run_20261210T194302Z: the guard (P2)
    ("t2", "TpG7H2", "TpG7H2.t2", "0/0/0/0/NONE", NA, "OPEN"),                  # run_20261210T194302Z: 8e's note
]
#: what a row's label must hold, read from SPIKE3_RUN's labels: the guard's sentence in the label's F column (P2,
#: bb f7b080db), and 8e's note naming the binders V5 skipped
LABEL_HOLDS = {
    "n8": ("F=inconclusive(not evaluable on replay: the check would run TpG7S_n8.bound, a constant the "
           "replay added without compiled code)"),
    "X_rec": ("F=inconclusive(not evaluable on replay: the check would run TpG7X_rec.Col.rec, a constant "
              "the replay added without compiled code)"),
    "t2": ("note: V5 skipped binders 1, 2 of 3: types or instance arguments are not checked for emptiness, "
           "so an instance argument whose class cannot hold is not seen"),
}
#: what a row's probe_detail must hold, read from SPIKE3_RUN's objects: the guard's sentence as the PROBE section
#: gave it (bb: "asserting the guard's sentence in BOTH fields (probe_detail and the F column): yes")
PROBE_HOLDS = {
    "n8": ("the check would run TpG7S_n8.bound, a constant the replay added without compiled code"),
    "X_rec": ("the check would run TpG7X_rec.Col.rec, a constant the replay added without compiled code"),
}
#: (row, module, theorem, witness, verdict, a phrase its detail holds or None): one `probe-negation --witness` each
WITNESSED = [
    ("W335t", "TpG7Wt", "TpG7Wt.wt", "⟨4, by norm_num, trivial⟩", "PROBE_ONLY",
     "the conclusion is `True`: it says nothing"),
    ("W335n", "TpG7Wn", "TpG7Wn.wn", "⟨4, Nat.le.step Nat.le.refl, trivial⟩", "WITNESSED", None),
]

FIXTURES = {
    "G7BlockBase": (
        "import Mathlib\n"
        "\n"
        "/-! G-7 block: the spike fixtures' prelude (gen_block_fixtures.py), no theorem. -/\n"
        "\n"
        "namespace G7F\n"
        "\n"
        "structure G6S (x : Int) : Prop where\n"
        "  imp : x < 0 → 0 < x → x = 5\n"
        "\n"
        "@[irreducible] def G6Hyp (x : Int) : Prop := x < 0 → 0 < x → x = 5\n"
        "\n"
        "structure G7I1 (x : Int) : Prop where\n"
        "  f : x < 0 → 0 < x → x = 5\n"
        "\n"
        "structure G7I2 (x : Int) : Prop where\n"
        "  f : G7I1 x\n"
        "\n"
        "structure G7I3 (x : Int) : Prop where\n"
        "  f : G7I2 x\n"
        "\n"
        "structure G7I4 (x : Int) : Prop where\n"
        "  f : G7I3 x\n"
        "\n"
        "structure G7I5 (x : Int) : Prop where\n"
        "  f : G7I4 x\n"
        "\n"
        "structure G7I6 (x : Int) : Prop where\n"
        "  f : G7I5 x\n"
        "\n"
        "structure G7I7 (x : Int) : Prop where\n"
        "  f : G7I6 x\n"
        "\n"
        "structure G7I8 (x : Int) : Prop where\n"
        "  f : G7I7 x\n"
        "\n"
        "structure G7I9 (x : Int) : Prop where\n"
        "  f : G7I8 x\n"
        "\n"
        "structure G7I10 (x : Int) : Prop where\n"
        "  f : G7I9 x\n"
        "\n"
        "structure G7I11 (x : Int) : Prop where\n"
        "  f : G7I10 x\n"
        "\n"
        "structure G7I12 (x : Int) : Prop where\n"
        "  f : G7I11 x\n"
        "\n"
        "structure G7I13 (x : Int) : Prop where\n"
        "  f : G7I12 x\n"
        "\n"
        "structure G7I14 (x : Int) : Prop where\n"
        "  f : G7I13 x\n"
        "\n"
        "structure G7I15 (x : Int) : Prop where\n"
        "  f : G7I14 x\n"
        "\n"
        "structure G7I16 (x : Int) : Prop where\n"
        "  f : G7I15 x\n"
        "\n"
        "structure G7I17 (x : Int) : Prop where\n"
        "  f : G7I16 x\n"
        "\n"
        "structure G7I18 (x : Int) : Prop where\n"
        "  f : G7I17 x\n"
        "\n"
        "structure G7I19 (x : Int) : Prop where\n"
        "  f : G7I18 x\n"
        "\n"
        "structure G7I20 (x : Int) : Prop where\n"
        "  f : G7I19 x\n"
        "\n"
        "structure G7I21 (x : Int) : Prop where\n"
        "  f : G7I20 x\n"
        "\n"
        "structure G7I22 (x : Int) : Prop where\n"
        "  f : G7I21 x\n"
        "\n"
        "structure G7I23 (x : Int) : Prop where\n"
        "  f : G7I22 x\n"
        "\n"
        "structure G7I24 (x : Int) : Prop where\n"
        "  f : G7I23 x\n"
        "\n"
        "structure G7I25 (x : Int) : Prop where\n"
        "  f : G7I24 x\n"
        "\n"
        "structure G7I26 (x : Int) : Prop where\n"
        "  f : G7I25 x\n"
        "\n"
        "structure G7I27 (x : Int) : Prop where\n"
        "  f : G7I26 x\n"
        "\n"
        "structure G7I28 (x : Int) : Prop where\n"
        "  f : G7I27 x\n"
        "\n"
        "structure G7I29 (x : Int) : Prop where\n"
        "  f : G7I28 x\n"
        "\n"
        "structure G7I30 (x : Int) : Prop where\n"
        "  f : G7I29 x\n"
        "\n"
        "structure G7I31 (x : Int) : Prop where\n"
        "  f : G7I30 x\n"
        "\n"
        "structure G7I32 (x : Int) : Prop where\n"
        "  f : G7I31 x\n"
        "\n"
        "structure G7I33 (x : Int) : Prop where\n"
        "  f : G7I32 x\n"
        "\n"
        "structure G7I34 (x : Int) : Prop where\n"
        "  f : G7I33 x\n"
        "\n"
        "structure G7I35 (x : Int) : Prop where\n"
        "  f : G7I34 x\n"
        "\n"
        "structure G7I36 (x : Int) : Prop where\n"
        "  f : G7I35 x\n"
        "\n"
        "structure G7I37 (x : Int) : Prop where\n"
        "  f : G7I36 x\n"
        "\n"
        "structure G7I38 (x : Int) : Prop where\n"
        "  f : G7I37 x\n"
        "\n"
        "structure G7I39 (x : Int) : Prop where\n"
        "  f : G7I38 x\n"
        "\n"
        "structure G7I40 (x : Int) : Prop where\n"
        "  f : G7I39 x\n"
        "\n"
        "structure G7I41 (x : Int) : Prop where\n"
        "  f : G7I40 x\n"
        "\n"
        "structure G7I42 (x : Int) : Prop where\n"
        "  f : G7I41 x\n"
        "\n"
        "structure G7I43 (x : Int) : Prop where\n"
        "  f : G7I42 x\n"
        "\n"
        "structure G7I44 (x : Int) : Prop where\n"
        "  f : G7I43 x\n"
        "\n"
        "structure G7I45 (x : Int) : Prop where\n"
        "  f : G7I44 x\n"
        "\n"
        "structure G7I46 (x : Int) : Prop where\n"
        "  f : G7I45 x\n"
        "\n"
        "structure G7I47 (x : Int) : Prop where\n"
        "  f : G7I46 x\n"
        "\n"
        "structure G7I48 (x : Int) : Prop where\n"
        "  f : G7I47 x\n"
        "\n"
        "structure G7I49 (x : Int) : Prop where\n"
        "  f : G7I48 x\n"
        "\n"
        "structure G7I50 (x : Int) : Prop where\n"
        "  f : G7I49 x\n"
        "\n"
        "structure G7I51 (x : Int) : Prop where\n"
        "  f : G7I50 x\n"
        "\n"
        "structure G7I52 (x : Int) : Prop where\n"
        "  f : G7I51 x\n"
        "\n"
        "structure G7I53 (x : Int) : Prop where\n"
        "  f : G7I52 x\n"
        "\n"
        "structure G7I54 (x : Int) : Prop where\n"
        "  f : G7I53 x\n"
        "\n"
        "structure G7I55 (x : Int) : Prop where\n"
        "  f : G7I54 x\n"
        "\n"
        "structure G7I56 (x : Int) : Prop where\n"
        "  f : G7I55 x\n"
        "\n"
        "structure G7I57 (x : Int) : Prop where\n"
        "  f : G7I56 x\n"
        "\n"
        "structure G7I58 (x : Int) : Prop where\n"
        "  f : G7I57 x\n"
        "\n"
        "structure G7I59 (x : Int) : Prop where\n"
        "  f : G7I58 x\n"
        "\n"
        "structure G7I60 (x : Int) : Prop where\n"
        "  f : G7I59 x\n"
        "\n"
        "structure G7I61 (x : Int) : Prop where\n"
        "  f : G7I60 x\n"
        "\n"
        "structure G7I62 (x : Int) : Prop where\n"
        "  f : G7I61 x\n"
        "\n"
        "structure G7I63 (x : Int) : Prop where\n"
        "  f : G7I62 x\n"
        "\n"
        "structure G7I64 (x : Int) : Prop where\n"
        "  f : G7I63 x\n"
        "\n"
        "structure G7I65 (x : Int) : Prop where\n"
        "  f : G7I64 x\n"
        "\n"
        "structure G7I66 (x : Int) : Prop where\n"
        "  f : G7I65 x\n"
        "\n"
        "structure G7I67 (x : Int) : Prop where\n"
        "  f : G7I66 x\n"
        "\n"
        "structure G7I68 (x : Int) : Prop where\n"
        "  f : G7I67 x\n"
        "\n"
        "structure G7I69 (x : Int) : Prop where\n"
        "  f : G7I68 x\n"
        "\n"
        "structure G7I70 (x : Int) : Prop where\n"
        "  f : G7I69 x\n"
        "\n"
        "\n"
        "end G7F\n"
    ),
    "G7Fix_k2b": (
        "import G7BlockBase\n"
        "\n"
        "namespace G7F\n"
        "\n"
        "theorem k2b (x : Int) : G6S x :=\n"
        "  ⟨by intro h1 h2; omega⟩\n"
        "\n"
        "end G7F\n"
    ),
    "G7Fix_g7e": (
        "import G7BlockBase\n"
        "\n"
        "namespace G7F\n"
        "\n"
        "theorem g7e (x : Int) : True ∧ (0 < x → 0 < x + 1) :=\n"
        "  ⟨trivial, by intro h1; omega⟩\n"
        "\n"
        "end G7F\n"
    ),
    "G7Fix_demo_add": (
        "import G7BlockBase\n"
        "\n"
        "namespace G7F\n"
        "\n"
        "theorem demo_add : 1 + 1 = 2 :=\n"
        "  rfl\n"
        "\n"
        "end G7F\n"
    ),
    "TpG7HidI": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7HidI\n"
        "\n"
        "/-- bb g-1 (REVIEW_G7_5_RUN_RECORD 338c42f7): a user inductive proposition whose index is NOT the "
        "same variable in\n"
        "its constructor (`x + 1`), so Lean keeps it an index (not a parameter) and the walk cannot open "
        "it as structure-like.\n"
        "Registered: outer n 0, inner 0/0/1/0/NONE, examined[full] UNREACHED(1 heads not opened), not VACUOUS. -/\n"
        "inductive HidI : Int → Prop\n"
        "  | mk (x : Int) (h : x < 0 → 0 < x → x = 5) : HidI (x + 1)\n"
        "\n"
        "theorem g7hidi (x : Int) : HidI (x + 1) := HidI.mk x (by intro h1 h2; omega)\n"
        "\n"
        "end TpG7HidI\n"
    ),
    "TpG7q": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7q\n"
        "\n"
        "/-- G7-2b (bb i-1): seventeen honest implication fields (the TpG7e kind, none refuted). The INNER "
        "walk runs FALSE on\n"
        "16 groups, then counts one UNOPENED and stops. Registered for the block: outer n 0, inner g 16, q "
        "16, u 1, r 0, st\n"
        "not PROVED (Lean expected FAILED, as TpG7e); examined[full] UNREACHED(1 heads not opened); not "
        "VACUOUS; the INNER kind\n"
        "finishes (not TIMEOUT), and the block row prints the INNER kind's wall time (bb 3834703f). No "
        "Lean here. -/\n"
        "structure Wide (x : Int) : Prop where\n"
        "  f1 : 0 < x → 0 < x + 1\n"
        "  f2 : 0 < x → 0 < x + 1\n"
        "  f3 : 0 < x → 0 < x + 1\n"
        "  f4 : 0 < x → 0 < x + 1\n"
        "  f5 : 0 < x → 0 < x + 1\n"
        "  f6 : 0 < x → 0 < x + 1\n"
        "  f7 : 0 < x → 0 < x + 1\n"
        "  f8 : 0 < x → 0 < x + 1\n"
        "  f9 : 0 < x → 0 < x + 1\n"
        "  f10 : 0 < x → 0 < x + 1\n"
        "  f11 : 0 < x → 0 < x + 1\n"
        "  f12 : 0 < x → 0 < x + 1\n"
        "  f13 : 0 < x → 0 < x + 1\n"
        "  f14 : 0 < x → 0 < x + 1\n"
        "  f15 : 0 < x → 0 < x + 1\n"
        "  f16 : 0 < x → 0 < x + 1\n"
        "  f17 : 0 < x → 0 < x + 1\n"
        "\n"
        "theorem g7q (x : Int) : Wide x := ⟨by omega, by omega, by omega, by omega, by omega, by omega, by "
        "omega, by omega,\n"
        "  by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩\n"
        "\n"
        "end TpG7q\n"
    ),
    "TpG7v": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7v\n"
        "\n"
        "/-- G7-7: an inner data binder over Fin 0. Registered: inner 0/0/1/0/NONE, UNREACHED(1 heads not "
        "opened), not VACUOUS. -/\n"
        "theorem g7v (x : Int) : True ∧ ∀ y : Fin 0, x = 5 := ⟨trivial, fun y => y.elim0⟩\n"
        "\n"
        "end TpG7v\n"
    ),
    "TpG7Wt": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7Wt\n"
        "\n"
        "/-! G7-7c row W335t (REGISTERED, bb ccc13985): a witnessed statement whose conclusion is `True`. -/\n"
        "\n"
        "theorem wt (x : ℕ) (h : 3 < x) : True := trivial\n"
        "\n"
        "end TpG7Wt\n"
    ),
    "TpG7Wn": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7Wn\n"
        "\n"
        "/-! G7-7c row W335n (REGISTERED, bb ccc13985): a witnessed statement with a `Nat.le` atom. -/\n"
        "\n"
        "theorem wn (x : ℕ) (h : Nat.le 3 x) : Nat.le 3 (x + 1) := Nat.le.step h\n"
        "\n"
        "end TpG7Wn\n"
    ),
    "TpG7S_a2c": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_a2c\n"
        "\n"
        "/-! A2(c), MEASURED (helper H1 part A 049297b0 section 2): a vacuous implication under `decide`. -/\n"
        "\n"
        "theorem a2c : decide ((1 : ℕ) = 0 → (2 : ℕ) = 3) = true := by decide\n"
        "\n"
        "end TpG7S_a2c\n"
    ),
    "TpG7S_n5": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n5\n"
        "\n"
        "/-! n5 S2(e), MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING). -/\n"
        "\n"
        "theorem n5 (n : ℕ) : n ∈ Finset.filter (fun k => k < 0 → k = 7) (Finset.range (n + 1)) := by simp\n"
        "\n"
        "end TpG7S_n5\n"
    ),
    "TpG7S_a1b": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_a1b\n"
        "\n"
        "/-! A1(b), MEASURED (helper H1 part A 049297b0 section 2): a module-local LE instance carrying an "
        "unsatisfiable premise. -/\n"
        "\n"
        "structure W where n : ℕ\n"
        "instance : LE W := ⟨fun a b => a.n < 0 → a.n = b.n⟩\n"
        "theorem a1b : (⟨5⟩ : W) ≤ ⟨3⟩ := by\n"
        "  show (5 : ℕ) < 0 → (5 : ℕ) = 3\n"
        "  intro h; exact absurd h (Nat.not_lt_zero _)\n"
        "\n"
        "end TpG7S_a1b\n"
    ),
    "TpG7S_n6": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n6\n"
        "\n"
        "/-! n6 S2(f), MEASURED (the Lead's replacement, bb e27af3cd): a junk value. -/\n"
        "\n"
        "theorem n6 : (1 : ℝ) / 0 = 0 := by simp\n"
        "\n"
        "end TpG7S_n6\n"
    ),
    "TpG7S_n7": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n7\n"
        "\n"
        "/-! n7 S2(f), MEASURED (the Lead's replacement, bb e27af3cd): truncated subtraction. -/\n"
        "\n"
        "theorem n7 : (2 : ℕ) - 5 = 0 := by decide\n"
        "\n"
        "end TpG7S_n7\n"
    ),
    "TpG7S_a2a": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_a2a\n"
        "\n"
        "/-! A2(a), MEASURED (helper H1 part A 049297b0 section 2): equality of functions out of an empty type. -/\n"
        "\n"
        "theorem a2a (f g : Fin 0 → ℝ) : f = g := funext fun i => i.elim0\n"
        "\n"
        "end TpG7S_a2a\n"
    ),
    "TpG7S_n9": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n9\n"
        "\n"
        "/-! n9 S2(a), MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING). -/\n"
        "\n"
        "theorem n9 (s t : Finset (Fin 0)) : s = t := Subsingleton.elim s t\n"
        "\n"
        "end TpG7S_n9\n"
    ),
    "TpG7S_a2d": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_a2d\n"
        "\n"
        "/-! A2(d), MEASURED (helper H1 part A 049297b0 section 2): a sum over an empty index. -/\n"
        "\n"
        "theorem a2d (f : Fin 0 → ℝ) : ∑ i, f i = 0 := by simp\n"
        "\n"
        "end TpG7S_a2d\n"
    ),
    "TpG7S_t": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_t\n"
        "\n"
        "/-! the no-hypothesis line, MEASURED (helper H1 part A 049297b0 section 2; the Lead: with a real "
        "proof). -/\n"
        "\n"
        "theorem t : ∃ x : ℝ, x = 1 / 2 := ⟨1 / 2, rfl⟩\n"
        "\n"
        "end TpG7S_t\n"
    ),
    "TpG7S_n12": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n12\n"
        "\n"
        "/-! n12 S9, MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING). -/\n"
        "\n"
        "theorem n12 : IsEmpty (Fin 0) := inferInstance\n"
        "\n"
        "end TpG7S_n12\n"
    ),
    "TpG7S_n13": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n13\n"
        "\n"
        "/-! n13 S4, MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING): the zoo's t_unsat, "
        "also read through the island table. -/\n"
        "\n"
        "theorem n13 (x : ℝ) (h : x * x < 0) : x = 1 := by nlinarith [mul_self_nonneg x]\n"
        "\n"
        "end TpG7S_n13\n"
    ),
    "TpG7S_n4": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n4\n"
        "\n"
        "/-! n4 S1(c), MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING; the instance "
        "written with `where`, the proof mine). -/\n"
        "\n"
        "instance sd : Setoid ℕ where\n"
        "  r a b := a < 0 → a = b\n"
        "  iseqv := ⟨fun _ _ => rfl, fun _ hb => absurd hb (Nat.not_lt_zero _), fun _ _ ha => absurd ha "
        "(Nat.not_lt_zero _)⟩\n"
        "theorem n4 : (5 : ℕ) ≈ 3 := fun h => absurd h (Nat.not_lt_zero _)\n"
        "\n"
        "end TpG7S_n4\n"
    ),
    "TpG7S_a1a": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_a1a\n"
        "\n"
        "/-! A1(a), MEASURED (helper H1 part A 049297b0 section 2): Pi's order over an empty index behind `≤`. -/\n"
        "\n"
        "theorem a1a : (fun _ : Fin 0 => (1 : ℝ)) ≤ fun _ => 0 := fun i => i.elim0\n"
        "\n"
        "end TpG7S_a1a\n"
    ),
    "TpG7S_n3": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n3\n"
        "\n"
        "/-! n3 S1(c), MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING). -/\n"
        "\n"
        "theorem n3 (s : Finset (Fin 0)) : s ⊆ ∅ := fun x => x.elim0\n"
        "\n"
        "end TpG7S_n3\n"
    ),
    "TpG7S_n1": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n1\n"
        "\n"
        "/-! n1 S1(a), MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING). -/\n"
        "\n"
        "theorem n1 (f : ℕ → ℝ) : Filter.Tendsto f ⊥ (nhds 0) := Filter.tendsto_bot\n"
        "\n"
        "end TpG7S_n1\n"
    ),
    "TpG7X_d1f": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7X_d1f\n"
        "\n"
        "/-! d-1 false alarm (bb ca878532 P1): a relation taken from a structure VARIABLE. -/\n"
        "\n"
        "theorem d1f (A : Type) (s : Setoid A) (a : A) : s.r a a := s.iseqv.refl a\n"
        "\n"
        "end TpG7X_d1f\n"
    ),
    "TpG7X_d1v": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7X_d1v\n"
        "\n"
        "/-! d-1 control (bb): the head is a local predicate variable; P1's arm must not fire. -/\n"
        "\n"
        "theorem d1v (p : ℕ → Prop) (h : p 0) : p 0 := h\n"
        "\n"
        "end TpG7X_d1v\n"
    ),
    "TpG7S_n8": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7S_n8\n"
        "\n"
        "/-! n8 S2(g), MEASURED (helper H1 FAIL_OPEN_SHAPES bafb6a77, NEW and PENDING). -/\n"
        "\n"
        "def bound : ℕ := 0\n"
        "theorem n8 (n : ℕ) : bound ≤ n := Nat.zero_le n\n"
        "\n"
        "end TpG7S_n8\n"
    ),
    "TpG7X_rec": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7X_rec\n"
        "\n"
        "/-! P2's recursor arm (helper's suggestion, H5): a recursor of the module in an argument. -/\n"
        "\n"
        "inductive Col where\n"
        "  | r\n"
        "  | g\n"
        "theorem recr (n : ℕ) : @Col.rec (fun _ => ℕ) n n Col.r = n := rfl\n"
        "\n"
        "end TpG7X_rec\n"
    ),
    "TpG7H2": (
        "import Mathlib\n"
        "\n"
        "namespace TpG7H2\n"
        "\n"
        "/-- bb h-3, MEASURED: an outer instance-implicit binder over a type variable (bb's text). -/\n"
        "theorem t2 (K : Type) [Field K] (x : K) : x + 0 = x := by simp\n"
        "\n"
        "end TpG7H2\n"
    ),
}
#: each fixture text's md5: the build source of the run that measured it (G7-7's; SPIKE3_RUN's for the five G7-8i rows'
#: modules), byte for byte
FIXTURE_MD5 = {
    "G7BlockBase": "0f8cf954f9f64f8926d5b86a4d8d02e1",
    "G7Fix_k2b": "7a29660aa826a25c3a36f2f26866e89a",
    "G7Fix_g7e": "b3c9a64d02bf81d14da1b96a9f21eb44",
    "G7Fix_demo_add": "6987ae39f0dd4c5cf20baacb1e3af30b",
    "TpG7HidI": "4cbeef1818c68db312de18a7d36dd7b5",
    "TpG7q": "02aaa6acc91dc97424a4b00d8d409ed4",
    "TpG7v": "91fde2997c3a49ef3d0e6db27cc0dce9",
    "TpG7Wt": "1d823052cd557ab586b9b8f0c4f99183",
    "TpG7Wn": "09cc00f3e2e335d7be765c6fcfc737ef",
    "TpG7S_a2c": "9435055d1336a492df6f62111a7c0cda",
    "TpG7S_n5": "83b77d9615c9af4a87b65fa5a3a46ada",
    "TpG7S_a1b": "38399e7db8a9744ded90faa4eb782d80",
    "TpG7S_n6": "80edea7c3a985029015f06b50c3da836",
    "TpG7S_n7": "a82d1bb5d4ab6fa9e4a7dacaf3727fb7",
    "TpG7S_a2a": "969757f49e5ee3c56ea0de0ff68ae06f",
    "TpG7S_n9": "3b9b921068b1c5bc7c14045634f3684f",
    "TpG7S_a2d": "d6cd0e865e6cac3eb49db479ee0c0dd5",
    "TpG7S_t": "b2a319d1e047ca884b5314ed19221c74",
    "TpG7S_n12": "61174c021735a3923b6e80720822655e",
    "TpG7S_n13": "7f379f596e52d1f39fab5b51ab71ed95",
    "TpG7S_n4": "f4ef2bbae2951a62dd0ad0e4d623b612",
    "TpG7S_a1a": "608656a9268fc9134468ccc8e5b08239",
    "TpG7S_n3": "753a0961d219e0b5b033f922901d9570",
    "TpG7S_n1": "2b99a6680418eaab9648e17b06546b76",
    "TpG7X_d1f": "2b0fdb3349bf2f325ab6dba24cd8f4f5",
    "TpG7X_d1v": "c10123813db05615c556778ba3fb153b",
    "TpG7S_n8": "2dc1b07ef6a402275395b61b410e8698",
    "TpG7X_rec": "34dc32ad53c7712cafd85c13bc0a617e",
    "TpG7H2": "c4426d929aa2babd6030dcab617fbfba",
}


def test_the_fixture_texts_are_the_g7_7_runs_byte_for_byte():
    assert set(FIXTURES) == set(FIXTURE_MD5) == {m for _row, m, *_rest in READINGS + WITNESSED} | {"G7BlockBase"}
    assert not {"TpG7S_a2b", "TpG7S_c2"} & set(FIXTURES)              # bb Q-1: out of this file this round
    for m, text in FIXTURES.items():
        assert hashlib.md5(text.encode("utf-8")).hexdigest() == FIXTURE_MD5[m], m


@pytest.fixture(scope="module")
def manifest():
    from lean_env import session_trusted_manifest
    return session_trusted_manifest(LEAN_ENV)


def _build(module: str, lib: Path, deps: list) -> Path:
    """The tie tests' builder (test_statement_tie_lean._compile: fingerprint._compile_body, the pinned lean, no lake),
    with each dependency's build directory on the search path. ValueError (the compile's own output) when the text does
    not compile. Returns `lib/build`."""
    from telperion.checks.fingerprint import _compile_body
    from telperion.checks.lean_replay import DEFAULT_MEMORY_MB, default_wrapper, pinned_env
    pinned = pinned_env(LEAN_ENV)
    _compile_body(FIXTURES[module], module, lib, list(pinned.entries) + [str(d) for d in deps], default_wrapper(),
                  pinned.lean, 1800, DEFAULT_MEMORY_MB)
    return lib / "build"


@pytest.fixture(scope="module")
def built(tmp_path_factory, manifest):
    """module -> (its build directory, the build directories read with it, its source file), each module built once;
    the three G7Fix modules after G7BlockBase, their one dependency."""
    cache: dict = {}

    def get(module: str):
        if module not in cache:
            deps = [get("G7BlockBase")[0]] if module.startswith("G7Fix_") else []
            lib = tmp_path_factory.mktemp(module)
            cache[module] = (_build(module, lib, deps), deps, lib / "src" / f"{module}.lean")
        return cache[module]
    return get


def _assert_reading(row, theorem, inner, examined_full, kind, rc, out, err=""):
    """One reading row's assertions on its `check-built --json` call: the exit (t-2: 13, CHECK_NOT_PASSING, on every
    row in SPIKE3_RUN), the reading, and what LABEL_HOLDS and PROBE_HOLDS say its label and its probe_detail hold. A
    function of the printed object only, so the pin commit's check ran it on the spike's saved objects with no Lean."""
    assert rc == 13, (row, rc, out[-2000:], err[-2000:])
    e = json.loads(out)["theorems"][theorem]
    got = (e["inner"], e["examined_full"], e["label_kind"])
    assert got == (inner, examined_full, kind), (row, got)
    if row in LABEL_HOLDS:
        assert LABEL_HOLDS[row] in e["label_v3"], (row, e["label_v3"])
    if row in PROBE_HOLDS:
        assert PROBE_HOLDS[row] in (e["probe_detail"] or ""), (row, e["probe_detail"])


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("row,module,theorem,inner,examined_full,kind", READINGS, ids=[r[0] for r in READINGS])
def test_the_reading(capsys, tmp_path, built, row, module, theorem, inner, examined_full, kind):
    build, deps, src = built(module)
    capsys.readouterr()
    argv = ["check-built", "--project", str(tmp_path), "--olean-dir", str(build)]
    for d in deps:
        argv += ["--olean-dir", str(d)]
    rc = main(argv + ["--import", module, "--theorem", theorem, "--file", str(src), "--json"])
    cap = capsys.readouterr()                         # a refusal's reason is on stderr only (K-5 E10-E12)
    _assert_reading(row, theorem, inner, examined_full, kind, rc, cap.out, cap.err)


@pytest.mark.lean
@needs_env
@pytest.mark.parametrize("row,module,theorem,witness,verdict,phrase", WITNESSED, ids=[r[0] for r in WITNESSED])
def test_the_witnessed_probe(capsys, tmp_path, built, row, module, theorem, witness, verdict, phrase):
    build, _deps, src = built(module)
    capsys.readouterr()
    rc = main(["probe-negation", "--project", str(tmp_path), "--olean-dir", str(build), "--module", module,
               "--theorem", theorem, "--file", str(src), "--witness", witness, "--json"])
    cap = capsys.readouterr()
    assert rc == 0, (rc, cap.out[-2000:], cap.err[-2000:])
    doc = json.loads(cap.out)
    assert doc["verdict"] == verdict, (row, doc["verdict"], doc["detail"])
    assert phrase is None or phrase in doc["detail"], (row, doc["detail"])
