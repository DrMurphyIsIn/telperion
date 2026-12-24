"""Public verification claims bounded to their evidence (R1C, an F-1 item; bb's class 8db71c88 and review 9f191b4f;
CLAIMS_NOTE v0.8). bb's principle: a claim is SUPPORTED only by a record of the same text and the same property, at or
above the floor, in this repository; everything else is bounded in words to what its evidence is, or corrected where it
states a fact false today. No Lean.

Rows:
- THE BOUND RULE. For every example folder below the floor (the floor from telperion.trust.policy, never written here)
  or with no toolchain file (the strict side), every claim unit of README.md and docs/ (a table row; a paragraph
  outside fenced code; a paragraph saying "dogfood" in a section naming the folder or its emitter) that names the
  folder or one of its emitters (read from the folder's own Python files) beside a word of a CLOSED list (axiom-clean,
  standard axioms, Quot.sound, kernel-checked, builds/built/compiles clean) carries the folder's bound phrase. A folder
  RECORDS names with a record at or above the floor is not asked. A new example folder is met with no edit.
- THE PINNED LINES. Each line of the list of record that the rule does not reach (the corrected sentences, the lines
  bounded to another project or to no record, and the rest) is held by its old words gone and its new words there once.
- THE RE-CLASSED DOCSTRINGS. "compiles clean" stays (the adapter's sample built at the pin: Block 1's row, named);
  "axiom-clean" has no record and is bounded.
- THE JOB NAMES. Every job name written in README.md, docs/, src/ or tests/ (two closed forms: a token ending in
  "-compiles"; a backticked name right after the word "job") is a job a workflow file of this repository defines.
  ONE test over the whole tree, not one per name found, so a clean tree is a pass that ran, never a skip.
- LIVENESS. A row whose scanner found nothing would pass quietly, so each scanner is checked against facts of the tree:
  the job row's reader finds the workflows' jobs and, with its exceptions lifted, each excepted name in its own file;
  the bound rule's reader finds a unit for each pinned line the list of record marks as a unit of the rule.
- EXCEPTIONS, each with its reason; each must still hold its words (no stale entry).
- THE LIST OF RECORD (backlog row 65, bb's R-238 and R-296). The pinned entries are exactly the list of record's: ONE
  test checks their count and two md5s (of the sorted ids; of the sorted entries) against constants that name the note
  they were read from. An entry removed, added, renamed or loosened fails it by name.
- THE NAMED WORKFLOWS (backlog row 77, bb's R-315 v-1). Every `.github/workflows/<name>` written in committed
  prose (README.md, docs/ but docs/superpowers/, missions/**/*.md, every text file under examples/) is a file of
  the tree; docs/superpowers/ is left out only with its reason at its head (its README; a test holds the line).
- THE HAND-WRITTEN EXAMPLE FILES (backlog row 67, bb's R-296). Every .lean file under examples/ that no emitter writes
  (tests/r1c_example_files.py splits them from the emitted ones by one rule, so a new one is read with no edit) is
  read by the closed rule of claims inside emitted Lean, plus a `CI` form: a line may not say a check ran that no
  record or workflow of this repository holds.

Limits (what the rows cannot see): a claim that names neither the folder nor its emitters, outside a "dogfood"
paragraph of their section; a claim in words outside the closed list; a claim outside README.md and docs/ (src
docstrings are held by the pinned lines only); emitter names a generator builds at run time; a job name written in
another form; for the hand-written example files, a claim in words outside the closed lists and the `CI` form,
and so a false word beside a version (e.g. "the pinned Mathlib v4.32.0") in a paragraph whose versions its version
line clears: a plant of the item found it (Q-W3), and it is a finding of its own."""
from __future__ import annotations

import hashlib
import os
import re
from pathlib import Path

import pytest

from telperion.trust import policy

from r1c_example_files import example_lean_files, offenders, paragraphs  # noqa: E402 (tests/, shared with a row)

ROOT = Path(__file__).resolve().parents[1]
SELF = "tests/test_r1c_claims_bounded.py"
STRICT = "the toolchain is not recorded; not built at the pinned toolchain"
#: folder -> (the record's name, its toolchain): a build of that folder at or above the floor, kept in this repository.
#: None on file today.
RECORDS: dict = {}
#: emitter -> the date its text was measured NOT to build at the pinned toolchain (Block 1, S1.02); off when a block
#: records it building there.
NOT_BUILT_AT_PIN = {"AnchoredMonotoneExtensionEmitter": "2026-12-17"}
NOT_BUILT_SENTENCE = ("At the pinned toolchain this emitter's text does not build (measured {date}); it is not "
                      "counted as checked there until it does")

#: The list of record's lines the rule does not hold by itself: (id, the sweep's line, class, file, old, new).
#: Classes: B bound phrase; C corrected sentence; O bounded to another project or to no record here.
PINNED = [
    ('R1', 'README.md:235', 'O', 'README.md', 'build GREEN against the live `R3Cert.BGSCLInduction`;', 'build GREEN against the live `R3Cert.BGSCLInduction` (built in that project, not in this repository; no record here);'),
    ('R2', 'README.md:244', 'O', 'README.md', '(`examples/rvm_bridge/lean/Probes/Dogfood_complex_re_im_split.lean`, 15 theorems, design doc', '(`examples/rvm_bridge/lean/Probes/Dogfood_complex_re_im_split.lean`, 15 theorems, built in that project, not in this repository; no record here; design doc'),
    ('R3', 'README.md:249', 'B', 'README.md', '133 theorems axiom-clean; design doc', '133 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain (the floor is the oldest Lean the trust policy accepts, listed in the trust document linked above); design doc'),
    ('R4', 'README.md:250', 'B', 'README.md', '54 theorems axiom-clean; design doc', '54 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc'),
    ('R5', 'README.md:251', 'B', 'README.md', '136 theorems axiom-clean; design doc', "136 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain. At the pinned toolchain this emitter's text does not build (measured 2026-12-17); it is not counted as checked there until it does; design doc"),
    ('R6', 'README.md:254', 'B', 'README.md', '585 + 11 theorems axiom-clean; design doc', '585 + 11 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc'),
    ('R7', 'README.md:255', 'B', 'README.md', '134 theorems axiom-clean; design doc', '134 theorems axiom-clean at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc'),
    ('R8', 'README.md:256', 'B', 'README.md', '199 theorems axiom-clean, `lake build` about 1 min; design doc', '199 theorems axiom-clean, `lake build` about 1 min, at v4.32.0, below the floor; not rebuilt at the pinned toolchain; design doc'),
    ('N1', 'docs/NEW_EMITTERS_SUMMARY.md:14', 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'a `<name>-compiles` CI job, and a', 'a CI job that would build the example (no workflow of this repository builds an example), and a'),
    ('N3', 'docs/NEW_EMITTERS_SUMMARY.md:64', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'All kernel-green (local `lake build`),', 'Each built green in a local `lake build` when it was written (no record of those builds is kept in this repository),'),
    ('N4', 'docs/NEW_EMITTERS_SUMMARY.md:117', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'is **dogfooded** against the two in-kernel BG cells.', 'is **dogfooded** against the two in-kernel BG cells (built in that project, not in this repository; no record here).'),
    ('N6', 'docs/NEW_EMITTERS_SUMMARY.md:172-173', 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'CI job `gram-inertia-compiles`, axiom guard', 'a lake project at v4.32.0, below the floor; not rebuilt at the pinned toolchain (no workflow of this repository builds it), axiom guard'),
    ('N7', 'docs/NEW_EMITTERS_SUMMARY.md:174-175', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'is kernel-rejected; separated-box twin compiles).', 'is kernel-rejected, no record of this kernel run is kept in this repository; separated-box twin compiles).'),
    ('N8', 'docs/NEW_EMITTERS_SUMMARY.md:190-193', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'with kernel\ncross-checks against the originals).', 'with kernel\ncross-checks against the originals; built in that project, not in this repository; no record here).'),
    ('N9', 'docs/NEW_EMITTERS_SUMMARY.md:214-220', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'compiled on the island, 40 theorems axiom-clean)', 'compiled on the island, 40 theorems axiom-clean; built in that project, not in this repository; no record here)'),
    ('N10', 'docs/NEW_EMITTERS_SUMMARY.md:221-223', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'rejected at the root `linarith`; the true\ntwin compiles)', 'rejected at the root `linarith`, no record of this kernel run is kept in this repository; the true\ntwin compiles)'),
    ('N11', 'docs/NEW_EMITTERS_SUMMARY.md:250-252', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'All 15 theorems print\n`[propext, Classical.choice, Quot.sound]`.', 'All 15 theorems print\n`[propext, Classical.choice, Quot.sound]` there (no record here).'),
    ('N12', 'docs/NEW_EMITTERS_SUMMARY.md:253-254', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'the kernel\nrejects it at the `positivity` fold;', 'the kernel\nrejects it at the `positivity` fold, no record of this kernel run is kept in this repository;'),
    ('N13', 'docs/NEW_EMITTERS_SUMMARY.md:274-277', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'so `lake build` compiles it and `AxiomGuardRvMBridge.lean` guards it)', "so that project's `lake build` compiles it and `AxiomGuardRvMBridge.lean` guards it; built in that project, not in this repository; no record here)"),
    ('N14', 'docs/NEW_EMITTERS_SUMMARY.md:282-283', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'kernel-rejected with `a ^ 2 - b ^ 2 = a ^ 2 + b ^ 2`\nunsolved;', 'kernel-rejected with `a ^ 2 - b ^ 2 = a ^ 2 + b ^ 2`\nunsolved, no record of this kernel run is kept in this repository;'),
    ('N15', 'docs/NEW_EMITTERS_SUMMARY.md:283-285', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'compiled clean and its 89\ncorrupted twins were all rejected.', 'compiled clean and its 89\ncorrupted twins were all rejected (no record of that run is kept in this repository).'),
    ('N16', 'docs/NEW_EMITTERS_SUMMARY.md:309-311', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'so CI re-checks it).', "so that project's CI re-checks it; built in that project, not in this repository; no record here)."),
    ('N17', 'docs/NEW_EMITTERS_SUMMARY.md:313-314', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'rejected at the `ring` identity;', 'rejected at the `ring` identity, no record of this kernel run is kept in this repository;'),
    ('N18', 'docs/NEW_EMITTERS_SUMMARY.md:333-336', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', '48 theorems, axiom\nlist pinned by `#guard_msgs`).', '48 theorems, axiom\nlist pinned by `#guard_msgs`, at v4.32.0, below the floor; not rebuilt at the pinned toolchain).'),
    ('N19', 'docs/NEW_EMITTERS_SUMMARY.md:339-340', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'rejected at the cell `linarith`;', 'rejected at the cell `linarith`, no record of this kernel run is kept in this repository;'),
    ('N20', 'docs/NEW_EMITTERS_SUMMARY.md:366-368', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'one with `R`), all\n`[propext, Classical.choice, Quot.sound]`.', 'one with `R`), all\n`[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N21', 'docs/NEW_EMITTERS_SUMMARY.md:368-370', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'Both are rejected and their true twins compile.', 'Both are rejected and their true twins compile (no record of this kernel run is kept in this repository).'),
    ('N22', 'docs/NEW_EMITTERS_SUMMARY.md:391', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'The kernel rejects that forgery,', 'The kernel rejects that forgery (no record of this kernel run is kept in this repository),'),
    ('N23', 'docs/NEW_EMITTERS_SUMMARY.md:392-394', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', '`−m² − 8m − 17 < 0` for `m ≥ −3`), all `[propext, Classical.choice, Quot.sound]`.', '`−m² − 8m − 17 < 0` for `m ≥ −3`), all `[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N24', 'docs/NEW_EMITTERS_SUMMARY.md:415-416', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'The kernel rejects the forgery, and the\ntrue twin compiles.', 'The kernel rejects the forgery (no record of this kernel run is kept in this repository), and the\ntrue twin compiles.'),
    ('N25', 'docs/NEW_EMITTERS_SUMMARY.md:416-418', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'plus the abstract-`L` core), all\n`[propext, Classical.choice, Quot.sound]`.', 'plus the abstract-`L` core), all\n`[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N26', 'docs/NEW_EMITTERS_SUMMARY.md:442-446', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'm-dependent instance; 134 theorems, all `[propext, Classical.choice, Quot.sound]`.', 'm-dependent instance; 134 theorems, all `[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N27', 'docs/NEW_EMITTERS_SUMMARY.md:449-450', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'the kernel rejects the `linarith`;', 'the kernel rejects the `linarith` (no record of this kernel run is kept in this repository);'),
    ('N28', 'docs/NEW_EMITTERS_SUMMARY.md:467-468', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'It has 59\ntheorems plus the cross-check, standard axioms only.', 'It has 59\ntheorems plus the cross-check, standard axioms only, at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N29', 'docs/NEW_EMITTERS_SUMMARY.md:495', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', '199 theorems, all `[propext, Classical.choice, Quot.sound]`, `lake build` 61 s.', '199 theorems, all `[propext, Classical.choice, Quot.sound]`, `lake build` 61 s, at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N30', 'docs/NEW_EMITTERS_SUMMARY.md:499-500', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'the decided checker rejects the\nwitness;', 'the decided checker rejects the\nwitness (no record of this kernel run is kept in this repository);'),
    ('N31', 'docs/NEW_EMITTERS_SUMMARY.md:526', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'The dogfood has 133 theorems, all `[propext, Classical.choice, Quot.sound]`.', 'The dogfood has 133 theorems, all `[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N32', 'docs/NEW_EMITTERS_SUMMARY.md:528-529', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'Both true twins compile.\n', 'Both true twins compile (no record of this kernel run is kept in this repository).\n'),
    ('N33', 'docs/NEW_EMITTERS_SUMMARY.md:564', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'The dogfood has 54 theorems, all `[propext, Classical.choice, Quot.sound]`.', 'The dogfood has 54 theorems, all `[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N34', 'docs/NEW_EMITTERS_SUMMARY.md:567-569', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'runs in the tests. Both true twins\ncompile.', 'runs in the tests. Both true twins\ncompile (no record of this kernel run is kept in this repository).'),
    ('N35', 'docs/NEW_EMITTERS_SUMMARY.md:609', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'The dogfood has 585 + 11 theorems, all `[propext, Classical.choice, Quot.sound]`.', 'The dogfood has 585 + 11 theorems, all `[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N36', 'docs/NEW_EMITTERS_SUMMARY.md:611-612', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', 'kernel rejects the degree-3 point cell, and the true twin compiles.', 'kernel rejects the degree-3 point cell, and the true twin compiles (no record of this kernel run is kept in this repository).'),
    ('N37', 'docs/NEW_EMITTERS_SUMMARY.md:638-639', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', '`examples/anchored_monotone_extension/` (`generate.py --check`; lake project on Mathlib\nv4.32.0).', "`examples/anchored_monotone_extension/` (`generate.py --check`; lake project on Mathlib\nv4.32.0, below the floor; not rebuilt at the pinned toolchain). At the pinned toolchain this emitter's text does not build (measured 2026-12-17); it is not counted as checked there until it does."),
    ('N38', 'docs/NEW_EMITTERS_SUMMARY.md:647', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'The dogfood has 136 theorems, all `[propext, Classical.choice, Quot.sound]`.', 'The dogfood has 136 theorems, all `[propext, Classical.choice, Quot.sound]` at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('N39', 'docs/NEW_EMITTERS_SUMMARY.md:650-652', 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'so the kernel rejects `forged_res0` (its only error), and the\ntrue twin compiles.', 'so the kernel rejected `forged_res0` (its only error) and the\ntrue twin compiled, at v4.32.0, below the floor (no record of that run is kept in this repository); at the pinned toolchain neither twin builds: both stop at the same library-lemma error in the shared prelude (measured 2026-12-17).'),
    ('N42', 'docs/NEW_EMITTERS_SUMMARY.md:685-686', 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'a new lake project and CI job, 31 theorems)', 'a new lake project at v4.32.0, below the floor; no workflow of this repository builds it; 31 theorems)'),
    ('N43', 'docs/NEW_EMITTERS_SUMMARY.md:690', 'O', 'docs/NEW_EMITTERS_SUMMARY.md', '(each false twin rejected by the kernel, each true twin compiles):', '(each false twin rejected by the kernel, each true twin compiles; no record of this kernel run is kept in this repository):'),
    ('N44', 'docs/NEW_EMITTERS_SUMMARY.md:699-700', 'B', 'docs/NEW_EMITTERS_SUMMARY.md', 'Every theorem is\n`[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit` or `native_decide`.', 'Every theorem is\n`[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit` or `native_decide`, at v4.32.0, below the floor; not rebuilt at the pinned toolchain.'),
    ('A1', 'docs/ANALYTIC_CERT_STRUCTURES.md:58', 'O', 'docs/ANALYTIC_CERT_STRUCTURES.md', '`examples/box_robust/lean/BoxRobust.lean` — axiom-clean', '`examples/box_robust/lean/BoxRobust.lean` (not in this repository; no record here) — axiom-clean'),
    ('A2', 'docs/ANALYTIC_CERT_STRUCTURES.md:61', 'C', 'docs/ANALYTIC_CERT_STRUCTURES.md', '**CI job:** `box-robust-compiles`', "**CI job:** none (no workflow of this repository builds the Box-Robust Emitter's text)"),
    ('A3', 'docs/ANALYTIC_CERT_STRUCTURES.md:94', 'O', 'docs/ANALYTIC_CERT_STRUCTURES.md', 'sorry-free and axiom-clean.', 'sorry-free and axiom-clean in the project where it was built (not in this repository; no record here).'),
    ('A4', 'docs/ANALYTIC_CERT_STRUCTURES.md:103', 'C', 'docs/ANALYTIC_CERT_STRUCTURES.md', '**CI job:** `hyperbolicity-compiles`', "**CI job:** none (no workflow of this repository builds the Hyperbolicity Emitter's text)"),
    ('A5', 'docs/ANALYTIC_CERT_STRUCTURES.md:156', 'C', 'docs/ANALYTIC_CERT_STRUCTURES.md', '**CI job:** `turan-box-compiles`', "**CI job:** none (no workflow of this repository builds the Turan-Box Log-Concavity Emitter's text)"),
    ('S1', 'docs/SECOND_PASS_EMITTER_CATALOG.md:148-149', 'O', 'docs/SECOND_PASS_EMITTER_CATALOG.md', 'block (worst-case determinant ≈ +6.19e−10) compiles.', 'block (worst-case determinant ≈ +6.19e−10) compiles (no record of this kernel run is kept in this repository).'),
    ('S2', 'docs/SECOND_PASS_EMITTER_CATALOG.md:151', 'C', 'docs/SECOND_PASS_EMITTER_CATALOG.md', '; CI job `weil-form-enclosure-compiles`.', '; no workflow of this repository builds it (the example is not in this repository).'),
    ('K1', 'docs/COMPARATOR.md:244-247', 'O', 'docs/COMPARATOR.md', 'are independently re-verified in\nCI (', "were independently re-checked in\nthat project's CI, not in this repository (no record here; "),
    ('X1', 'docs/COMPARATOR.md:12-13 (Q-2)', 'C', 'docs/COMPARATOR.md', '(single-file, end-to-end\nCI)', '(single-file, end-to-end;\nno workflow of this repository builds it)'),
    ('P13', 'src/telperion/negctrl_adapters/adapter_twofreq_offline.py:26', 'C', 'src/telperion/negctrl_adapters/adapter_twofreq_offline.py', 'is compiled by the `twofreq-offline-compiles` CI job inside the quasicrystal', 'was compiled in that project, not in this repository (no record here), inside the quasicrystal'),
    ('P23', 'src/telperion/emit_preconnected_cover.py:33-34 (found by the job row; not in the sweep)', 'C', 'src/telperion/emit_preconnected_cover.py', 'the kernel-checked `StripReprR3.lean` (CI job `strip-repr-r3-compiles`, green).', '`StripReprR3.lean`, built in another project (not in this repository; no record here; no workflow of this repository builds it).'),
    ('P15', 'src/telperion/emit_grid_modulus_nonvanishing.py:11', 'O', 'src/telperion/emit_grid_modulus_nonvanishing.py', '(unconditional, axiom-clean).', '(unconditional, axiom-clean in the project where it was built; no record here).'),
    ('P16', 'src/telperion/emit_achievability.py:17', 'O', 'src/telperion/emit_achievability.py', 'kernel-green single-child bound', 'single-child bound (kernel-green in the project where it was built; no record here)'),
    ('P17', 'src/telperion/emit_log_combination.py:30', 'O', 'src/telperion/emit_log_combination.py', 'the two kernel-green theorems of the BG proof', 'the two theorems of the BG proof (kernel-green in that project; no record here)'),
    ('P18', 'src/telperion/emit_pe_duality.py:22', 'O', 'src/telperion/emit_pe_duality.py', 'on the kernel-green proofs already in the repo', 'on proofs built in another project (not in this repository; no record here)'),
    ('P19', 'src/telperion/emit_pe_duality.py:275', 'O', 'src/telperion/emit_pe_duality.py', 'copied VERBATIM from the kernel-green', 'copied VERBATIM (built in another project; no record here) from'),
    # WORD R1C-B62 (bb's class a6137a0c; the read 2f14c6c0 section 4(b)): two README "Proves" rows whose emitted
    # statement's numerals were not typed (U3, PadicValuationEmitter's row, is not a claim needing a bound). The
    # untyped-statements item (F-1; bb's u-5) types them, so both rows are corrected again: old = the words before it.
    ('U1', 'README.md:162', 'C', 'README.md',
     "positive-factored-denominator form (the emitted statement's numerals are not typed today, so for a constant goal "
     "the Lean text does not state the claim) |",
     "positive-factored-denominator form (for a constant goal, the emitted statement writes its numeral-only side with "
     "the type ℝ) |"),
    ('U2', 'README.md:166', 'C', 'README.md',
     "| exact integer/rational identities and powers (for an instance whose sides hold no symbol, IdentityEmitter's "
     "numerals are not typed today and ExactFactEmitter's default type is ℤ, so the Lean text does not state a rational "
     "identity) |",
     "| exact integer/rational identities and powers (for an instance whose sides hold no symbol, IdentityEmitter writes "
     "its numeral-only side with the type ℝ; ExactFactEmitter writes integer facts under its default type ℤ and refuses "
     "a rational side there: a rational fact states ℚ) |"),
    # The fingerprint follow-up (ADDENDUM R1C-B67a; bb's ruling cdbba501): README's stale-hash sentence
    ('R9', 'README.md:428-429', 'C', 'README.md', 'detects any drift byte-for-byte, and a change to emission logic can never ship\nunder a stale hash.', "detects any drift byte-for-byte. Of an emitter's own code the hash covers the\nclass source: a change inside an emitter's class moves it. A module-level helper\nfunction or constant that the class uses is not covered, unless it reaches the\nfile through the profile or the templates; a change there can leave the hash as\nit was, and the byte-for-byte check still reports it as drift."),
    ('T1', 'tests/test_emit_affine_hull_dominance.py:7', 'C', 'tests/test_emit_affine_hull_dominance.py', '`lake build` (CI)', '`lake build`, at v4.32.0, below the floor\n(no workflow of this repository runs it),'),
    ('T2', 'tests/test_emit_anchored_monotone_extension.py:10', 'C', 'tests/test_emit_anchored_monotone_extension.py', '`lake build` (CI)', "`lake build`, at v4.32.0, below the floor\n(no workflow of this repository runs it; at the pinned toolchain this emitter's text does not build,\nmeasured 2026-12-17),"),
    ('T3', 'tests/test_emit_concave_pooled_induction.py:7', 'C', 'tests/test_emit_concave_pooled_induction.py', '`lake build` (CI)', '`lake build`, at v4.32.0, below the floor\n(no workflow of this repository runs it),'),
    ('T4', 'tests/test_emit_factored_endpoint_enclosure.py:7', 'C', 'tests/test_emit_factored_endpoint_enclosure.py', '``lake build`` (CI)', '``lake build``, at v4.32.0, below the floor\n(no workflow of this repository runs it)'),
    ('T5', 'tests/test_emit_single_crossing_ladder.py:8', 'C', 'tests/test_emit_single_crossing_ladder.py', '`lake build` (CI)', '`lake build`, at v4.32.0, below the floor\n(no workflow of this repository runs it),'),
    ('T6', 'tests/test_emit_typed_cavity_induction.py:10', 'C', 'tests/test_emit_typed_cavity_induction.py', '`lake build` (CI)', '`lake build`, at v4.32.0, below the floor\n(no workflow of this repository runs it),'),
    ('T7', 'tests/test_emit_dvp_atoms.py:2-3', 'C', 'tests/test_emit_dvp_atoms.py', 'Kernel verification of the emitted Lean is in\nCI (job `dvp-atoms-compiles`) + examples/dvp_atoms.', 'No workflow of this repository builds the emitted Lean, and\nexamples/dvp_atoms is not in this repository.'),
    ('T8', 'tests/test_emit_dvp_bc_atoms.py:2-3', 'C', 'tests/test_emit_dvp_bc_atoms.py', 'Kernel verification of the emitted\nLean is in CI (job `dvp-bc-atoms-compiles`) + examples/dvp_bc_atoms.', 'No workflow of this repository builds the\nemitted Lean, and examples/dvp_bc_atoms is not in this repository.'),
    ('T9', 'tests/test_emit_dvp_geom_atoms.py:2-3', 'C', 'tests/test_emit_dvp_geom_atoms.py', 'Kernel verification of the emitted Lean is in\nCI (job `dvp-geom-atoms-compiles`) + examples/dvp_geom_atoms.', 'No workflow of this repository builds the emitted Lean, and\nexamples/dvp_geom_atoms is not in this repository.'),
    ('T10', 'tests/test_closure_audit.py:12-13', 'C', 'tests/test_closure_audit.py', 'the telperion-lean-e2e\n`closure-audit-compiles` job does that on examples/closure_audit, and', 'no workflow of this\nrepository does that on examples/closure_audit, and'),
    ('T11', 'tests/test_negctrl_twofreq_offline.py:11-12', 'O', 'tests/test_negctrl_twofreq_offline.py', 'The hypothesis-free island theorem is what the\n`twofreq-offline-compiles` CI job builds.', "The hypothesis-free island theorem was compiled in\nthe quasicrystal island's project, not in this repository (no record here)."),
    ('T12', 'tests/test_emit_range_completeness.py:9-10', 'IS', 'tests/test_emit_range_completeness.py', 'Lean-gated, the example compiling\naxiom-clean plus', 'Lean-gated, that the example compiles\naxiom-clean (checked when that test runs) plus'),
    ('T13', 'tests/test_signature_gate.py:5-6', 'C', 'tests/test_signature_gate.py', 'runs against the built zero_free_bridge env\nin CI (job `rh-signature-gate`) and in scratch/rh_axle_apply.py #5.', 'runs against a built zero_free_bridge env\n(neither it nor scratch/rh_axle_apply.py is in this repository; no workflow of this repository runs it).'),
    # The emitted-claims item (its note v0.4, bb's R-251): the three lines this table excepted until then
    ('P20', 'src/telperion/emit_pe_duality.py:283 (the emitted-claims item, its H1)', 'C', 'src/telperion/emit_pe_duality.py', '(Copied verbatim from the kernel-green KnapsackSOS.Duality.SOSRefutation.) -/', '(Copied verbatim from KnapsackSOS.Duality.SOSRefutation, in a project that is not part of this repository.) -/'),
    ('P21', 'src/telperion/emit_pe_duality.py:295 (the emitted-claims item, its H2)', 'C', 'src/telperion/emit_pe_duality.py', '(Copied verbatim from the kernel-green KnapsackSOS.Duality.no_refutation:', '(Copied verbatim from KnapsackSOS.Duality.no_refutation, in a project that is not part of this repository:'),
    ('P22', 'src/telperion/emit_pe_duality.py:511 (the emitted-claims item, its P22)', 'C', 'src/telperion/emit_pe_duality.py', 'Models the kernel-green ``examples/g1_floors/lean/Duality.lean`` /', 'Models, in a project that is not part of this repository, ``examples/g1_floors/lean/Duality.lean`` /'),
    # bb's x-1 (R-308, R-310): five lines of examples/bernoulli claimed a CI this repository does not have
    ('B1', "examples/bernoulli/README.md:17 (bb's x-1, R-310)", 'C', 'examples/bernoulli/README.md', 'emitted Lean is verified by the kernel in CI only.)', 'emitted Lean is not built by any workflow of this repository: Lean checks it only when someone builds it.)'),
    ('B2', "examples/bernoulli/lean/README.md:13 (bb's x-1, R-310)", 'C', 'examples/bernoulli/lean/README.md', 'CI: `.github/workflows/telperion-comparator.yml` builds mathlib + both modules,', 'No workflow of this repository builds it (it holds only `ci.yml` and `lean-checks.yml`); a run by hand builds mathlib + both modules,'),
    ('B3', "examples/bernoulli/lean/README.md:49 (bb's x-1, R-310)", 'C', 'examples/bernoulli/lean/README.md', 'the real guarantee), so the CI points `COMPARATOR_LANDRUN` at a small shim that', 'the real guarantee), so a run by hand may point `COMPARATOR_LANDRUN` at a small shim that'),
    ('B4', "examples/bernoulli/lean/README.md:60 (bb's x-1, R-310)", 'C', 'examples/bernoulli/lean/README.md', '`comparator-sandbox-check` CI job self-tests it (bwrap runs, `--` survives, writes', '`comparator-sandbox-check` job is in no workflow of this repository, so nothing here self-tests it (bwrap runs, `--` survives, writes'),
    ('B5', "examples/bernoulli/lean/README.md:72 (bb's x-1, R-310)", 'C', 'examples/bernoulli/lean/README.md', 'independently-implemented kernels. The CI job builds nanoda and runs with it', 'independently-implemented kernels. No workflow of this repository builds nanoda or runs with it'),
    # Row 77 (bb's R-310, R-315): the examples' prose and docs/ (EXAMPLES_PROSE_SWEEP_NOTE v0.4 section 8)
    ('G1', "examples/bohr_mollerup_gamma_ratio/generate.py:6 (row 77, bb's R-315)", 'C', 'examples/bohr_mollerup_gamma_ratio/generate.py', 'Three kernel-checked enclosures', 'Three enclosures (no build record here)'),
    ('G2', "examples/scaled_interval_eval/generate.py:6 (row 77, bb's R-315)", 'C', 'examples/scaled_interval_eval/generate.py', 'each a kernel-checked real enclosure', 'each a real enclosure (no build record here)'),
    ('G3', "examples/concave_pooled_induction/generate.py:29 (row 77, bb's R-315)", 'C', 'examples/concave_pooled_induction/generate.py', 'kernel-checked certificate.', 'certificate (no build record here).'),
    ('G4', "examples/log_combination/generate.py:11 (row 77, bb's R-315)", 'C', 'examples/log_combination/generate.py', 'kernel-checked via Mathlib,', 'checked by Lean via Mathlib when built (no build record here),'),
    ('G5', "examples/log_combination/generate.py:23 (row 77, bb's R-315)", 'C', 'examples/log_combination/generate.py', 'the two kernel-green BG theorems at', 'the two BG theorems (built in another project; no record here) at'),
    ('G6', "examples/log_combination/generate.py:69 (row 77, bb's R-315)", 'C', 'examples/log_combination/generate.py', 'Both build GREEN against R3Cert.BGSCLInduction', 'Both were built against R3Cert.BGSCLInduction in another project (no record here)'),
    ('G7', "examples/log_combination/generate.py:77 (row 77, bb's R-315)", 'C', 'examples/log_combination/generate.py', 'Builds GREEN against BGSCLInduction.', 'Built against BGSCLInduction in another project (no record here).'),
    ('G8', "examples/primality/generate.py:18 (row 77, bb's R-315)", 'C', 'examples/primality/generate.py', 'The discharge pattern is proven green (PR #57)', 'The discharge pattern was built in another repository (its PR #57; no record here)'),
    ('G9', "examples/rational_sos/generate.py:8 (row 77, bb's R-315)", 'C', 'examples/rational_sos/generate.py', 'frozen Lean compile-gated in audit-compiles', "frozen Lean compile-gated in another project's CI, not here"),
    ('D1', "docs/COMPARATOR.md:209 (row 77, bb's R-315)", 'C', 'docs/COMPARATOR.md', 'so the CI points', 'so a run by hand may point'),
    ('D2', "docs/COMPARATOR.md:219 (row 77, bb's R-315)", 'C', 'docs/COMPARATOR.md', 'The `comparator-sandbox-check` CI job self-tests it', 'No workflow of this repository has the `comparator-sandbox-check` job that self-tests it'),
    ('D3', "docs/GETTING_STARTED.md:100 (row 77, bb's R-315)", 'C', 'docs/GETTING_STARTED.md', '`telperion-comparator` CI job runs; it is not required for local use.', '`telperion-comparator` job runs (not in this repository); it is not required for local use.'),
    ('D4', "docs/METHODOLOGY.md:68 (row 77, bb's R-315)", 'C', 'docs/METHODOLOGY.md', '(`../proof/` in this repository), where the pattern produced 200+ CI-green', '(`../proof/`, another project, not in this repository; no record here), where the pattern produced 200+'),
    ('D5', "docs/METHODOLOGY.md:75 (row 77, bb's R-315)", 'C', 'docs/METHODOLOGY.md', 'CI-checked witness.', 'kept witness (in another project; no record here).'),
    ('D6', "docs/NEW_EMITTERS_SUMMARY.md:31 (row 77, bb's R-315)", 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'd=2,3 build-verified;', 'd=2,3 built when written (no record here);'),
    ('D7', "docs/NEW_EMITTERS_SUMMARY.md:102 (row 77, bb's R-315)", 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'each built GREEN against the real `R3Cert.BGSCLInduction`', 'each built against the real `R3Cert.BGSCLInduction` in another project (no record here)'),
    ('D8', "docs/NEW_EMITTERS_SUMMARY.md:125 (row 77, bb's R-315)", 'C', 'docs/NEW_EMITTERS_SUMMARY.md', 'a README row, a CI job, and a', 'a README row (no workflow of this repository builds examples), and a'),
    ('D9', "docs/TACTIC_CONTRACT.md:21 (row 77, bb's R-315)", 'C', 'docs/TACTIC_CONTRACT.md', 'manifest, compiled in CI on every push).', 'manifest; no workflow of this repository compiles it).'),
    ('F1', "examples/bernoulli/lean/README.md:51 (row 77, bb's R-315)", 'C', 'examples/bernoulli/lean/README.md', 'See `.github/workflows/telperion-comparator.yml`.', 'The workflow `telperion-comparator.yml` that ran it is not in this repository.'),
    ('F2', "examples/bernoulli/lean/README.md:56 (row 77, bb's R-315)", 'C', 'examples/bernoulli/lean/README.md', '`.github/comparator/landrun-bwrap.sh` — a landrun-CLI-compatible wrapper backed by', '`landrun-bwrap.sh` (not in this repository), a landrun-CLI-compatible wrapper backed by'),
    ('F3', "docs/COMPARATOR.md:197 (row 77, bb's R-315)", 'C', 'docs/COMPARATOR.md', 'See `.github/workflows/telperion-comparator.yml` for the reference job.', 'The reference job, `telperion-comparator.yml`, is not in this repository.'),
    ('F4', "examples/bernoulli/lean/lakefile.toml:22 (row 77, bb's R-315)", 'C', 'examples/bernoulli/lean/lakefile.toml', '# .github/workflows/telperion-comparator.yml.', '# the telperion-comparator workflow, which is not in this repository.'),
    ('F5', "examples/bernoulli/generate.py:164 (row 77, bb's R-315)", 'C', 'examples/bernoulli/generate.py', 'build); see .github/workflows/telperion-comparator.yml.', 'build); the telperion-comparator workflow that runs it is not in this repository.'),
    ('M1', "missions/judge/README.md:100 (row 77, bb's R-315)", 'C', 'missions/judge/README.md', 'CI: `.github/workflows/missions-comparator.yml` (regenerates', 'CI (`missions-comparator.yml`, a workflow not in this repository) (regenerates'),
    ('Y1', "docs/ARCHITECTURE.md:52 (row 77, bb's R-315)", 'C', 'docs/ARCHITECTURE.md', '(the source of truth for what CI regenerates and checks).', '(the source of truth for what `telperion verify` regenerates and checks; no workflow here runs it).'),
    ('Y2', "docs/AUDIT_INDEPENDENCE_2026-09-23.md:71 (row 77, bb's R-315)", 'C', 'docs/AUDIT_INDEPENDENCE_2026-09-23.md', 'Comparator, `.github/workflows/missions-comparator.yml`) passed', 'Comparator, `missions-comparator.yml`, a workflow not in this repository) passed'),
    ('Y3', "docs/AUDIT_INDEPENDENCE_2026-09-23.md:87 (row 77, bb's R-315)", 'C', 'docs/AUDIT_INDEPENDENCE_2026-09-23.md', 'and diffed in CI), not from the artifact;', 'and diffed by that workflow, not here), not from the artifact;'),
]
AX_NEW = 'axiom-clean when it was written (no record of that check is kept in this repository)'
#: (id, file, the Block 1 row that supports 'compiles clean'): the 13 re-classed docstrings.
RECLASS = [
    ('P1', 'src/telperion/negctrl_adapters/adapter_bohr_mollerup_gamma_ratio.py', 'S1.03'),
    ('P2', 'src/telperion/negctrl_adapters/adapter_complex_re_im_split.py', 'S1.06'),
    ('P3', 'src/telperion/negctrl_adapters/adapter_enclosure_tree.py', 'S1.14'),
    ('P4', 'src/telperion/negctrl_adapters/adapter_exp_enclosure.py', 'S1.17'),
    ('P5', 'src/telperion/negctrl_adapters/adapter_exp_threshold.py', 'S1.19'),
    ('P6', 'src/telperion/negctrl_adapters/adapter_nat_root_bracket_table.py', 'S1.33'),
    ('P7', 'src/telperion/negctrl_adapters/adapter_preordering_multiplier.py', 'S1.36'),
    ('P8', 'src/telperion/negctrl_adapters/adapter_quadratic_order_root_table.py', 'S1.37'),
    ('P9', 'src/telperion/negctrl_adapters/adapter_range_completeness.py', 'S1.38'),
    ('P10', 'src/telperion/negctrl_adapters/adapter_scaled_interval_eval.py', 'S1.45'),
    ('P11', 'src/telperion/negctrl_adapters/adapter_twofreq_offline.py', 'S1.51'),
    ('P12', 'src/telperion/negctrl_adapters/adapter_zero_sum_majorant.py', 'S1.58'),
    ('P14', 'src/telperion/emit_interval_gram_inertia.py', 'S1.28'),
]
#: (id, file, words it still holds, reason): none since the emitted-claims item corrected P20-P22 (pinned above).
EXCEPTIONS: list = []
#: The job-name row's exceptions, each with its reason.
JOB_EXCEPTIONS = [
    ('J1', 'src/telperion/sos_sdp.py', 'audit-compiles', "a design comment naming a compile gate of another project's workflow, not a job of this repository and not a claim of a result (the sweep: NOT A CLAIM)"),
]
JOB_EXCEPTION_DIRS = {'docs/superpowers/': 'plan documents: steps to take, not claims (bb)'}


# ---------------------------------------------------------------------------------------------- the bound rule
_LIST = re.compile(r"axiom[- ]clean|standard axioms|Quot\.sound|kernel[- ]checked|builds clean|built clean|"
                   r"compiles clean", re.IGNORECASE)
_DOGFOOD = re.compile(r"dogfood", re.IGNORECASE)
_CLASS = re.compile(r"\b([A-Z]\w*Emitter)\b")
_MODULE = re.compile(r"\b(emit_\w+)\b")
_EXCLUDED_DOC_DIRS = {"docs/superpowers/": "design specs and plans of 2026-09, kept as written (the same exclusion "
                                           "as test_r1c_o11_trust_doc's)"}


def phrase_for(toolchain: str | None) -> str:
    """The bound phrase a unit must carry for a folder: its own version below the floor, or the strict side."""
    if toolchain is None:
        return STRICT
    return f"at v{toolchain.rsplit(':v', 1)[1]}, below the floor; not rebuilt at the pinned toolchain"


def example_folders(root: Path = ROOT) -> dict:
    """{folder name: (toolchain or None, its emitter names)} for every examples/<name>/ that is not at or above the
    floor: below the floor, or with no toolchain file (the strict side). Emitter names come from the folder's own
    Python files (class names ending in Emitter, and emit_* module names)."""
    out = {}
    for d in sorted(p for p in (root / "examples").iterdir() if p.is_dir()):
        tcs = sorted(t for t in d.rglob("lean-toolchain") if ".lake" not in t.parts)
        tc = tcs[0].read_text(encoding="utf-8").strip() if tcs else None
        if tc is not None and not policy.below_floor(tc):
            continue
        names = set()
        for py in d.rglob("*.py"):
            text = py.read_text(encoding="utf-8", errors="replace")
            names |= set(_CLASS.findall(text)) | set(_MODULE.findall(text))
        out[d.name] = (tc, sorted(names))
    return out


def claim_files(root: Path = ROOT) -> list:
    files = [root / "README.md"] + sorted((root / "docs").rglob("*.md"))
    return [f for f in files if not any(f.relative_to(root).as_posix().startswith(x) for x in _EXCLUDED_DOC_DIRS)]


def units(text: str) -> list:
    """(first line, unit text, its section's text, is a table row) of a Markdown text: each table row on its own; each
    paragraph outside fenced code; a heading starts a new section."""
    lines = text.splitlines()
    secs, cur = [], []
    for ln in lines:
        if ln.startswith("#"):
            secs.append("\n".join(cur))
            cur = [ln]
        else:
            cur.append(ln)
    secs.append("\n".join(cur))
    out, para, p0, fence, si = [], [], 0, False, 0

    def flush():
        if para:
            out.append((p0, "\n".join(para), secs[si], False))
            para.clear()
    for i, ln in enumerate(lines, 1):
        if ln.startswith("#"):
            flush()
            si += 1
            continue
        if ln.strip().startswith("```"):
            fence = not fence
            flush()
            continue
        if fence:
            continue
        if ln.startswith("|"):
            flush()
            out.append((i, ln, secs[si], True))
            continue
        if not ln.strip():
            flush()
            continue
        if not para:
            p0 = i
        para.append(ln)
    flush()
    return out


def _names(unit: str, folder: str, names) -> bool:
    return f"examples/{folder}" in unit or any(re.search(r"\b" + re.escape(n) + r"\b", unit) for n in names)


def claim_units(root: Path = ROOT) -> list:
    """(file:line, folder, unit text, section) of every unit that the rule asks for a bound phrase."""
    folders = example_folders(root)
    out = []
    for f in claim_files(root):
        rel = f.relative_to(root).as_posix()
        for i, u, sec, row in units(f.read_text(encoding="utf-8")):
            if not _LIST.search(u):
                continue
            for name, (tc, names) in folders.items():
                if name in RECORDS:
                    continue
                if _names(u, name, names) or (not row and _DOGFOOD.search(u) and _names(sec, name, names)):
                    out.append((f"{rel}:{i}", name, u, u if row else sec))
    return out


_UNITS = claim_units()
#: The pinned lines of class B that the list of record marks as ALSO units of the bound rule: the rule's reader must
#: find a unit holding each one's old words (before the fix) or new words (after it).
#: The list of record (backlog row 65, bb's R-238 and R-296): the pinned entries are exactly its entries. Read from
#: CLAIMS_NOTE v0.8 sections 3.1 (67 entries), 3.3a (T1-T13), 3.3b (R9) and 3.5 (U1, U2), with P20-P22's new words
#: from EMITTED_CLAIMS_NOTE v0.4 and U2's from EXACTFACT_NOTE v0.1 section 9; taken at main 6d96e264. A change to an
#: entry changes these values in the same commit, and that commit's message names the note version they come from.
#: B1-B5: bb's x-1 (R-308, R-310), CLAIMS_LIMITS_NOTE v0.5 section 7; the values retaken then (88).
#: G1-G9, D1-D9, F1-F5, M1, Y1-Y3: row 77 (bb's R-315), EXAMPLES_PROSE_SWEEP_NOTE v0.4 section 8; retaken (115).
RECORD_COUNT = 115
RECORD_IDS_MD5 = "c070d8511e68543920f42bd0336d2663"
RECORD_ENTRIES_MD5 = "9a451ec28c831d1f0b7dff8e1903d37e"
RECORD_IDS = ('R1', 'R2', 'R3', 'R4', 'R5', 'R6', 'R7', 'R8', 'N1', 'N3', 'N4', 'N6', 'N7', 'N8', 'N9', 'N10', 'N11',
              'N12', 'N13', 'N14', 'N15', 'N16', 'N17', 'N18', 'N19', 'N20', 'N21', 'N22', 'N23', 'N24', 'N25',
              'N26', 'N27', 'N28', 'N29', 'N30', 'N31', 'N32', 'N33', 'N34', 'N35', 'N36', 'N37', 'N38', 'N39',
              'N42', 'N43', 'N44', 'A1', 'A2', 'A3', 'A4', 'A5', 'S1', 'S2', 'K1', 'X1', 'P13', 'P23', 'P15', 'P16',
              'P17', 'P18', 'P19', 'U1', 'U2', 'R9', 'T1', 'T2', 'T3', 'T4', 'T5', 'T6', 'T7', 'T8', 'T9', 'T10',
              'T11', 'T12', 'T13', 'P20', 'P21', 'P22',
              'B1', 'B2', 'B3', 'B4', 'B5',
              'G1', 'G2', 'G3', 'G4', 'G5', 'G6', 'G7', 'G8', 'G9', 'D1', 'D2', 'D3', 'D4', 'D5', 'D6', 'D7',
              'D8', 'D9', 'F1', 'F2', 'F3', 'F4', 'F5', 'M1', 'Y1', 'Y2', 'Y3')
#: The hand-written example files at main 6d96e264 (backlog row 67): facts of the tree; one that vanishes is a finding.
HAND_WRITTEN = (
    "examples/bernoulli/lean/BernoulliChallenge.lean",
    "examples/closure_audit/lean/Audit.lean",
    "examples/closure_audit/lean/AuditRedeclare.lean",
    "examples/closure_audit/lean/AuditTainted.lean",
    "examples/closure_audit/lean/ClosureAuditExample.lean",
    "examples/closure_audit/lean/ClosureAuditExample/Example.lean",
    "examples/closure_audit/lean/ClosureAuditExample/Redeclare.lean",
    "examples/closure_audit/lean/ClosureAuditExample/Tainted.lean",
    "examples/gram_inertia/lean/AxiomGuardGramInertia.lean",
    "examples/hermitian_moment/lean/AxiomGuardRHLinalg.lean",
    "examples/hermitian_moment/lean/RHLinalg.lean",
    "examples/hermitian_moment/lean/RHLinalg/HermitianPosPart.lean",
    "examples/hermitian_moment/lean/RHLinalg/Inertia.lean",
    "examples/hermitian_moment/lean/RHLinalg/PosIndex.lean",
    "examples/hermitian_moment/lean/RHLinalg/RankTrace.lean",
    "examples/hermitian_moment/lean/RHLinalg/Sylvester.lean",
    "examples/hermitian_moment/lean/RHLinalg/VonNeumann.lean",
    "examples/hermitian_moment/lean/RHLinalg/Weyl.lean",
    "examples/mobius_tangent_cell/lean/AxiomGuardMobiusTangentCell.lean",
    "examples/scaled_interval_eval/lean/AxiomGuardScaledIntervalEval.lean",
    "examples/typed_cavity_induction/lean/TypedCavityInductionRandic.lean",
)
#: (id, file, words of the line, reason): a hand-written line that stays. An entry clears the line's kernel, generator
#: and provenance words; never a version.
HW_EXCEPTIONS: list = [
    ("H1", "examples/hermitian_moment/lean/AxiomGuardRHLinalg.lean",
     "Axiom guard for the RHLinalg prelude (ported from",
     "provenance, in the past tense: where the port came from; it claims no check and no build (backlog row "
     "67, its provenance rule)"),
]
BOUND_RULE_UNITS = ("R3", "R4", "R5", "R6", "R7", "R8", "N20", "N23", "N25", "N26", "N28", "N29", "N31", "N33", "N35",
                    "N38")


@pytest.mark.parametrize("where,folder,unit,section", _UNITS, ids=[f"{w}:{f}" for w, f, _u, _s in _UNITS])
def test_bound_rule_each_unit_carries_its_phrase(where, folder, unit, section):
    tc = example_folders()[folder][0]
    want = phrase_for(tc)
    assert want in " ".join(unit.split()), f"{where} names examples/{folder} beside a verification word without: {want}"


def test_bound_rule_is_live_its_reader_finds_a_unit_for_each_pinned_unit_of_the_rule():
    """Liveness: if the units reader found nothing (a broken pattern, a moved folder), the row above would collect no id
    and pass quietly. A fact of the tree, before and after the fix: each pinned line the list of record marks as a unit
    of the rule sits in a unit the reader finds. The line is found by its ANCHOR, the words its old and new texts start
    with, so a half-made fix is left to its pinned row and is not reported here as a reader that found nothing."""
    pinned = {p[0]: p for p in PINNED}
    flat = [" ".join(u.split()) for _w, _f, u, _s in _UNITS]
    anchors = {rid: os.path.commonprefix([" ".join(pinned[rid][4].split()), " ".join(pinned[rid][5].split())])
               for rid in BOUND_RULE_UNITS}
    short = {rid: a for rid, a in anchors.items() if len(a) < 12}
    assert short == {}, f"anchors too short to place a line: {short}"
    missing = [rid for rid, a in anchors.items() if not any(a in u for u in flat)]
    assert missing == [], f"the bound rule's reader finds no unit for {missing} ({len(_UNITS)} units found)"


def test_bound_rule_records_name_a_toolchain_at_or_above_the_floor():
    for folder, (record, tc) in RECORDS.items():
        assert record and not policy.below_floor(tc), (folder, record, tc)


@pytest.mark.parametrize("emitter", sorted(NOT_BUILT_AT_PIN))
def test_an_emitter_whose_text_does_not_build_at_the_pin_says_so_where_it_is_claimed(emitter):
    """Every unit of the rule that names this emitter's folder has, in its section (a table row: in itself), the
    sentence that its text does not build at the pinned toolchain, with the date of the measurement."""
    want = NOT_BUILT_SENTENCE.format(date=NOT_BUILT_AT_PIN[emitter])
    hits = [(w, s) for w, f, _u, s in _UNITS if emitter in example_folders()[f][1]]
    assert hits, emitter
    missing = [w for w, s in hits if want not in " ".join(s.split())]
    assert missing == [], f"{emitter}: no '{want}' beside {missing}"


# ---------------------------------------------------------------------------------------------- the pinned lines
def _text(rel: str) -> str:
    return (ROOT / rel).read_text(encoding="utf-8")


@pytest.mark.parametrize("rid,ref,kind,rel,old,new", PINNED, ids=[p[0] for p in PINNED])
def test_pinned_line_is_bounded_or_corrected(rid, ref, kind, rel, old, new):
    text = _text(rel)
    assert old not in text, f"{rid} ({ref}, class {kind}): the unbounded words are still there"
    assert text.count(new) == 1, f"{rid} ({ref}, class {kind}): the bounded words are not there once"


@pytest.mark.parametrize("rid,rel,row", RECLASS, ids=[r[0] for r in RECLASS])
def test_reclassed_docstring_keeps_compiles_and_bounds_axiom_clean(rid, rel, row):
    """bb's principle: 'compiles clean' is the adapter's sample building (Block 1, the row named); 'axiom-clean' has
    no record and is bounded."""
    text = _text(rel)
    assert AX_NEW in text, f"{rid}: 'axiom-clean' is not bounded ({row} supports 'compiles clean' only)"
    assert text.count("axiom-clean") == text.count(AX_NEW), f"{rid}: an unbounded 'axiom-clean' is left"


def test_exceptions_are_live():
    """Each exception names a file that still holds its words (a stale entry fails), with its reason. ONE test over
    the table, so an empty table is a pass that ran, never a skip."""
    for rid, rel, word, reason in EXCEPTIONS:
        _exception_is_live(rid, rel, word, reason)


def _exception_is_live(rid, rel, word, reason):
    assert reason and word in _text(rel), (rid, rel)


# ---------------------------------------------------------------------------------------------- the job names
_JOB_COMPILES = re.compile(r"(?<![\w<>/.-])([a-z0-9]+(?:-[a-z0-9]+)*-compiles)\b")
_JOB_TICKED = re.compile(r"\bjob\s+`([A-Za-z0-9_-]+)`", re.IGNORECASE)


def defined_jobs(root: Path = ROOT) -> set:
    """The job ids every workflow file defines: the keys under its top-level `jobs:`."""
    out = set()
    for wf in sorted((root / ".github" / "workflows").glob("*.y*ml")):
        on = False
        for ln in wf.read_text(encoding="utf-8").splitlines():
            if re.match(r"^jobs:\s*$", ln):
                on = True
                continue
            if on and re.match(r"^\S", ln):
                on = False
            m = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", ln) if on else None
            if m:
                out.add(m.group(1))
    return out


def written_jobs(root: Path = ROOT, exceptions: bool = True) -> list:
    """(file:line, name) of every job name written in README.md, docs/, src/ and tests/ (two closed forms: a token
    ending in `-compiles`; a backticked name right after the word `job`), less the exceptions (unless `exceptions` is
    False: the liveness check reads the excepted files too)."""
    skip = {rel for _r, rel, _w, _why in JOB_EXCEPTIONS} if exceptions else set()
    files = [root / "README.md", *sorted((root / "docs").rglob("*.md")), *sorted((root / "src").rglob("*.py")),
             *sorted((root / "tests").rglob("*.py"))]
    out = []
    for f in files:
        rel = f.relative_to(root).as_posix()
        if rel in skip or rel == SELF or any(rel.startswith(d) for d in JOB_EXCEPTION_DIRS):
            continue
        for i, ln in enumerate(f.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            for name in sorted(set(_JOB_COMPILES.findall(ln) + _JOB_TICKED.findall(ln))):
                out.append((f"{rel}:{i}", name))
    return out


#: Facts of the tree for the liveness check: the jobs the two workflow files define today.
WORKFLOW_JOBS = {"test", "kernel-policy", "lean-checks"}


def undefined_written_jobs(root: Path = ROOT) -> list:
    """(file:line, name) of every written job name (less the exceptions) that no workflow of the tree defines."""
    defined = defined_jobs(root)
    return [(w, n) for w, n in written_jobs(root) if n not in defined]


def test_every_written_job_name_is_a_job_a_workflow_defines():
    """ONE test over the tree (not one per name found): on a clean tree it is a pass that ran, never a skip."""
    bad = undefined_written_jobs()
    assert bad == [], ("written job names that no workflow of this repository defines: "
                       + "; ".join(f"{w} `{n}`" for w, n in bad))


def test_job_row_is_live_its_readers_find_the_workflows_jobs_and_each_excepted_name():
    """Liveness: a reader that found nothing would make the row above pass quietly. Facts of the tree: the workflow
    files define `test`, `kernel-policy` and `lean-checks`; and read with its exceptions lifted, the scanner finds each
    job exception's name in that exception's own file (J1's stays when the test docstrings are fixed)."""
    assert WORKFLOW_JOBS <= defined_jobs(), f"the workflow reader finds {sorted(defined_jobs())}"
    found = {(w.rsplit(":", 1)[0], n) for w, n in written_jobs(exceptions=False)}
    missing = [(rid, rel, word) for rid, rel, word, _why in JOB_EXCEPTIONS if (rel, word) not in found]
    assert missing == [], f"the job-name scanner does not find {missing}"


@pytest.mark.parametrize("rid,rel,word,reason", JOB_EXCEPTIONS, ids=[e[0] for e in JOB_EXCEPTIONS])
def test_job_exceptions_are_live(rid, rel, word, reason):
    assert reason and word in _text(rel), (rid, rel)


# ---------------------------------------------------------------------------------------------- the list of record
def _record_digest(entries) -> tuple:
    ids = sorted(e[0] for e in entries)
    return (len(entries), hashlib.md5("\n".join(ids).encode("utf-8")).hexdigest(),
            hashlib.md5("\n".join(repr(tuple(e)) for e in sorted(entries)).encode("utf-8")).hexdigest())


def test_pinned_entries_are_the_list_of_record():
    """ONE test, always run: a pinned entry removed, added, renamed or loosened fails it, by name."""
    got, have = _record_digest(PINNED), {p[0] for p in PINNED}
    assert got == (RECORD_COUNT, RECORD_IDS_MD5, RECORD_ENTRIES_MD5), (
        f"the pinned entries are not the list of record: missing {sorted(set(RECORD_IDS) - have)}, added "
        f"{sorted(have - set(RECORD_IDS))}; count {got[0]} (record {RECORD_COUNT}); ids md5 {got[1]} (record "
        f"{RECORD_IDS_MD5}); entries md5 {got[2]} (record {RECORD_ENTRIES_MD5})")


# ---------------------------------------------------------------------------------------------- hand-written examples
def hand_written_findings(files, exceptions=None) -> list:
    """(file :line, word) of every word of the files' lines that the rule (with the `CI` form) does not clear."""
    exceptions = HW_EXCEPTIONS if exceptions is None else exceptions
    out = set()
    for rel, text in files:
        lines = text.split("\n")
        for i, (ln, para) in enumerate(zip(lines, paragraphs(lines)), 1):
            exc = any(f == rel and words in ln for _i, f, words, _r in exceptions)
            for _k, word in offenders(ln, para, exc, ci=True):
                out.add((f"{rel}:{i}", word))
    return sorted(out)


def test_hand_written_example_files_claim_no_unrecorded_check():
    """ONE test over every hand-written example file: a clean tree is a pass that ran, never a skip."""
    _emitted, hand = example_lean_files()
    found = hand_written_findings(hand)
    by: dict = {}
    for where, word in found:
        by.setdefault(where, []).append(word)
    assert found == [], (f"{len(by)} hand-written example lines break the rule: "
                         + "; ".join(f"{w} [{', '.join(ws)}]" for w, ws in by.items()))


def test_liveness_example_lean_files_split_emitted_and_hand_written():
    emitted, hand = example_lean_files()
    e, h = {r for r, _t in emitted}, {r for r, _t in hand}
    every = {p.relative_to(ROOT).as_posix() for p in (ROOT / "examples").rglob("*.lean")} - {
        r for r in (p.relative_to(ROOT).as_posix() for p in (ROOT / "examples").rglob("*.lean")) if "/.lake/" in r}
    assert not (e & h) and (e | h) == every, sorted((e & h) | (every ^ (e | h)))
    assert set(HAND_WRITTEN) <= h, f"named hand-written files not found: {sorted(set(HAND_WRITTEN) - h)}"


def test_control_hand_written_ci_claim_fails_and_honest_line_passes():
    files = [("x.lean", "/-\nCI runs `lake env lean x.lean`, and a regression here fails CI.\n-/\n"),
             ("y.lean", "/-\nNo workflow of this repository runs this guard.\n-/\n"),
             ("z.lean", "-- `CI.taylor` bounds the remainder\n")]
    assert hand_written_findings(files, []) == [("x.lean:2", "CI")]


def test_control_a_new_hand_written_file_is_read_with_no_edit(tmp_path):
    lean = tmp_path / "examples" / "new" / "lean"
    lean.mkdir(parents=True)
    (lean / "New.lean").write_text("-- CI runs this file\n", encoding="utf-8")
    (lean / "Emitted.lean").write_text("/- telperion 0 | family f | input-hash 0\n   CI runs this.  -/\n",
                                       encoding="utf-8")
    emitted, hand = example_lean_files(tmp_path)
    assert [r for r, _t in hand] == ["examples/new/lean/New.lean"]
    assert [r for r, _t in emitted] == ["examples/new/lean/Emitted.lean"]
    assert hand_written_findings(hand, []) == [("examples/new/lean/New.lean:1", "CI")]


# ---------------------------------------------------------------------------------------------- the named workflows
#: Every `.github/workflows/<name>` written in committed prose is a file of the tree (backlog row 77, bb's v-1). The
#: prose read: README.md; docs/ but docs/superpowers/ (dated plans, its README says so); missions/**/*.md; every
#: committed text file under examples/. Left out, each with its reason:
WORKFLOW_LEFT_OUT = {
    "CHANGELOG.md": "a record of what changed: its entries name the workflows of their day",
    "src/": "code, not prose: scaffold.py names the workflow it WRITES into a user's new project, and "
            "missions/judge.py another repository's",
    "tests/": "code, not prose: this file names planted ones",
    "docs/superpowers/": "dated working plans and design specs, not records (docs/superpowers/README.md)",
}
#: (id, file, workflow name, reason): a named workflow that is not this repository's, said so on its line.
WORKFLOW_EXCEPTIONS = [
    ("W1", "docs/COMPARATOR.md", "proof-comparator.yml",
     "another project's workflow, and the line says so: \"that project's CI, not in this repository (no record "
     "here)\""),
]
_WORKFLOW = re.compile(r"\.github/workflows/([A-Za-z0-9_-]+\.ya?ml)")
SUPERPOWERS_LINE = ('These are dated working plans and design specs (2026-08 and 2026-09). They record what was int'
                    'ended, not what was built or checked; nothing here is a claim that a check ran.')


def workflow_prose_files(root: Path = ROOT) -> list:
    files = [root / "README.md"] + sorted((root / "docs").rglob("*.md")) + sorted((root / "missions").rglob("*.md"))
    files += sorted(p for p in (root / "examples").rglob("*") if p.is_file() and "/.lake/" not in p.as_posix())
    out = []
    for f in files:
        if not f.is_file():
            continue
        rel = f.relative_to(root).as_posix()
        if any(rel == x or rel.startswith(x) for x in WORKFLOW_LEFT_OUT):
            continue
        try:
            out.append((rel, f.read_text(encoding="utf-8")))
        except UnicodeDecodeError:
            continue
    return out


def absent_named_workflows(root: Path = ROOT, exceptions=None) -> list:
    """(file :line, name) of every named workflow that is not a file of the tree and not an exception."""
    exceptions = WORKFLOW_EXCEPTIONS if exceptions is None else exceptions
    out = []
    for rel, text in workflow_prose_files(root):
        for i, ln in enumerate(text.split("\n"), 1):
            for name in _WORKFLOW.findall(ln):
                if (root / ".github" / "workflows" / name).is_file():
                    continue
                if any(f == rel and n == name for _i, f, n, _r in exceptions):
                    continue
                out.append((f"{rel}:{i}", name))
    return sorted(set(out))


def test_every_named_workflow_exists():
    """ONE test over the prose: a clean tree is a pass that ran, never a skip."""
    bad = absent_named_workflows()
    assert bad == [], ("named workflows that are not in this repository: "
                       + "; ".join(f"{w} [{n}]" for w, n in bad))


def test_control_the_workflow_check_names_an_absent_workflow(tmp_path):
    (tmp_path / ".github" / "workflows").mkdir(parents=True)
    (tmp_path / ".github" / "workflows" / "ci.yml").write_text("on: push\n", encoding="utf-8")
    (tmp_path / "README.md").write_text("See `.github/workflows/ci.yml`.\n", encoding="utf-8")
    (tmp_path / "examples" / "x").mkdir(parents=True)
    (tmp_path / "examples" / "x" / "README.md").write_text("one\nCI: `.github/workflows/absent.yml` builds it\n",
                                                           encoding="utf-8")
    (tmp_path / "CHANGELOG.md").write_text("- `.github/workflows/old.yml` was removed\n", encoding="utf-8")
    assert absent_named_workflows(tmp_path, []) == [("examples/x/README.md:2", "absent.yml")]


def test_superpowers_exclusion_states_its_reason():
    """bb's v-2: the folder's exclusion stands only with its reason in the repository, at the folder's head."""
    p = ROOT / "docs" / "superpowers" / "README.md"
    assert p.is_file(), "docs/superpowers/README.md is absent: the folder's exclusion has no stated reason"
    assert p.read_text(encoding="utf-8").split("\n")[2] == SUPERPOWERS_LINE, "its reason's line is not the record's"


# ---------------------------------------------------------------------------------------------- controls
def _tree(tmp_path, readme: str, folders: dict, docs: dict | None = None, workflows: dict | None = None) -> Path:
    root = tmp_path / "t"
    (root / "docs").mkdir(parents=True)
    (root / "README.md").write_text(readme, encoding="utf-8")
    for rel, text in (docs or {}).items():
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")
    for name, (tc, gen) in folders.items():
        d = root / "examples" / name / "lean"
        d.mkdir(parents=True)
        if tc is not None:
            (d / "lean-toolchain").write_text(tc + "\n", encoding="utf-8")
        (root / "examples" / name / "generate.py").write_text(gen, encoding="utf-8")
    wfd = root / ".github" / "workflows"
    wfd.mkdir(parents=True)
    for n, text in (workflows or {"ci.yml": "on: push\njobs:\n  test:\n    runs-on: x\n"}).items():
        (wfd / n).write_text(text, encoding="utf-8")
    (root / "src").mkdir()
    (root / "tests").mkdir()
    return root


OLD = "leanprover/lean4:v4.32.0"
GEN = "from telperion.emit_plant import PlantEmitter\n"


def test_control_a_planted_unbounded_claim_fails(tmp_path):
    root = _tree(tmp_path, "| `PlantEmitter` | x (`examples/plant/`, 12 theorems axiom-clean) |\n",
                 {"plant": (OLD, GEN)})
    got = claim_units(root)
    assert [w for w, *_ in got] == ["README.md:1"]
    assert phrase_for(OLD) not in got[0][2]


def test_control_a_bounded_claim_passes(tmp_path):
    root = _tree(tmp_path, f"| `PlantEmitter` | x (`examples/plant/`, 12 theorems axiom-clean {phrase_for(OLD)}) |\n",
                 {"plant": (OLD, GEN)})
    got = claim_units(root)
    assert len(got) == 1 and phrase_for(OLD) in got[0][2]


def test_control_an_example_at_or_above_the_floor_is_not_asked(tmp_path):
    root = _tree(tmp_path, "| `PlantEmitter` | x (`examples/plant/`, 12 theorems axiom-clean) |\n",
                 {"plant": ("leanprover/lean4:v4.35.0", GEN)})
    assert claim_units(root) == []


def test_control_records_exempt_a_folder(tmp_path, monkeypatch):
    root = _tree(tmp_path, "| x (`examples/plant/`, 12 theorems axiom-clean) |\n", {"plant": (OLD, GEN)})
    monkeypatch.setitem(RECORDS, "plant", ("a record", "leanprover/lean4:v4.35.0"))
    assert claim_units(root) == []
    monkeypatch.setitem(RECORDS, "plant", ("a record", OLD))
    with pytest.raises(AssertionError):
        test_bound_rule_records_name_a_toolchain_at_or_above_the_floor()


def test_control_a_new_folder_is_met_with_no_edit(tmp_path):
    root = _tree(tmp_path, "| `NewEmitter` | y, 3 theorems axiom-clean |\n",
                 {"plant": (OLD, GEN), "brand_new": (OLD, "from telperion.emit_new import NewEmitter\n")})
    assert [f for _w, f, *_ in claim_units(root)] == ["brand_new"]


def test_control_the_dogfood_link_reads_a_paragraph_in_the_emitters_section(tmp_path):
    body = "## PlantEmitter\n\nThe emitter.\n\nThe dogfood has 9 theorems, all `[propext, Quot.sound]`.\n"
    root = _tree(tmp_path, "# r\n", {"plant": (OLD, GEN)}, docs={"docs/A.md": body})
    assert [w for w, *_ in claim_units(root)] == ["docs/A.md:5"]
    other = "## Something else\n\nThe dogfood has 9 theorems, all `[propext, Quot.sound]`.\n"
    root2 = _tree(tmp_path / "b", "# r\n", {"plant": (OLD, GEN)}, docs={"docs/A.md": other})
    assert claim_units(root2) == []


def test_control_code_is_not_a_claim(tmp_path):
    root = _tree(tmp_path, "```\nPlantEmitter: 12 theorems axiom-clean\n```\n", {"plant": (OLD, GEN)})
    assert claim_units(root) == []


def test_control_the_phrase_carries_the_folders_own_version(tmp_path):
    root = _tree(tmp_path, f"| `PlantEmitter` | 12 theorems axiom-clean {phrase_for(OLD)} |\n",
                 {"plant": ("leanprover/lean4:v4.33.0", GEN)})
    (w, f, u, _s), = claim_units(root)
    assert phrase_for("leanprover/lean4:v4.33.0") not in u


def test_control_a_folder_with_no_toolchain_takes_the_strict_side(tmp_path):
    root = _tree(tmp_path, "| `PlantEmitter` | 12 theorems axiom-clean |\n", {"plant": (None, GEN)})
    got = claim_units(root)
    assert len(got) == 1 and phrase_for(example_folders(root)["plant"][0]) == STRICT


def test_control_job_rule_a_real_job_passes_a_planted_one_fails_a_plan_is_excepted(tmp_path):
    root = _tree(tmp_path, "Run by the job `test`.\nThe `plant-compiles` CI job builds it.\n", {},
                 docs={"docs/superpowers/plan.md": "Add a `later-compiles` job.\n"})
    assert defined_jobs(root) == {"test"}
    got = written_jobs(root)
    assert ("README.md:1", "test") in got and ("README.md:2", "plant-compiles") in got
    assert not any(w.startswith("docs/superpowers/") for w, _n in got)
    assert [n for _w, n in got if n not in defined_jobs(root)] == ["plant-compiles"]
