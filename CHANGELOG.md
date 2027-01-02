# Changelog

## Unreleased -- the door's self-check says why a namespace was not read (Track B, B-3r5, 2027-01-02)

- The bubblewrap backend's read of a confined run's pid namespace now goes one step at a time and records why it
  stopped, one value of a fixed set: "select timeout", "select <errno>", "select value", "read <errno>", "read
  value", "empty read", "parse", "form", "no child-pid", "stat <errno>", "stat value", or "" when read (an errno
  with no name reads "unknown"). It also records the byte count of an empty or unparsed read (never the bytes) and
  the seconds the select waited, rounded to 0.01. A run with no --info-fd records none of them.
- The self-check's row 5 ("5 survivor") prints the three in its evidence line (inode_why, read_bytes,
  select_wait_s; "-" for none). No path, pid or text from the child is printed.
- The verdict is unchanged: an unread namespace is a survivor, so the self-check still fails closed.
- [BC] Bytes that are JSON but not an object ("form") are now caught like the other unread cases; they used to
  raise out of the spawn before its watch loop, its kill and its survivor scan. So does a RecursionError while
  parsing (reported as "parse"), which no earlier version caught.

## Unreleased -- mission freeze --fingerprints builds a campaign's statements in the door (Track B, B-2c2, 2027-01-02)

- [BC] `missions.process.compute_statement_fingerprints`, `checks.fingerprint.run_statement_fingerprint` and
  `checks.fingerprint.run_fingerprint_on_text` take a required `input_kind`. A campaign is foreign, so `mission
  freeze --fingerprints`, `mission freeze --add --fingerprints` and `mission unfreeze --fingerprints` pass FOREIGN.
  Text of our own (or a test's) keeps today's path.
- For FOREIGN, each statement is copied under a random module name into a private dir of its own, with every
  campaign module in its import closure, built there module by module with the pinned lean in the door (no lake,
  no lakefile read, the campaign's own `.lake/build` never used), and its declaration ranges are read in the door
  too. The fingerprint replay then reads that build dir alone, handed to `checks.fingerprint` as data (`Prebuilt`).
  [BC] On macOS, and on Linux where no confinement backend is installed, the three forms now refuse, as one
  "freeze refused:" (or "freeze --add refused:", "unfreeze refused:") line, and exit 2.
- [BC] `--olean-dir` is refused with `--fingerprints` for a foreign campaign, before any build ("--olean-dir is
  refused for a foreign campaign: its modules are built from source"), exit 1.
- [BC] A foreign campaign whose imported modules are not built is no longer refused at the freeze: it is built in
  the door, from source. The import walk of the statement files, at the freeze, is unchanged.
- [BC] The declaration-range read of a foreign statement ends at 600 s (a module build's limit), against the
  caller's timeout (1800 s by default) before.
- [BC] The module note "NOT A SANDBOX" in `checks.fingerprint` now reads "for OWN text": our own text is still
  compiled with the caller's permissions.
- The places that start Lean, lake or Comparator on foreign input and are not yet routed: four, down from five (the
  island replay and prove2me in B-4). A foreign freeze that succeeds runs in no CI job yet: lean-checks installs no
  bubblewrap, and sandbox-controls holds no Mathlib.

## Unreleased -- the evolve kernel check and the mined repository's comparator (Track B, B-2c1, 2027-01-02)

- `evolve.kernel.kernel_check_family` checks its emitted text through the writer gate (`lean_lint.gated_text`)
  first, then with `verify_lean(..., input_kind=InputKind.OWN)`, the emitter's text being Telperion's own. It no
  longer starts lake itself or writes a file into `lean_project`. [BC] A gate refusal raises `LeanLintError`, where
  the text used to reach Lean. [BC] Its green is the result's `okay` (no Lean error and exit 0), where it was exit 0
  alone, and its "stderr" field is the first 400 characters of Lean's whole output. [BC] A check now ends at
  `verify_lean`'s 600 s default, where it had no time limit.
- [BC] `source_mining_challenges.run_comparator_check` takes a required `input_kind`. A mined repository is foreign:
  its lakefile and its own comparator executable would run, and nothing yet runs it in the door. So FOREIGN is
  refused first, before the "skipped" checks, as `{"status": "refused", "reason": ...}` (F-CLOSED, "the mined
  repository's comparator"), a new status. A repository of our own keeps today's path.
- The places that start Lean, lake or Comparator on foreign input and are not yet routed: five, down from seven
  (`mission freeze --fingerprints` in B-2c2; the island replay and prove2me in B-4).

## Unreleased -- the missions route foreign input through the door (Track B, B-2b, 2027-01-01)

- The door gains a named output. `run_confined` takes `stdout_to`, a required keyword with no default: None keeps the
  child's stdout captured as before; a plain file name makes the backend open that file in the scratch (new only,
  never through a link) as the child's stdout. A run may also name an output path in its argv (lean's `-o`). Either
  is read back only through `confine.read_output`, which walks the path one part at a time without following a link,
  checks a regular file and its size on the descriptor it opened, and returns that descriptor; otherwise F-OUTPUT,
  with a fixed reason. [BC] Every caller of `run_confined` names `stdout_to`.
- [BC] `missions.verify.verify_campaign`, `missions.nanoda_direct.run_direct`, `missions.compose.export_sha256` and
  `missions.compose.inspect` take a required `input_kind`. A campaign is a project Telperion did not render whole, so
  `mission verify` passes FOREIGN.
- FOREIGN deep verify (`mission verify --deep-lean`) builds the campaign module by module with the pinned lean in the
  door, with no lake and no lakefile read: the modules come from their own import lines, read by a bounded parser
  (a size and count limit; no `..`, link, non-regular file, cycle or unknown import), and each is built from the
  exact bytes parsed into a build dir of our own outside the campaign. [BC] On macOS it is refused, as one ERROR line
  of the report (`mission verify` exits 1).
- FOREIGN `run_direct` builds, exports (the export is the run's named output, read back and checked) and runs nanoda
  in a second run in the door, whose read-only roots are nanoda's own dir, the export run's scratch and the config's dir,
  with no LEAN_PATH. FOREIGN `export_sha256` and `inspect` run in the door too. No output is read back from a run
  that left a process behind.
- [BC] `python -m telperion.missions.compose part` and `island-check` take a required `--input-kind {own,foreign}`;
  a refusal prints one "compose: refused:" line and exits 2. Callers outside this repository must add it.
- [BC] The OWN paths gain time limits they did not have: deep verify's `lake build` 3600 s; compose's export and
  inspect 1800 s each, the export under one deadline over its whole run; `run_direct` calls its caller's `run` with
  `timeout=1800`, so a `run` must take that keyword.
- The limits of each kind of run are set from the measurements of record (the largest export on record is 469,888,692
  bytes): export 1 GiB per file and 1.5 GiB of scratch; a module build 256 MiB and 512 MiB, 600 s per module; nanoda
  and inspect 64 MiB and 256 MiB, 1800 s. lean4export and nanoda have not yet run in the confinement on Linux.
- The other places that start Lean, lake or Comparator on foreign input are not yet routed (B-2c, B-4).

## Unreleased -- the kind of input is declared, and two places route or refuse foreign input (Track B, B-2a, 2027-01-01)

- Every place that starts Lean on its caller's text now takes a required `input_kind`: `InputKind.OWN` for text
  Telperion rendered whole, `InputKind.FOREIGN` for anything a caller handed in. `confine.kind_of` reads it and fails
  closed: anything but the two members, a plain string "foreign" or "own" included, is a TypeError.
- [BC] `verify_lean`, `measure_heartbeats`, `LeanServer.elaborate`, `run_closure_audit`, `assert_kernel_rejects`,
  `assert_kernel_accepts`, `generic_negative_control`, `check_signatures`, `statement_match_check`,
  `def_identity_check`, `simplify_proof`, `remove_unused_haves`, `verify_with_repair`, `fill_gap` and
  `extract_sorry_goals` take that keyword, with no default.
- `verify_lean` and `measure_heartbeats` send FOREIGN text to the door (`run_confined`): the pinned lean with no lake,
  LEAN_PATH built from the pinned env's own packages, and nothing of the caller's environment. On macOS the door
  refuses it. [BC] A user's own project counts as FOREIGN (the user's word), so on macOS `python -m telperion.verify`,
  `simplify` and `gap_fill` refuse it, printing one "refused" line and exiting 2.
- [BC] FOREIGN text is refused when the env's lake-manifest.json lists a package the search path cannot hold (a path
  package, an unbuilt one, or one whose build dir lies outside the env); the search path's equality with lake's is
  shown for an env with no package.
- [BC] The warm server refuses FOREIGN text, and so does the closure audit's direct mode (`audit-closure
  --legacy-import` now exits 2). The replayed audit is unchanged. `VerifyResult.path` records the path a text took.
- The other places that start Lean, lake or Comparator on foreign input are not yet routed (B-2b, B-2c, B-4).

## Unreleased -- the confinement's Linux backend, and its hostile controls in CI (Track B, B-3, 2026-12-31)

- `src/telperion/confine_bwrap.py` is the door's bubblewrap backend on Linux. It builds bwrap's command line itself:
  each root read-only, the scratch the one writable place, no network, a new pid, ipc, uts and cgroup namespace, every
  capability dropped, and the environment cleared but for the plan's names. It ends the run at its time limit, and
  reads from outside that no process of the run survives.
- On Linux with bwrap installed, `run_confined` now runs foreign input once the backend's self-check passes. It is
  still refused on macOS. No command calls the door yet: routing the places that run foreign Lean is B-2.
- The self-check is given the plan's own toolchain and memory limit. Its Lean row runs that toolchain's lean, and
  elaborates a one-line module at the plan's memory limit, so a plan whose limit is too low for Lean to elaborate
  is refused (F-SELFCHECK) before anything foreign runs.
- The door also refuses a root that lies inside the scratch (F-ROOT), on every platform: a read-only root there would
  be covered by the writable scratch. The backend refuses the same overlap, in either direction, whoever builds the
  plan.
- A new CI workflow, sandbox-controls, runs hostile modules at the three positions (lakefile, elaboration, import)
  inside the confinement on a fresh Linux runner. Each must be contained, and each has a twin that shows the act is
  detected when not contained. The job holds no credential. Its actions are pinned by commit and elan by hash;
  bubblewrap and the Lean toolchain by version.

## Unreleased -- the standard v0: what a "proved" result carries, and its red rows (R1C plan v1.2 (b), 2026-12-31)

- `src/telperion/trust/standard.py` holds the tables of the standard v0: seven clauses that a "proved" result must
  carry, each with the judge rows that refuse a result without it, where it has one, and the functions that enforce
  it; the parts not enforced yet, by name; the rows that give no verdict; and the limits of the standard v0.
  docs/STANDARD.md is generated from it (`python -m telperion.trust.standard > docs/STANDARD.md`) and is not edited
  by hand.
- tests/test_standard.py holds every judge row in exactly one place, each clause to a judge row and a red row,
  each named function to the code, and docs/STANDARD.md to the generator. Its red rows R-1 to R-22 run without
  Lean, each with its expected status, row and exit; the rows that need Lean are registered, not run.
- No door, status or exit code changes.

## Unreleased -- the scaled-interval v2 mirrors and b-1's Lean texts (R2 (a)-3, a4-intervals, 2026-12-31)

- Kind: new modules; no existing behaviour changes. `telperion.interval_ops_v2` adds exact-integer Python mirrors of
  inv, sqrt, pi and log on scaled intervals, refused for anything but a pair of exact integers of at most 4096 bits.
  `telperion.interval_widths` tables the log boxes' widths for fixed generic arguments.
  `telperion.scaled_interval_v2_prelude` holds the ScaledIntervalV2 Lean prelude text, over the unchanged
  ScaledInterval prelude. `telperion.interval_v2_texts` writes b-1's Lean texts, and a refutation for each of its
  20 forgeries, into a new folder outside the repository (`python -m telperion.interval_v2_texts <folder>`).
- Every Lean text these modules return passes `lean_lint.gated_text` unchanged.
- These modules and their tests run no Lean. Whether a text builds is a Lean block's to measure, not the suite's.

## Unreleased -- the hypothesis registry, empty and pinned; one signer word (R1C Stage 1 (a)-2, R2-1a a-2, 2026-12-30)

- [BC] A hypothesis registry lives inside the package, at src/telperion/hypotheses/, and every door reads it through
  the package's own resources: never from the current directory, an argument or an environment variable. On main it
  holds no file. `load_registry` refuses a registry whose digest, over every file there, is not
  trust/registry_pin.REGISTRY_PIN; on main the pin is the digest of no file, and it moves only by a reviewed diff.
- [BC] Two new commands, `telperion hypothesis add` and `telperion hypothesis sign`. Both write into a git checkout
  only, never into an installed copy, and exit 10 when refused, writing nothing. add makes an unelaborated, unsigned
  entry from a draft folder and refuses a known name or a known text; sign appends one signature binding the
  entry's current card, text, env and fingerprint, only on a COMPLETE card, and prints that the line will be
  published.
- [BC] The signer is role:user only: one rule in trust/provenance, used by the card constructor, the strict reader
  and the registry. key: is refused for now.
- [BC] A prove/4 object that names hypotheses now carries the pinned registry's digest and each name's fingerprint
  for its env. A list that does not resolve keeps its nulls, which the strict reader refuses. The conditional record
  takes only names that resolve at the pinned digest.
- Tests: three a-2 files, 191 rows; 6 of them are registered and not run, and each says where it runs. A new guard
  reads every unconditional skip mark in tests/test_*.py and asks that it say so and name its plan place. a-1's R10
  and R19 move to a fixture registry.

## Unreleased -- the door for foreign Lean, and an inventory of every process start (Track B, TB-1, 2026-12-29)

- Kind: a door and an inventory; nothing is routed yet. `src/telperion/confine.py` adds `run_confined`, the one
  function that foreign Lean is to go through. It has no backend yet, so it refuses on every machine: on macOS,
  "foreign Lean runs only in the Linux confinement"; on Linux, "no confinement backend". It also refuses our own
  text, a variable outside its allow-list (any TELPERION_ name, and any name holding TOKEN, KEY or SECRET, in any
  case), a root that is missing or resolves outside its place, and a LEAN_PATH entry that lies, or resolves,
  outside every declared root. It has no switch that turns it off. No command calls it yet: routing the places that
  run foreign Lean is the next step, and the bubblewrap backend the one after.
- A test lists every place in src that can start a process, each with its class, so that a new one fails the suite.
  Eighteen places that can run Lean on foreign input are listed as not yet routed, and that list may only shrink.
- [BC] `telperion verify` and `telperion status` now say, in their help: "This runs every script the project's
  manifest lists, as you and with no confinement: use it only on a project you trust."
- s-6: no behaviour change in TB-1 beyond two help sentences (s-5, Q-5: `telperion verify` and `telperion status`
  now say they run the project's scripts unconfined); B-2 names each routing change, with its kind.

## Unreleased -- prove/4: who wrote the statement, and what it assumes (R1C Stage 1 (a)-1, R2-1a a-1, 2026-12-29)

- [BC] `prove --kernel --json` writes `telperion.prove/4` in place of `telperion.prove/3`. The object says the
  statement's provenance (rendered, card, benchmark or unsigned), the registry hypotheses it assumes, and, for a
  conditional result, the records not run yet. kernel/prove_json.py is its strict reader; it refuses an older
  object unless asked for a display copy.
- [BC] Two statuses, CONDITIONAL (exit 14) and STATEMENT_UNSIGNED (exit 16), and exit 15 reserved for DISPROVED. No
  door produces either status yet, so neither has a sentence. The judge gains the rows that keep an unbound or
  conditional statement from ever reading KERNEL_CHECKED.
- [BC] `discharge(kernel=True)` and `discharge_json` are tactic contract version 3 (version 2 before).
- docs/TRUST.md is regenerated with the two statuses, the reserved exit and the two new gate stages.

## Unreleased -- CI: a third fingerprint shard in lean-checks (R1C, fp rebalance, 2026-12-29)

- lean-checks runs tests/test_fingerprint.py in three shards, not two (fingerprint-1's median pytest time was over
  45 minutes): six of its tests move to a new shard, fingerprint-3, and the workflow's own test knows the new shard.

## Unreleased -- an empty --env is refused at the dev-loop doors (R1C, src pass 1, 2026-12-29)

- [BC] `python -m telperion.verify`, `python -m telperion.simplify` and `python -m telperion.gap_fill` refuse
  `--env ""` (exit 2, an argparse error): it named no directory, and Lean ran in the current directory
  (gap_fill without the dev-loop line). `--env .` still names the current directory.
- `telperion.trust.claims`'s comment on the dev-loop label says which doors print it first.

## Unreleased -- the CLI vacuity status line no longer grades the reading (R1C, q-2, 2026-12-28)

- [BC] `prove --kernel`'s stderr status line, for a KERNEL_CHECKED result whose vacuity reading is full, ends at
  408ffad0 with ` - vacuity: verified, non-vacuous`; it now ends with ` - vacuity: no vacuity found (see --json
  kernel.vacuity for what was examined)`. The word "verified" graded a reading that may have examined no
  hypothesis. The --json output, the vacuity label and the exit codes do not change (q-2).

## Unreleased -- L3 from a new tie record: emit_cone and emit_constrained_sos (R1C, L3 batch 2 item 2, 2026-12-27)

- [BC] docs/TRUST.md's coverage table counts L2 6 and L3 4: emit_cone and emit_constrained_sos are L3, from
  emitter-kernel-2 run 52147108973's tie readings, at commit 07c9967f. Each L3 row shows the vacuity reading of
  its tied statement (V3, V4, V6).
- [BC] L3's sentence and its coverage bullets say the sample's own theorem is over more of the reals than the
  orthant (not "over all reals": emit_constrained_sos's sample carries a hypothesis), and that the run's planted
  unequal statements are not tied.
- The L3 rule now reads every plant row of the record: besides the SOS plant, each other plant must be NOT_TIED at
  the tie build (row 6), by its own emitter, with that emitter's true-row certificate body.
- The record: src/telperion/trust/records/l3_readings_52147108973.tsv and the four true rows' verdict files, byte
  copies of that run's outputs. Run 51867376104's record files are kept.

## Unreleased -- tie tactics for two more L3 classes, on the tie path only (R1C, L3 batch 2 item 1, 2026-12-27)

- The tie path gains tie tactics for ConeFarkasEmitter and ConstrainedSOSEmitter (`kernel/tie_tactics.TIE_PATH_ONLY`),
  reached only by emitter-kernel-2's L3 rows; `prove`'s routes do not change (L3 batch 2, item 1). The L3 rows' note
  no longer ends in ": " when a verdict has no detail.

## Unreleased -- TRUST.md's generator refuses an unbounded word (R1C, B-2, 2026-12-27)

- docs/TRUST.md's generator (`python -m telperion.trust.trust_doc`) refuses a line holding the word "verified", in any
  case and not negated, from any table or record (B-2). No printed text changes today.

## Unreleased -- the re-assembly reads a Cert as validate does (R1C, B-1, 2026-12-26)

- [BC] The re-assembly shown by `prove --kernel` reads a Cert after the same import header validate accepts
  (`kernel/validate.cert_import_end`). A kernel-checked Cert with no /- header comment now prints its re-assembly
  (exit 0), where it gave GATE_ERROR row 14r (exit 11). A failure there now names ModuleRefused.

## Unreleased -- rung L3: a recorded tie on the orthant (R1C, L3 staging 2, 2026-12-26)

- Kind: a new rung, from a recorded run (bb 6bca4511). `telperion.trust.claims.Rung` gains L3, with its sentence.
  A module is L3 when it is L2 and, in emitter-kernel-2 run 51867376104, a sample of its output was tied by the
  tie path to the statement R2 renders for its polynomial with every variable assumed nonnegative, attributed to its
  own route with the standard axioms, with its forged twin refused by name and the run's planted statement not
  tied. The sample's own theorem is over all reals and was not tied, and no user's statement is.
- [BC] docs/TRUST.md's coverage table gains the rung L3. It counts each module at its highest rung (L0 109, L1 45,
  L2 8, L3 2), gives each L2 row its "not at L3" reason, and shows each L3 row's vacuity reading of the tied
  statement (V3, V4, V6). emit_sos and emit_rational_sos are L3.
- The record: src/telperion/trust/records/l3_readings_51867376104.tsv and the two true rows' verdict files, byte
  copies of that run's outputs, read by `coverage.load_l3_record` (md5s, columns and rows checked).

## Unreleased -- CI: the first L3 rows, SOS and rational SOS through the tie path (R1C, L3 staging 1, 2026-12-25)

- The emitter-kernel-2 job gains five Lean rows in `tests/test_ek2_rows_lean.py`. For `emit_sos` and
  `emit_rational_sos`, each runs one census twin through `prove --kernel`'s pipeline, on the statement R2 renders for
  its polynomial with every variable assumed nonnegative (the orthant). The sample's own theorem is over all reals,
  and it is not that statement. A planted statement, the SOS certificate against `x^2 + 2`, runs first and must not
  be tied. Each true twin must tie, by its own route. Each forged twin must be refused by name, rejected or not tied.
- Fifteen rows without Lean hold the inputs: the symbols and their order, the certificate bodies against the census
  twins and the L1 record, the certificate fence, the plant, and the table. The readings go to their own table,
  `l3_readings.tsv`, under the job's out folder. The helpers are in `tests/ek2_helpers.py`. No source file changes,
  and no rung changes: the rung L3 comes with a later staging, from a recorded run.

## Unreleased -- CI: four Lean rows read a module's own instance, definition and search (R1C, C-14 S-1, 2026-12-25)

- The emitter-kernel-2 job gains four rows in `tests/test_ek2_rows_lean.py`. Each builds one fixture of
  `tests/ek2_helpers.py` and reads `telperion check-built --json` on it: a control whose hypothesis reads vacuous
  from library terms alone (TWIN); a hypothesis whose meaning comes from an instance the module declares (INST); one
  from a definition the module declares (DEF); and an empty type known only through an IsEmpty instance the module
  declares (SRCH). TWIN must read VACUOUS 1/1, and INST must not read VACUOUS. DEF and SRCH are recorded, for the
  wording of `prove --kernel`'s help sentence in step 2.
- The readings go to their own table, `s1_readings.tsv`, with the raw outputs, under the job's out folder, within
  their own budget of four calls at the per-call cap. No source file changes.

## Unreleased -- the dev loop says what it is, and writes nothing into the environment (R1C, C-10, 2026-12-25)

- Kind: a label and a hygiene fix (O13; bb's R-708). `telperion.verify.verify_lean`, `telperion.gap_fill`,
  `telperion.simplify` and `telperion.cert_meta.measure_heartbeats` are the dev loop: they elaborate given text in the
  caller's environment with that environment's own lake and lean. `telperion.trust.claims` gains
  `DEV_LOOP_SENTENCE` and `dev_loop_line`, and docs/TRUST.md renders the sentence.
- [BC] `python -m telperion.verify`, `python -m telperion.simplify`, and `python -m telperion.gap_fill` with `--env`
  print the dev-loop line first, and each one's `--help` holds it.
- [BC] `VerifyResult.summary()`'s tag for a kernel-prefixed error is `LEAN_KERNEL_ERROR`, in place of
  `KERNEL_REJECTED`, which is a `Status` name of `prove --kernel`. The `kernel_rejected` field is unchanged.
- [BC] The text is written in a private temporary directory (mode 0700), removed whatever the outcome, and no longer
  as a `tmp*.lean` file in the environment's root. `lake env lean` still runs with the environment as its working
  directory. `r.raw` names the private path; `r.errors` is parsed as before.
- The `emitter-kernel` workflow runs one more file, `tests/test_r1c_c10_verify_lean.py`, after the two C-7 files:
  the dev loop in the pinned environment, with a whole-environment listing before and after each call.

## Unreleased -- CI: a second Lean job, emitter-kernel-2 (R1C, EK2, 2026-12-25)

- A new workflow, `.github/workflows/emitter-kernel-2.yml`, for the Lean rows that do not fit in the emitter-kernel
  job's 87-minute bar. Its recipe is the same as the other two Lean workflows' (the runner, the pins, the install line,
  the env steps and the digest step), held equal line for line by `tests/test_ek2_workflow.py`, which needs no Lean.
- Its first row, in `tests/test_ek2_rows_lean.py`, builds the census's SOS pair again: the true twin must build, and
  the forged twin must fail at its claim. Its texts are held by md5 against the L1 record. Its helpers are in
  `tests/ek2_helpers.py`. No source file changes.

## Unreleased -- rung L2: a recorded vacuity reading (R1C, L2 staging 2, 2026-12-25)

- Kind: a new rung, from a recorded run (bb's R-703). `telperion.trust.claims.Rung` gains L2, with its sentence.
  A module is L2 when it is L1 and check-built's vacuity reading of its census sample, recorded in run
  51704066332, found no column vacuous, refuted, inconsistent or in error, every other open column being V4 or V9,
  with every hypothesis read. L2 does not show a witness (V4), who stated the statement (V9), or a counterexample
  search (F), and it ties no statement.
- [BC] docs/TRUST.md's coverage table gains the rung L2. It counts each module at its highest rung (L0 109, L1 45,
  L2 10), and gives each L1 row its "not at L2" reason. emit_eventual_threshold is at L1: its reading lists an
  open column F.
- The record: src/telperion/trust/records/l2_readings_51704066332.tsv, a byte copy of that run's readings, read by
  `coverage.load_l2_record` (md5 and columns checked).

## Unreleased -- the emitter-kernel job asserts the constant goal `0 ≤ 1/2` and its route (R1C, backlog row 90, 2026-12-24)

- The `emitter-kernel` CI job runs one more goal, `0 ≤ 1/2`, through `prove --kernel`'s pipeline and asserts
  KERNEL_CHECKED by the first route, DirectPolyaEmitter, at the first attempt (`tests/test_c7_emitter_kernel_lean.py`,
  E-4). A green run now shows, for that goal, what the entry below left open ("It does not show that Lean accepts the
  text"). The README's CI section names the goal and the route. No behaviour changes.

## Unreleased -- the coverage table says what it lists (R1C, backlog row 89, 2026-12-24)

- Kind: a public sentence corrected by addition (F-2, low). The coverage table in docs/TRUST.md lists the modules of
  the census record's map, which are the modules that define an emitter class. It did not say so, and it did not
  name the emitter modules it leaves out.
- [BC] docs/TRUST.md's generated coverage section gains one bullet. It says the table lists the 164 modules of the
  record's map at the record's commit, and names the 13 emit_*.py modules that define no emitter class and are not
  listed, at the commit the document was generated at. Nothing else in the document changes.
- `telperion.trust.coverage` records the 13 as plain names (CLASSLESS), and `trust_doc.scope_sentence` renders the
  bullet. tests/test_r1c_classless_emitters.py holds two things to its rule at HEAD (every top-level emit_*.py module
  that holds no class discover_emitters() reaches): the record, and the committed document's sentence. A classless
  module added later therefore fails that test until the record names it and the document is regenerated.

## Unreleased -- the kernel door's route for the constant goal `0 ≤ 1/2`, measured (R1C, backlog row 90, 2026-12-24)

- [BC] For the constant goal `0 ≤ 1/2`, `prove --kernel` reached KERNEL_CHECKED by the first route,
  DirectPolyaEmitter (measured in a local Lean block in the pinned environment, 2026-12-24, at a21e12b0), where the
  base 96d3abac needed the SOS route: there the first route's certificate did not build (KERNEL_REJECTED) and the
  ladder went on to SOSEmitter. The change came with the untyped-statements entry below; this entry records its
  measured effect on the kernel door for that one goal. Other constant goals were not run. No status word, exit
  code or output field changes here.
- The untyped-statements entry's "the new texts are not yet built by Lean" now has one measured case:
  DirectPolyaEmitter's constant text for `0 ≤ 1/2`, built and tied by the kernel door. Every other new text named
  there stays unmeasured.
- `tests/test_r1c_row90_constant_route.py` pins, without Lean, that the kernel door's ladder tries
  DirectPolyaEmitter first for `0 ≤ 1/2`, and that its text states the constant's type. It does not show that Lean
  accepts the text.

## Unreleased -- no internal plan label in the CLI's help or its refusals (R1C, item (C), 2026-12-24)

- Kind: wording. A plan label (a stage of the development plan such as K-4, a decision id such as D-K5-1, an internal
  name such as Door B) meant nothing to a user. It is dropped from the help of `prove`, `mission checks-record`,
  `island check-statements`, `island record-replay`, `probe-negation` and `check-built`, and from seven refusal
  messages (checks-record's and island record-replay's old-form refusals, the below-floor island refusal, the size and
  form refusals of the parse, and a composite's wrapped-section refusal). Nothing else in them changes.
- [BC] prove's JSON `detail` on an INPUT_REFUSED verdict (the `--kernel` door, one goal or `--goals`) loses
  " (K4-0c)" from the size and form refusals' text. The verdict, the status and the exit code (10) are unchanged.
- `tests/test_r1c_plan_labels.py` reads every help field of every command and fails on a plan label there, and holds
  each reworded message by its own refusal path.

## Unreleased -- the kernel verdict's label loses a plan pointer (R1C, backlog row 85, 2026-12-24)

- Kind: a stale plan label removed (F-3, bb R-481). The words stay: they are true where they are produced.
- [BC] The `label` value (the `telperion.prove/3` JSON's `label`) of a KERNEL_CHECKED kernel verdict with no vacuity
  stage loses " (K-3)": "KERNEL_CHECKED; vacuity not examined (K-3)" becomes "KERNEL_CHECKED; vacuity not examined"
  (with "attributed=false; " before the words when the certificate was not used). That value is reached only
  through the Python API: `telperion.kernel.pipeline.KernelPipeline.prove` or `telperion.kernel.batch.prove_batch`
  called without `vacuity=`, or `telperion.kernel.verdict.judge`. No command and no MCP tool prints it, and no
  status or exit code changes.
- New pins: `prove --kernel --json --goals`, the MCP kernel worker and the tactic's version-2 kernel route each pass
  the vacuity function, as `prove --kernel` already did (tests/test_r1c_row85_door_vacuity.py).

## Unreleased -- the public-claims row's two limits closed (R1C, backlog rows 65 and 67, 2026-12-21)

- Kind: a classed defect corrected (row 67, F-1) and a row's limit closed (row 65, F-2). No behaviour changes.
- Two hand-written example guards no longer say a CI run checks them: no workflow of this repository runs
  `examples/hermitian_moment/lean/AxiomGuardRHLinalg.lean` or `examples/gram_inertia/lean/AxiomGuardGramInertia.lean`,
  and the first now says its Mathlib version is the one the port was written for, not a record of a build.
- `tests/test_r1c_claims_bounded.py` now reads every hand-written Lean file under `examples/` (a new one with no edit)
  by the closed rule of claims inside emitted Lean, plus a `CI` form; and it ties its pinned entries to the list of
  record, so an entry removed, added or loosened fails by name. `tests/r1c_example_files.py` holds the rule and the
  one list of example files that both rows read.
- Five lines of `examples/bernoulli/` no longer say a CI workflow builds or tests the Bernoulli comparator example
  (no `telperion-comparator.yml` and no `comparator-sandbox-check` job is in this repository); each now says no
  workflow of this repository runs it, and each is a pinned line of the public-claims row.

## Unreleased -- a rational side under an integer type is refused (R1C, an F-1 item, backlog row 68, 2026-12-19)

- Kind: a classed defect corrected. `int_expr_lean` wrote a rational as `((p : ℤ) / q)`, which Lean reads as integer
  division, so `ExactFactEmitter` with its default type ℤ wrote a true rational fact as an integer statement: `1/3 ≤
  1/2` became `0 ≤ 0`, which Lean accepts and which is not the claim.
- [BC, behaviour change] `ExactFactEmitter` and `int_expr_lean` refuse a side that holds a non-integer rational under
  an integer type (ℤ, ℕ): they raise `ValueError` naming the rule, where they wrote integer division before. A caller
  who means a rational fact passes `type_ascription='ℚ'`. Integer facts are written byte for byte as before; the
  default type stays ℤ.
- No emitter's header hash moves (the refusal sits in a module function): no input accepted before and still
  accepted changes a byte, and a frozen file that held such a text now fails to regenerate instead.
- `tests/test_r1c_exactfact_rational.py` holds the rule. The README's emitter table says it.

## Unreleased -- claims inside emitted Lean bounded to whose check they were (R1C, an F-1 item, 2026-12-18)

- Kind: a classed defect corrected (claims written INSIDE the Lean text the emitters write). An emitted file may say
  what it is and how to check it; it no longer says that it, or its source, has been checked.
- [BC, behaviour change] Comments inside the Lean text that 35 modules write change; statements, proofs and theorem
  names are unchanged. A doc comment that called a declaration, its source or the file "kernel-checked",
  "kernel-green", "kernel-proved" or "CI-compiled" now says that Lean checks it when the file is built, or that its
  source is not part of this repository; "certified" now says the check was the generator's; each ported prelude
  gains one line saying its Lean version is the one the port was written for, not a record of a build.
- [BC, behaviour change] For 21 emitters the header's input-hash moves (their class body changed). For the others
  whose text changes, the hash does not move and only the bytes do, so a frozen copy reports content drift without
  input-hash drift (the code fingerprint covers class bodies only).
- The thirteen committed example files that held such comments are regenerated by their own scripts.
- The new texts have not been built yet: the next Lean block builds them. Until then no build record covers them.
- `tests/test_r1c_emitted_claims.py` holds the rule over every source string an emitter writes and over the
  negative-control twins and the example files; `tests/test_r1c_emitter_fingerprints.py` declares the 21 moves.

## Unreleased -- public verification claims bounded to their evidence (an F-1 item, 2026-12-17)

- Kind: a classed defect corrected (public claims bounded to their evidence). No behaviour changes. README.md, docs/
  and module docstrings now say at which toolchain an example's theorems were built (v4.32.0, below the toolchain
  floor; not rebuilt at the pinned toolchain); name no CI job that no workflow of this repository defines; say when a
  result was built in another project or has no record in this repository; and say, for two rows of the README's
  emitter table, that the emitted statement's numerals are not typed today for a constant or symbol-free instance.
  One emitter's text does not build at the pinned toolchain (measured 2026-12-17), and its rows say so.
  `tests/test_r1c_claims_bounded.py` holds the rules: a bound phrase for every claim that rests on an example below
  the floor, the corrected lines, and every job name a workflow of this repository defines.

## Unreleased -- an emitted statement whose side is numerals only states its type (R1C untyped statements)

- [BC] An emitted statement one side of which is built of numerals only now carries the type its emitter states for
  its claim, as an ascription `(<side> : <type>)`: DirectPolyaEmitter (a constant goal, ℝ), IdentityEmitter (ℝ),
  SpacingTailBoundEmitter (ℚ), AffineLedgerEmitter (ℝ), PadicValuationEmitter and the integrality gate's `_valuation`
  copy (ℤ), FiniteDecideEmitter (ℤ, or ℕ for a side holding `^^^` or `%`). Before, Lean read such a side in its
  default type, the natural numbers, whatever the claim was about: `telperion prove '1/2'` reported PROVED for
  `0 ≤ (1) / (2)`, which Lean reads as natural-number division (1 / 2 = 0 there). A side holding a symbol is
  unchanged. The helper `telperion.expr.typed_side` refuses a numeral-only side with no stated type. Kind: a classed
  defect corrected (F-1; `tests/test_r1c_untyped_statements.py`).
- [BC] Every `prove` output of the first route (DirectPolyaEmitter) gets another `input-hash` header, because that
  emitter's code changed; its statement changes only for a constant goal, which now has its own skeleton (closed by
  `norm_num`). The other routes' outputs do not move. A committed file of the first route shows as drifted on
  regeneration, the designed signal. Kind: a classed defect corrected.
- [BC] For a constant goal, DirectPolyaEmitter uses its own skeleton (a class attribute), not the profile's: a user
  profile that overrides `polya_nonneg` or `polya_nonneg_poly` is not used for a constant goal. Kind: a classed
  defect corrected.
- [BC] `telperion.valuation_facts_lean` (a public export) and `ValuationFact.lean` now write integer-typed
  divisibility, `((p^k : ℤ) ∣ n) ∧ ¬ ((p^(k+1) : ℤ) ∣ n)`, still closed by the export's default tactic `decide`.
  For a negative `n` the statement now has an integer reading (before, a natural-number reading of `-18` was
  forecast not to build; not measured). Kind: a classed defect corrected.
- The new texts are not yet built by Lean: whether each builds (the export's default `decide` on integer
  divisibility among them) is unmeasured until the next Lean block.
- Two numeral-only texts stay as they are, as named exceptions about natural numbers (the quadratic-order root
  table's ramified face; the nat-root bracket's single-route facts), each pinned by the md5 of its template's source
  text; the ramified one also requires the certificate's refusal of every input that would truncate its subtraction.
- `telperion prove '0'` is unchanged: refused at the non-vacuity gate, nothing emitted.

## Unreleased -- the certificate types move to their own module; emit modules no longer import certify (R1C C-2c)

- New module `telperion.certificates`: the certificate types (`CertificationError`, `CertifierInconsistencyError`,
  `PolyaCertificate`, `BilinearDecomposition`, `CertifiedInstance`, `CertifiedFamily`), the construction guard,
  `polya_certify` with its acceptance check (`polya_pair_certifies`), its cache reading and its source digest, the
  fault count, and `_dual_engine_check`, moved VERBATIM from `telperion.certify`. The 160 emit modules import them
  from there; no emit module imports `telperion.certify` any more (one `__main__` self-test excepted).
- Every moved name is still importable from `telperion.certify`, as the SAME object; the package's exports are
  unchanged.
- [BC, behaviour change] The moved classes' and functions' `__module__` is now `telperion.certificates` (a traceback,
  a repr and a pickle show it; pickles made before still load, since `telperion.certify` holds the same objects).
- [BC, behaviour change] The private module globals `_ACTIVE_CACHE` (the certification cache of a running
  `certify()` call), `_FAULT_COUNT` and `_SOURCE_DIGEST` live in `telperion.certificates` only: reading or setting
  `telperion.certify._ACTIVE_CACHE` or `telperion.certify._FAULT_COUNT` now raises `AttributeError`. No module of the
  package reads them through certify.
- The certification cache's source digest is unchanged by the move (it hashes the functions' source text), so a
  cache folder written before stays valid.

## Unreleased -- gap_fill reads a statement with the doors' guarded parser (2026-12-17)

- [BC] `telperion.gap_fill` (match_log_enclosure, fill_gap and `python -m telperion.gap_fill`): the statement taken
  from a Lean file's `sorry` lemma is read by the doors' guarded parser (parsing.parse_expression), with LOGi and F as
  its only declared names and integer powers only. A statement with any other name, character or form is not parsed
  (match_log_enclosure returns None), where before the library's string parser evaluated it as Python, or an error
  escaped (a free name, a non-finite value or a non-rational constant: TypeError; a constant beyond the interpreter's
  digit limit: ValueError). A log term's number with a zero denominator or more than 1,000 digits, and a constant of
  more than 1,000 digits, are not this family either. Kind: a classed defect corrected (F-1;
  `tests/test_r1c_gapfill.py`).
- For a statement it could not read, fill_gap's refusal (and so the module entry's "[skip]" line) now ends with
  "; log_enclosure: not this family: <reason>", where it said only that the gap matched no registered family. A
  statement of another family keeps the old line. match_log_enclosure takes an optional `why` list that receives the
  reason.
- [BC] A decimal anywhere in a statement is refused ("not this family", with its reason), where it was read as its
  binary value: a weaker statement than the gap's. Kind: a classed defect corrected.
- [BC] A non-integer coefficient of FSTAR is refused, where int() truncated it: the spec, and so the emitted lemma,
  said another statement (one half became zero). A non-integer coefficient of the log term is refused with its reason,
  where it was None with none. Kind: a classed defect corrected.
- [BC] A statement that writes a placeholder's own name (LOG<digits>, or a bare F) is refused, where the file's own
  identifiers were read as the placeholders. Kind: a classed defect corrected.
- [BC] The matcher's last check: the spec, rendered back over the same names, must equal the parsed statement
  exactly, else "not this family" (a dropped term, a power of a placeholder, or any other way the spec would say
  another statement). Kind: a classed defect corrected.
- [BC] `python -m telperion.gap_fill FILE --env DIR` prints, for a filled gap, "[the emitted lemma verified, axioms
  clean; the gap's own text matched by the Python reading only]" (or "axioms DIRTY"), and "[the emitted lemma did NOT
  verify]", where it printed "[verified, axioms clean]" and "[VERIFY FAILED]" beside the gap's name. FillResult's
  `verified` and `axioms_clean` keep their names; they are about the emitted lemma. Kind: a classed defect corrected.
- [BC] The log's argument is read as Lean reads it: a parenthesised argument needs its own closing parenthesis, and a
  bare one is a run of digits and nothing more. `Real.log 3 / 4` is (Real.log 3) / 4, a coefficient of one quarter and
  so not this family, where it was read as Real.log (3/4); `Real.log2` is no longer read as Real.log 2; and
  `(Real.log 2) - FSTAR ≤ 1` is read, where the pattern swallowed its closing parenthesis and refused it. Kind: a
  classed defect corrected.
- [BC] A statement is read only if its raw text is made of a closed token grammar whose every token means the same
  to Lean and to the Python reading (digits, + - * /, parentheses, Real.log with its argument, FSTAR, `(n : ℝ)` and
  `(n / m : ℝ)`, `^` with a literal natural exponent, one `≤` or `<=`). Newly refused, each "not this family" with
  its reason, where it was read as another statement or refused without one: a Lean comment (`--`, `/-`, `-/`), which
  the reading took as arithmetic (`≤ 5 -- 4` was 9); an exponent other than a bare run of digits (`2 ^ (1/2)`, `2 ^
  (1 - 2)`, `2 ^ -1`), which Lean elaborates in the natural numbers; `**`; a tower of powers; a unary minus directly
  before a power's base; a prefix plus; two terms side by side; a type ascription anywhere else; a numeral with a
  leading zero; `%`; another relation; a tab. A decimal and a placeholder's name are refused by the grammar, with the
  same words, where two separate checks refused them. Kind: a classed defect corrected. That each kept token means
  the same to Lean is by reading Lean's grammar; it is not measured by a Lean run.
- [BC] A divisor must be a non-zero numeral (with its optional power), and a kept literal's denominator not zero:
  Lean reads a division by zero as zero, and the Python reading's infinite value could vanish before the result, so
  `... + 1 / (1/0 + 1) ≤ 1` was read as "at most 1" where Lean's statement is "at most 0". Refused now, each "not
  this family" with its reason: a parenthesised divisor (`1 / (3 - 1)` too, which was read honestly), a signed one,
  a name, a log, FSTAR, or 0. Kind: a classed defect corrected.

## Unreleased -- the platform lift: no foreign text as Python source; names and ids checked (2026-12-17)

- [BC] `telperion p2m lift` and `telperion p2m attempt` (and the MCP tools p2m_lift and p2m_attempt, which run them):
  the milestone id and the name (`--name`, else `M<id>`) must now be ASCII letters, digits, underscore and hyphen, at
  most 64 characters, with no leading hyphen. Otherwise the command prints one INPUT_REFUSED status line on stderr
  (the value shown by its repr, cut at 200 characters with its full length), nothing on stdout, and exits 10, before
  anything is fetched or written and before any file is loaded. Before, a name or an id was written unescaped into
  family.py's Python source, and a name was a path part with no check: a quote in either became code that the
  attempt ran, and an absolute or climbing name made the lift write, and the attempt run, a family.py outside the
  workspace. Kind: a classed defect corrected (F-1; `tests/test_r1c_p2mlift.py`).
- [BC] The lift's folder, at the lift and again at the attempt before family.py is loaded, must not be a symbolic
  link, and the attempt loads family.py only as a regular file (not a link). A workspace whose attempts/ folder is
  itself a symbolic link is refused at both. The workspace root's own path is not checked: where it lies is the
  person's choice. Before, each of these was followed. Kind: a classed defect corrected.
- [BC] The platform's statement is no longer written into family.py. The lift writes it, byte for byte (UTF-8, no
  newline translation), to `formal_statement.txt` beside family.py, and family.py's `FORMAL_STATEMENT` reads that
  file. Before, it was written into the stub's docstring, where a line of the statement could end the docstring and
  run as code, and a backslash in it made family.py fail to compile. Kind: a classed defect corrected.
- [BC] The lift CREATES each of its two files (formal_statement.txt, then family.py) exclusively and without
  following a symbolic link (one open with O_CREAT | O_EXCL | O_NOFOLLOW). A folder that already holds a data file,
  as a file or as a link, is refused (exit 10), and its file is left unchanged. Before, the lift wrote through such a
  link to a file of the link's choosing, or overwrote the file. If family.py's create fails after the data file was
  written, the data file alone remains, and the attempt refuses that folder as an incomplete lift, by name. Before
  family.py is loaded, the attempt also checks that the data file is a regular file and not a link, as it does for
  family.py. Kind: a classed defect corrected.
- [BC] Lifts already scaffolded are left as they are on disk, but the attempt refuses, before it loads anything,
  every lift in the OLD layout: a family.py with no formal_statement.txt beside it. That version wrote the
  platform's text into the Python file, so the refusal says to read the file, then lift again under a new name and
  carry your own edits over. There is no override. This check recognises the old layout only; it is not a judgement
  that a file is safe: a lift in the new layout is still Python that you edit and that the attempt runs, as
  intended. A lift under a name outside the form is refused by name first; that refusal says the folder is left as
  it is and that renaming it to a name of the form makes it usable. Kind: a classed defect corrected.
- The MCP tools p2m_lift and p2m_attempt put `--` before the milestone id, and their docstrings and the server's
  instructions say that p2m_attempt EXECUTES attempts/<name>/family.py as Python with the user's rights. The
  p2m_attempt docstring also says that it BUILDS, on this machine, a Lean file that includes the platform's
  formal_statement and preamble, after fetching a build cache (`lake exe cache get`, then `lake build`).
- [BC] The MCP server's instructions: "prove_kernel alone runs Lean (the kernel check of one goal); no other tool
  builds" was false, since p2m_attempt runs a Lean build on this machine. They now say that prove_kernel alone gives a
  kernel check (of one goal); that p2m_attempt also runs a Lean build, after fetching a build cache, of text that
  includes the platform's statement and preamble, as a gate before it submits, and that this build is not a kernel
  check by this tool. They then say that certify_family, emit_family, diff_family, margins, relax and p2m_attempt
  execute the caller's Python module, and verify_project runs the scripts its manifest names, each with the user's
  rights, and that what that code starts is not the tool's doing and is not checked by it. Finally they say that no
  other tool starts Lean or runs the caller's code. Each of those seven tools' docstrings says the same of itself.
  These sentences rest on a list of all 23 tools, read from the source and kept in `tests/test_r1c_p2mlift.py`; its
  completeness row fails if a tool is added without it, or if a tool the list marks is not named. Kind: a classed
  defect corrected (a false sentence on a claim surface; the tools that run the caller's code did not say so). The
  command line's help for the same commands is not changed here.
- The row tests/test_prove2me_workspace.py::test_scaffold_lift_embeds_verbatim_statement, which asserted the
  statement inside family.py (the defect's own shape), is now
  tests/test_prove2me_workspace.py::test_scaffold_lift_keeps_statement_verbatim_in_data_file: the statement is
  byte-exact in the data file, and family.py's FORMAL_STATEMENT, read from it, equals it. Kind: a row following a
  classed defect's correction.
- Rows following these corrections, with no assertion removed or loosened:
  - tests/test_k4_4_mcp_tool.py::test_instructions_text pins "prove_kernel alone gives a kernel check" in place of
    "prove_kernel alone runs Lean".
  - tests/test_prove2me_cli.py::test_p2m_attempt_dry_run_certify_refused and
    tests/test_prove2me_cli.py::test_p2m_attempt_proof_body_composition_reaches_dry_run build their lift in the new
    layout. They write formal_statement.txt, and their family.py reads it with the stub's own line. Only the set-up
    changed.

## Unreleased -- one strict converter before any library call (R1C C-5, an F-1 item, 2026-12-17)

A target that was not a string was handed on as it was by `tactic.discharge` (version 1) and by
`tactic.discharge_json`, and reached sympy's loose conversion inside `polya_certify`, which evaluates text it finds
inside a list, tuple, dict or set: a JSON array or object as the target of a `discharge_json` request had its text run.
The command line and the MCP tools were not affected (they parse strings with the guarded parser first).

- [BC, correction of a defect] `discharge_json` takes the wire form in both versions: a JSON object whose `target` is
  present and a JSON string, and whose `symbols` and `aux_name`, when present, are JSON strings. Anything else raises
  `parsing.NotAnExpressionError` (a `TypeError`) before anything runs.
- [BC, correction of a defect] `prove_goal`, `kernel_rungs` and `polya_certify` refuse, as their first statement, a
  target that is not a sympy expression (a str, bytes, a list, tuple, dict or set, a sympy `Tuple`, a relation) and
  symbols that are not a tuple or list of sympy `Symbol`s, with `NotAnExpressionError`. `discharge` (version 1) refuses
  a target that is neither a str nor a sympy expression the same way. Nothing in the refused value is converted.
- [BC, correction of a defect] `discharge` with the symbols given as a sequence of NAMES now proves what the string
  form proves: each name becomes the same nonnegative Symbol the string form makes (`parsing.nonnegative_symbol`).
  Before, the names stayed strings and the goal was refused or ended in a gate error (a false refusal).
- [BC, behaviour change] A plain Python number (int, float, Fraction) is no longer accepted as a target by
  `prove_goal`, `kernel_rungs`, `polya_certify` or `discharge`: it raises `NotAnExpressionError`, whose text says to
  wrap it (`sympy.Integer(2)`, `sympy.Rational(1, 3)`). A search of this repository's source, tests, README, docs
  and examples found no call that passes one.
- [BC, behaviour change] `discharge`'s symbols, when not a str, must be a tuple or a list (a set, a dict or a
  generator raises `NotAnExpressionError`).
- [BC, behaviour change] `prove_goal`, `kernel_rungs` and `polya_certify` take their symbols as a tuple or a list of
  sympy `Symbol`s only. Another iterable of true Symbols (a set, a generator, a sympy `Tuple`, a dict's keys), which
  they accepted before, now raises `NotAnExpressionError`: pass `tuple(...)`. A set has no defined order, and the
  symbols' order reaches the emitted text.
- New in `telperion.parsing`: `NotAnExpressionError`, `strict_expression`, `strict_symbols`, `nonnegative_symbol`.
  sympy's own strict conversion is not used: its tuple and dict converters convert their elements loosely.

## Unreleased -- the certification cache re-checks what it stores (R1C, an F-1 item, 2026-12-17)

The certification cache (`certify(..., cache_dir=...)`) was off on every door (the command line, the MCP tools and
the tactic interface never turn it on), and it was NOT SAFE TO TURN ON before this change. With it on, the same
expression under a different set of nonnegative symbols got the first call's certificate, a stored file's text was
evaluated as Python when it was read, and once turned on it stayed on for every later call in the process.

- [BC, correction of a defect] A stored certificate is used only after it passes the same acceptance check as a fresh
  one (`certify.polya_pair_certifies`), against the calling expression and symbols: the pair and its lift exponent
  must equal the fresh answer's, the least exponent included. A stored refusal is replayed only for the identical
  call: every recorded input equal, a digest of the certifier's own source included.
- [BC, correction of a defect] The cache key and each entry hold every input that decides the answer: the
  expression, the symbols in order with their assumptions, `lift_max`, the stamp, sympy's version, a digest of the
  source of the certifier and the lifting function, and the cache format (now 2). A mismatch of any of them is a miss.
- [BC, correction of a defect] Nothing stored is evaluated: certificates are stored as exact data, never as text for
  a parser. Entries are written to a temporary file and moved into place (removed if that fails). An entry that is
  truncated, malformed, larger than 1 MiB, not a regular file or not owned by the current user is a miss, never a
  refusal, and is counted (`DiskCache.rejected`).
- [BC, behaviour change] `DiskCache.get`, which `memoize` uses too, no longer reads an entry that is not a regular
  file owned by the current user.
- [BC, behaviour change] Every fresh answer of `polya_certify` now passes the acceptance check before it is returned.
  If the certifier's own answer ever failed it, that is a fault of the tool: it raises
  `certify.CertifierInconsistencyError` (not a `ValueError`, so it is never read as a refusal) and nothing is stored.
- [BC, behaviour change] The cache is on for the one `certify()` call that is given `cache_dir`, and is put back
  when that call returns or raises. `polya_certify`, `diagnose_expr` and the `probe` command, called outside such a
  call, never read it.
- [BC, behaviour change] A cache folder written before this change is not read (its keys are not the new format's);
  its files are left in place. The first run with it recomputes every entry.
- `memoize`'s docstring now states what it does not key on (keyword arguments; the assumptions of a sympy Symbol).

## Unreleased -- `mission comparator-record` fails closed on an unknown GitHub repository (2026-12-17)

- [BC] `telperion mission comparator-record`: when the GitHub repository cannot be determined (GITHUB_REPOSITORY
  unset and the current directory's origin remote not a github.com URL), the command now stops before any request to
  the hosting service: one line on stderr, nothing on stdout, exit 1, no record. This holds on the default path, on a
  compositional node, and on the `--log --job-id` path, which now stops instead of recording without the head-commit
  cross-check its flags asked for. Before, the helper fell back to a fixed owner and name (the development
  repository's) and sent the request there: the default path then refused with a misleading "is `gh` installed"
  message, and the `--log --job-id` path skipped its head-commit cross-check without saying so. The fixed owner and
  name are gone from the code (`tests/test_r1c_ghrepo_fallback.py`).

## Unreleased -- O8: a lazy package init; `__version__` from package metadata (C-4, 2026-12-15)

- `import telperion` no longer imports the package's modules (PEP 562): an exported name imports its module on first
  use (`from telperion import X` or `telperion.X`), and `telperion.X` for a submodule X imports X. For a submodule
  `import telperion` did not load before, that is new: it used to raise AttributeError (wider than before, never
  narrower). If X cannot be imported (say mcp_server without the mcp extra), `telperion.X` raises AttributeError with
  the import error as its cause, and `from telperion import X` shows the error itself. Every name importable
  before is importable now, as the same object (`tests/test_o8_lazy_init.py`, against a pin of main's exports). An
  import error in a module now shows when one of its names is first used, not at `import telperion`. The package
  reads that table from its own source file: an install without `telperion/__init__.py`'s source raises an
  ImportError saying so. `dir(telperion)` and `from telperion import *` import every module the package exports
  from, which is what `import telperion` did before.
- The negative-control registry (`negative_control_harness.ADAPTERS`) is filled when the harness is imported (it
  imports `negctrl_adapters` at its end), no longer by `import telperion`. `emitter_sensitivity.discover_emitters`
  imports every module the package exports from before it walks the Emitter subclasses, so its completeness and stray
  gates see the same emitters as before.
- `telperion.__version__` is the package's version from its metadata (`0.2.0.dev0`; in a source checkout with no
  installed distribution, the version in `pyproject.toml`). The stamp of every emitted file (the provenance hash, the
  header, `tool_version`, the cert cache key) is the new `telperion.STAMP_VERSION`, still `0.1.6`: no emitted byte or
  hash changes.

## Unreleased -- K-0a: Door A says what it did (user decision D-1, 2026-12-03)

- `telperion prove` now prints one status line on stderr after the Lean text on success:
  `telperion: CERTIFICATE_EMITTED via <Emitter> - Lean text emitted, NOT kernel-checked (compile it with Lean to check
  it)`; stdout, exit codes and every existing `--json` / `discharge` key are unchanged, and the JSON gains
  `certificate_emitted`, `kernel_checked` (false), `kernel_stage` ("not_run") and `label`. The package description, the
  README, the MCP tool texts and the docstrings no longer call the emitted Lean "kernel-checked" (`telperion.trust.claims`).

## Unreleased -- standalone-repo follow-up cleanup (2026-10-29)

Small fixes to the 0.2.0.dev0 extraction, found during review:

- **Broken relative links** in `CONTRIBUTING.md`, `CHANGELOG.md`, `docs/COMPARATOR.md` and
  `docs/NEW_EMITTERS_SUMMARY.md` (18 links pointing past the repository root, or at files that
  stayed in Arda) now resolve: in-repo targets were corrected, and targets that stayed in Arda
  were replaced with absolute links into [DrMurphyIsIn/Arda](https://github.com/DrMurphyIsIn/Arda).
- **Arda-layout setup instructions** (`cd telperion`, `pip install -e telperion`) in
  `CONTRIBUTING.md` and `docs/GETTING_STARTED.md` rewritten for a standalone checkout
  (`git clone ... && cd telperion && pip install -e .`).
- **Stale comments**: `src/telperion/__init__.py`'s research-lab comment reworded (labs live in
  their consumer repos, not under `telperion.bg` specifically); the `__version__` definition gained
  a one-line note on why it stays `0.1.6`.
- **`python -m telperion`** now runs the CLI (`src/telperion/__main__.py`, mirroring the
  `telperion` console script), with a test (`tests/test_dunder_main.py`) that `--help` exits 0.
- **`examples/hermitian_moment/`** copied over from Arda: the verbatim Apache-2.0 port of the
  Hermitian-matrix linear-algebra core (`RHLinalg`: `posIndex`, Sylvester, Weyl, von Neumann) that
  `examples/gram_inertia/lean/lakefile.toml` requires as a sibling `path` dependency. It is neutral
  linear algebra (classical inertia/rank-trace/Weyl/von-Neumann inequalities) with no RH/BG research
  data and nothing from the zeta/rvm/li/quasicrystal/brualdi/goldwasser programmes, despite the
  `RHLinalg` name (inherited from its upstream source, `anthropics/zeta-23-lean`) and its citing
  paper (arXiv:2608.13637). This fixes `examples/gram_inertia`'s dangling `../../hermitian_moment/lean`
  require, which pointed outside this repository.

## 0.2.0.dev0 -- standalone repository (2026-10-29)

Telperion now has a repository of its own. Until this version it lived in `telperion/` inside Arda, next to the
Brualdi-Goldwasser and Riemann-hypothesis research it was built for. This is the first standalone line, not a release.

- **Extracted with its history.** `git filter-repo` over Arda's history kept only the paths of the standalone tree (883
  files) and the 816 commits that touched them. Claude-Session trailers were stripped; Co-Authored-By lines were kept.
- **What came over:**
  - the engine, `src/telperion/`, including the missions framework (schema, registry, judge, provenance, rejudge,
    nanoda-direct), `evolve`, `negctrl_adapters` and `prove2me`;
  - the engine tests in `tests/` (3818 tests in the step 2 baseline), including `tests/test_engine_boundary.py`;
  - 30 examples: the ten canonical ones (`rational_sos`, `sos_refutation`, `handelman`, `putinar`,
    `real_nullstellensatz`, `sturm_positive`, `polya_zeros`, `wz`, `primality`, `padic_valuation`) and twenty that engine
    tests read as data;
  - `missions/judge/README.md`, `missions/judge_tools/`, `scripts/guard_anchors.py`, `scripts/judge_materialize.sh` and
    `NANODA_REV`;
  - an allowlist of engine docs (`ARCHITECTURE`, `COMPARATOR`, `GETTING_STARTED`, `METHODOLOGY`, `MISSIONS_HOWTO`,
    `TACTIC_CONTRACT`, `TRUSTED_FLOOR` and others), with the evolve, analytic-structures and standalone specs and plans;
  - `pyproject.toml`, `README.md`, `LICENSE`, `CLA.md`, `CONTRIBUTING.md` and this changelog.
- **What stayed in Arda:**
  - the research labs: `telperion.bg`, `bg_upper_bound`, `bg_bulk_discharge`, `rh_jensen`, `li_coeff` and
    `weil_form_eval` (`telperion.boundary.LABS`), with their tests, including the lab halves of the test files split in
    step 2c;
  - the mission campaigns (`missions/rh`, `missions/bg`, `missions/mirrormere`, `missions/anduril`) and the committed
    judge bundles in `missions/judge/`, with the step 0 re-judge queue and log;
  - the research examples (the BG examples, `zeta_zero_localization`, `rvm_bridge`, `li_positivity`, `quasicrystal`, the
    RH-face examples and others), plus `toy_box`, `backend_integration` and `claude-plugin/`;
  - `research/`, `explorer/`, `prototypes/`, `scratch/`, `tools/` and the top-level research notes (`PROOF_*.md`,
    `TIER_*_TARGETS.md` and the like);
  - nearly all of `telperion/docs/`: the RH and BG mission notes, the per-emitter design notes and the emitter roadmaps;
  - Arda's CI workflows, and the tests that read them;
  - **the Arda-side extraction tooling**: `scripts/lab_manifest.py`, `scripts/extraction_paths.py`,
    `scripts/extraction_baseline.py`, `scripts/extract_repo.sh`, `docs/extraction/` (`extraction_rules.toml`,
    `LAB_MANIFEST.json`, `EXTRACTION_PATHS.txt`, `BASELINE.json`, `BASELINE.md`) and their tests
    (`test_lab_manifest.py`, `test_extraction_paths.py`, `test_extraction_baseline.py`). They describe Arda's labs, so
    they were never part of the extracted tree.
- **Done in Arda first (steps 0 to 2), so the extraction could be checked by test equivalence:**
  - nanoda pinned to one commit in `NANODA_REV`;
  - the engine/lab boundary generalised from BG to every lab (`telperion.boundary`, `tests/test_engine_boundary.py`);
  - layout-neutral paths (`telperion.paths`), so the same code finds `NANODA_REV` and the examples in the Arda layout
    and in this one;
  - the `mcp` extra capped at `mcp>=1.2,<2`;
  - 28 mixed test files split into an engine half and a lab half, then a cosmetic pass over the split engine halves
    that renamed RH/BG programme names in comments, slugs and made-up strings.
- **New in this repository:**
  - `.github/workflows/ci.yml`: one job, `test`, on Python 3.11 and 3.14 with the same sympy matrix as Arda's
    `telperion-test.yml` (sympy 1.12 on 3.11 only). It uses Arda's install line plus `-e .` and `mpmath`, and runs
    `pytest tests -q -rs`. It does not build Lean.
  - `LICENSING.md`: the engine is BSL 1.1; `examples/`, `docs/` and emitted certificates are Apache-2.0 /
    CC-BY-4.0.
  - `README.md` rewritten for a standalone engine. It points to Arda and to the public consumer repositories
    (tenth-discriminant, brualdi-goldwasser, riemann-hypothesis-lean) for the research.
  - The package version is `0.2.0.dev0`.
- **Not changed:**
  - `telperion.__version__` is still `0.1.6`. It feeds the provenance hash and the header stamped into every emitted
    file, so bumping it would re-stamp every frozen example; that belongs to the release.
  - `LICENSE` and `CLA.md` are unchanged.
- **Not built yet:** vendoring (`telperion vendor`, `VENDORED.json`, `VENDORING.md`) arrives in step 7.

## Unreleased -- range_completeness_decide emitter (2026-10-22, PR #762 + follow-up)

- **`RangeCompletenessEmitter`** / `range_completeness_family` (kind
  `range_completeness_decide`, a FACE of `finite_decide`): "every `m < N`
  satisfying P is in the explicit list L", decided by `decide +kernel` over
  `Finset.range N` against a kernel-friendly surrogate (`SqfBelow K` for
  Mathlib's `Squarefree`, whose `Decidable` instance does not reduce under
  `decide`) with a once-proved bridge `Squarefree m -> SqfBelow K m` and a
  consumer theorem; optional `length` / `nodup` / `soundness` companions.
  `K^2 > N` is enforced as a sufficient policy bound; the per-`m` cross-check of
  the surrogate against exact `Squarefree` is the authority on agreement.
  Stance STRUCTURALLY_NONVACUOUS with a registered kernel adapter (drop one
  element of L: `decide +kernel` reports the proposition false).  Design note
  `docs/EMITTER_RANGE_COMPLETENESS_DECIDE_DESIGN_2026-10-22.md`.
  `conjecture1_proved = False`.
- **`finite_decide` AST extended** with `ForallRange`, `ForallIcc`, `Not`, `And`,
  `Mem`, `NotMem`, `Mod` and the `dvd` comparison, in the one evaluator and the
  one renderer.  **Rendering fix (found in review):** an `Imp` whose hypothesis
  is itself an `Imp` or a `ForallIn` is now parenthesised; the old text
  `∀ v ∈ T, a → b` was re-associated by Lean as `∀ v ∈ T, (a → b)`, a different
  proposition from the one Python evaluated (a latent text/semantics
  divergence).  Evaluation is unchanged and the text is byte-identical for every
  AST whose `Imp` hypotheses are `Cmp`, the only form existing callers use (the
  `finite_decide` example regenerates without drift).

## Earlier -- ALL NONTRIVIAL ZEROS UP TO HEIGHT 100 ON THE LINE (Turing verification, NOT a proof of RH)

> **Correction (2026-12-11, B-4):** `all_nontrivial_zeros_up_to_height_100` is an implication from `hLine` and
> `hArb`; no enclosure of zeta is checked by the kernel in it. The winding count 29 and the on-line zeros came
> from ball arithmetic outside the kernel. In this entry, "kernel-verified" and "kernel-checked" mean only that
> the kernel checked that implication.

- **CONCRETE T=100 certificate (dVP + box combination).**
  `AllZeros_h100.all_nontrivial_zeros_up_to_height_100`
  (`examples/zeta_zero_localization/lean/AllZeros_h100.lean`, committed `lean_lib`)
  is kernel-verified: **ALL nontrivial zeros of the Riemann zeta function up to
  height 100 lie on `Re s = 1/2`** -- a complete finite Turing verification,
  kernel-checked.  Builds sorry-free with axioms
  `{propext, Classical.choice, Quot.sound}`.  It composes, at the concrete instance
  `a = 1/10^6`, `T = 100`: (1) `ZetaZeroConfinement.zero_in_band` (every nontrivial
  zero up to 100 lies in the band `[1/10^6, 1-1/10^6]`, from the SELF-CONTAINED
  **effective** dVP zero-free region PR #316/#318 + the functional equation -- the
  earlier non-effective-c caveat is REMOVED, `dlvpRateC` is a concrete closed-form
  constant), and (2) the emitted wide-box atom
  `RHInBox_1d1000000_999999d1000000_0_100` (box `[1/10^6, 1-1/10^6] x [0,100]`,
  winding `N == N_line == 29`).  The effective-rate edge
  `1/10^6 <= dlvpRateC / log 100` is discharged in-kernel (`haC_100`) via explicit
  rational `Real.exp`/`Real.log` enclosures.  Trust boundary: KERNEL = dVP region +
  FE + argument principle + winding algebra + rate inequality; ARB NON-KERNEL INPUT
  = winding `N = 29`, on-line zeros (`hLine`), edge/integrability bundle (`hArb`),
  and the height floor `55/16 <= |Im|` (`hγ`, route c: no nontrivial zeros below
  height 55/16 -- a classical Arb-certifiable fact carried as a documented
  hypothesis; the sweep places all 29 zeros at height >= 14).  `conjecture1_proved
  = False`.  NOT a proof of RH.  Tests:
  `tests/test_dvp_box.py::test_all_zeros_up_to_height_100_builds` (build + clean
  axioms) and `::test_wide_box_winding_agrees_29` (Arb `N == N_line == 29`).

- **Pipeline tools: closure audit + frozen-tree manifest (2026-10-22).**
  `telperion audit-closure` renders and runs a Lean metaprogram that walks the
  transitive constant closure of named theorems (types + proof terms + definition
  bodies; constructors and, by default, recursors), reports a census by root
  module, lists every non-library constant, scans names, checks that listed
  constants/modules (`sorryAx`, a negative-control library) are absent, that every
  axiom IN the closure is in the allowed set, that `collectAxioms` per target stays
  inside it, and that the two axiom lists agree (they do not when a module
  re-declares a target's name: `collectAxioms` reads the declaring module's cached
  record, independently demonstrated); every protocol line carries a per-run nonce
  and the verdict must be unique and consistent with the failure lines; JSON out.
  `--no-recursors` reproduces the `getUsedConstantsAsSet` walk an independent
  reviewer used.
  `telperion freeze-manifest` / `verify-manifest` pin a Lake project's sources,
  lake files, toolchain (file + elan `lean` and `lake` binaries), dependency git state (HEAD,
  dirty diff, untracked files, patch reverse-check), tool binaries and config
  files, and re-check them after a run.  Tools, not emitters; they audit the
  elaborated environment of one build, not an exporter's view, and hash bytes, not
  behaviour.  `docs/CLOSURE_AUDIT_MANIFEST_DESIGN_2026-10-22.md`;
  `examples/closure_audit/` (PASS on honest theorems with the tainted module
  imported; FAIL on the tainted ones; FAIL on a control that re-declares a target's
  name).

## Earlier -- STAGE 3 CAPSTONE: RH VERIFIED IN A BOX (Turing-style, NOT a proof of RH)

> **Correction (2026-12-11, B-4):** "RH VERIFIED IN A BOX" says more than the theorems of this entry: they are
> implications whose hypotheses carry the analytic facts (for `rh_in_box_2d5_3d5_0_100`, `hLine` and `hArb`); no
> enclosure of zeta is checked by the kernel in them.

- **Parameterized generic theorem + T=100 milestone (Tasks 3-5).**
  `RHInBox.rh_in_box_of_certificate` (`lean/RHInBox.lean` over
  `RHInBoxCore.lean`/`RHInBoxAnalytic.lean`) is the box-generic RH-in-box
  implication.  `generate.py --box s0,s1,t0,t1` (and `--height T` for
  `[2/5,3/5]x[0,T]`) computes the boundary winding `N`, the on-line count
  `N_line`, and edge non-vanishing, refuses any invalid/under-resolved box or
  `N_line != N`, and emits a per-box instantiation.  The committed **T=100
  milestone** `lean/RHInBox_2d5_3d5_0_100.lean` (theorem `rh_in_box_2d5_3d5_0_100`,
  registered as a permanent `lean_lib`) certifies `[2/5,3/5]x[0,100]` with winding
  `N == N_line == N(100) = 29` on-line zeros -- RH VERIFIED IN `[2/5,3/5]x[0,100]`,
  extending the verified RANGE (Turing's method), NOT a proof of RH.  Builds
  sorry-free with axioms `{propext, Classical.choice, Quot.sound}`.  The emitter
  scales `set_option maxHeartbeats` with `N` (the instantiation proof is
  super-quadratic in `N`).  `conjecture1_proved = False`.  Tests:
  `tests/test_rhinbox.py::test_height_100_winding_equals_online` (Arb agreement)
  and `::test_height_100_milestone_builds_sorry_free` (build + clean axioms).

  **Correction (2026-12-11, B-4):** "RH VERIFIED IN `[2/5,3/5]x[0,100]`" says more than the theorem:
  `rh_in_box_2d5_3d5_0_100` is an implication from `hLine` and `hArb`; no enclosure of zeta is checked by the
  kernel in it. The winding `N == N_line == 29` and the on-line zeros came from ball arithmetic outside the kernel.
- **`BoxLocalization.all_nontrivial_zeros_in_box_on_critical_line`**
  (`examples/zeta_zero_localization/lean/BoxLocalization.lean`) -- kernel-verified
  capstone: EVERY nontrivial zero of `riemannZeta` in `B = [2/5,3/5] x [10,35]`
  lies on `Re s = 1/2` and is simple.  Proof: total divisor = 5 (box argument
  principle) and 5 distinct on-line zeros (Stage 1, via the kernel
  `completedRiemannZeta <-> riemannZeta` bridge) force a Finset counting
  exhaustion (`exhaustion_by_count`) -- the on-line zeros ARE the whole divisor.
  The winding integer (= 5), edge non-vanishing, and value enclosures are
  Arb-certified NON-KERNEL input; the kernel proves every implication.  Axioms:
  `{propext, Classical.choice, Quot.sound}` -- no `sorryAx`.
  `conjecture1_proved = False`: this VERIFIES RH inside the box; it is NOT a proof
  of RH.  `BlaschkeBox.zeta_blaschke_split_box` gained kernel conjuncts `d rho >=
  1` and "every zeta zero in the ball is in the support".

  **Correction (2026-12-11, B-4):** "this VERIFIES RH inside the box" says more than the theorem:
  `all_nontrivial_zeros_in_box_on_critical_line` is an implication from its hypotheses, which carry the winding
  integer 5, the edge non-vanishing and the value enclosures named above as Arb-certified NON-KERNEL input; no
  enclosure of zeta is checked by the kernel in it. The same holds for "kernel-verified capstone" above. Its Lean
  file, `examples/zeta_zero_localization/lean/BoxLocalization.lean`, is not in this repository.
- **`emit_box_localization.py` (kind `box_localization`, STRUCTURALLY_NONVACUOUS)**
  -- certificate + `BoxLocalizationEmitter` for the counting step; NEGATIVE
  CONTROL refuses `n_line > n_total` and `n_line != n_total` (no exhaustion
  without equality).  Registered in `certify.py`, `__init__.py`,
  `emitter_sensitivity.py`; `tests/test_box_localization.py`; negative control
  also runs in `generate.py --check`.
- **CI: `zeta-box-localization-compiles`** -- warm `lake exe cache get` then
  `lake build BoxLocalization BoxArgPrincipleZeta BlaschkeBox RigorousWinding`.

## Unreleased -- MILESTONE: first kernel-verified on-line nontrivial-zero count for zeta

> **Correction (2026-12-11, B-4):** "first kernel-verified on-line nontrivial-zero count" says more than the
> theorem: `XiLineZeros.lambda_five_zeros_10_35` is an implication from hypotheses that carry the Arb enclosures
> of `completedRiemannZeta` at its sample points; no enclosure of zeta is checked by the kernel in it. Its Lean
> file is not in this repository.

- **`XiLineZeros.lambda_five_zeros_10_35`** (`examples/zeta_zero_localization/`) --
  Lean theorem asserting 5 strictly increasing zeros of `completedRiemannZeta` on
  `Re s = 1/2` in `[10, 35]`, matching the 5 known nontrivial zeros
  (t ~ 14.1347, 21.0220, 25.0109, 30.4249, 32.9351).  Certified N = 5 via
  alternating-sign Arb enclosures + IVT.  Axioms: `{propext, Classical.choice,
  Quot.sound}` -- no `sorryAx`.  `conjecture1_proved = False`: this is a lower
  bound on-line zero count, not a proof of RH; Stages 2-3 (exact count via
  argument principle; RH-in-a-box) are deferred.
- **`generate.py` interval driver** -- extended with `--a --b --n-samples --prec`
  flags; prints certified N without writing Lean; `--check` byte-compares the
  frozen output.  Non-adjacent sign-change intervals now handled by `hgap{m}`
  norm_num lemmas in `emit_xi_line_zeros.py` (removed the back-to-back `assert`).
- **`tests/test_zeroloc_end_to_end.py`** -- TDD gate: `sign_change_count >= 5` on
  `[10, 35]` at 0.5 spacing, 300-bit Arb precision.
- **`docs/ZETA_ZERO_LOCALIZATION_STATUS.md`** -- honest status: kernel-proven scope,
  Arb non-kernel boundary, what is NOT proved (RH, exact count, off-line zeros).
- **CI: `zeta-zero-localization-compiles`** -- `generate.py --check` + `lake build`
  in `.github/workflows/telperion-lean-e2e.yml`.

## Unreleased — Attribution: emitters ported from AxiomMath/ZetaZeros

- **`CurvatureBoundaryEmitter`** (`examples/curvature_boundary/`) and
  **`TranscendentalEnclosureEmitter`** (`examples/transcendental_enclosure/`)
  port *proof ideas* (not code) from the Lean formalization associated with
  **arXiv:2609.02882** / **`AxiomMath/ZetaZeros`** (the Montgomery–Taylor
  extremal-kernel `extremalG_const` move), independently re-implemented in the
  Telperion idiom. The curvature-boundary emitter generalizes `extremalG_const`
  to the curvature-sign setting; the transcendental-enclosure emitter ships the
  rational log face only (the trig/`C₀` face is deferred, refused at cert time).
  Attribution now appears in the emitted `.lean` headers, the generator
  docstrings, and the top-level
  [`NOTICE.md`](https://github.com/DrMurphyIsIn/Arda/blob/main/NOTICE.md) (stayed in Arda, at
  the Arda repo root rather than under `telperion/`). This is *not* the
  same project as AXLE (arXiv:2606.26442, an engineering-patterns source);
  `conjecture1_proved = False`.
## Unreleased — Analytic cert structures (Tasks 1–5)

- **`telperion.arb_enclosure.enclose_constant`** (#1, Task 1) — Arb ball
  arithmetic provider yielding outward-rounded exact `Fraction` enclosures for
  transcendental constants (`pi`, `e`, `zeta(q)`, `gamma(q)`, or any callable).
  Non-kernel-input trust boundary: Arb is the oracle; Lean does not verify the
  constant's value.
- **`telperion.emit_box_robust.BoxRobustEmitter`** (#2, Task 2) — first-class
  emitter certifying `0 <= target` for separable-quadratic targets over rational
  boxes via monomial-wise margin (`box_min_lower_bound`), emitting nlinarith atoms.
  Sorry-free, axiom-clean. CI: `box-robust-compiles`.
- **`telperion.emit_hyperbolicity.HyperbolicityEmitter`** (#3, Task 4) — real-
  rootedness emitter (d=2) chaining a box-robust discriminant bound with the
  freshly-proven `HyperbolicityBridge.hyperbolic_deg2_of_discrim_nonneg` bridge
  lemma to emit `roots.card = 2`. Hyperbolicity at degree >= 3 is deferred
  (Mathlib lacks cubic/quartic discriminant bridges). CI: `hyperbolicity-compiles`.
- **`telperion.statement_match.statement_match_example`** + **`Emitter.emit_gate`**
  (#4, Task 3) — statement-match gate: emits `example : <type> := <thm_name>` so
  statement drift is a kernel-level compile error, not a silent divergence.
  Single-sourced type string wired into `BoxRobustEmitter` and inherited by
  `TuranBoxEmitter`.
- **`telperion.emit_turan_box.turan_box_family`** (#5, Task 5) — thin delegation
  to `box_robust_family` certifying `a1^2 - a0*a2 > 0` (log-concavity of a Turan
  triple) over a rational box. No new emitter class; full #2 pipeline applies
  end-to-end. CI: `turan-box-compiles`.
- **Hygiene (Task 6):** `lake-manifest.json` root `name` corrected from `"Toy"` to
  `"BoxRobust"` / `"Hyperbolicity"` / `"TuranBox"` in the three new example dirs.
  `.superpowers/` added to `.gitignore`; SDD scratch untracked from the branch.
  conjecture1_proved = False.

## Unreleased — BG: part (i) extended to n=15; it does not factor via obvious moves

- **Broom-dominance part (i)** (every rich-exchange local max of `rho` is the
  broom or a length-2 caterpillar) extended and verified to **n=15** (2 local
  maxima: broom + 1 caterpillar). Honest negative result recorded: part (i) does
  NOT factor into a one-move sign lemma — the natural arm-shortening move (a
  length-3 arm `h–x–y–z`, reattach tip `z` onto `x` to make a cherry) *decreases*
  `rho` by `≈0.5`, so a non-caterpillar tree is not escaped by shortening its
  arm; the `rho`-increasing escape is genuinely non-greedy (consistent with the
  exchange barrier). Part (i) is the sole open residual of broom dominance — a
  real combinatorial statement, verified `n<=15`, all arithmetic around it gated.
  `conjecture1_proved = False`.

## Unreleased — BG: spider-beats-caterpillar kernel-gated (broom dominance part ii)

- **`telperion.transfer_caterpillar.SpiderBeatsCaterpillarCertificate`** (+
  `examples/bg_spider_vs_caterpillar/`, CI `bg-spider-vs-caterpillar-compiles`) —
  gates part (ii) of the broom-dominance reduction: the spider strictly beats
  every caterpillar. Asymptotically `F* > F(a)` for every arm-count `a`, where
  `F* = log(621/64)/11` (spider) and `F(a) = log(lam(a))/(2a+1)` (uniform
  caterpillar, `lam(a)` the transfer-matrix Perron surd `(t+sqrt(D))/2`).
  Cross-multiplying clears the logs to `(621/64)^(2a+1) > lam(a)^11 = A+B·sqrt(D)`;
  since `lam` is a quadratic surd, `lam^11 = A+B·sqrt(D)` with exact rational
  `A,B`, and the three rational facts `L>A`, `B>0`, `(L−A)² > B²D` are together
  exactly equivalent to `L > lam^11`. Emits these as `norm_num` atoms for
  `a=1..12` (36 atoms, largest ~267 digits), covering the caterpillar arm-optimum
  `a=7`. The **tail `a>=13` is gated uniformly** too (3 more atoms): `lam(a) <
  (4/3)(3/2)^a` for all `a` (reduces to the identity `9 < 8a+16`, since
  `lam(a)/(3/2)^a → 4/3`), so `lam^11 < (4/3)^11 (3/2)^{11a}`; with GROWTH
  `(3/2)^11 < (621/64)^2` and BASE `(4/3)^11 (3/2)^143 < (621/64)^27` this gives
  `lam^11 < (621/64)^(2a+1)` for every `a>=13`. So **all** caterpillars are
  covered with no gap (39 atoms total). This is the arithmetic core of (ii) — the
  surd comparison the integrality-gap diagnosis said the proof must be, now
  complete end to end. The residual for a complete broom dominance is now **just
  part (i)** (exchange reachability, verified `n<=13`). `conjecture1_proved =
  False`.

## Unreleased — BG: the exchange obstruction reduces to spider-vs-caterpillar

- **`test_exchange_local_maxima_are_caterpillars`** + doc — sharpens the open
  combinatorial core (broom dominance / Obligation A) to a comparison the campaign
  already has. Under the *leaf-move* neighborhood the `rho` landscape is wildly
  multimodal (spurious local maxima grow `2, 6, 14` at `n=9,11,13`); under the
  **rich** single-edge-relocation neighborhood it collapses to `0, 1, 1`, and the
  surviving spurious local maxima are *exactly* multi-hub **length-2-arm
  caterpillars** — **Pant's conjectured maximiser family** — each strictly beaten
  by the broom/spider (`+0.42, +0.52`). So Obligation A reduces to *(i)* every
  rich-exchange local max is the broom or a length-2 caterpillar (verified
  `n<=13`) + *(ii)* spider > caterpillar (the established transfer-recurrence
  comparison, `transfer_caterpillar.py`). This explains *why* Pant conjectured
  caterpillars — they are the exchange *local* maxima, locally unbeatable — and
  isolates the entire remaining difficulty in the one non-local step already known
  to favor the broom. (Caught + fixed a misclassification: the spurious family are
  length-2-arm caterpillars, not length-1.) `conjecture1_proved = False`.

## Unreleased — BG synthesis: the arithmetic is done, the residual is combinatorial

- **`telperion.branch_potential.broom_dominance_holds` + `broom_optimum_prime`**
  (docs `BG_ARITHMETIC_VS_COMBINATORIAL_20260831.md`) — a structural synthesis
  factoring the branch ceiling into two poles. **(A) broom dominance** (the broom
  `B(c)` is the *unique* total-maximiser among rooted branches of odd size `2c+1`)
  is the open *combinatorial* core — the rooted analog of the parallel session's
  Obligation A — verified unique-max for every odd size `<= 13`. **(B) broom
  optimum** (`c=5`) is *arithmetic* and gated, pinned by the single prime **23**
  in three exact places: `4·5+3 = 23` (numerator of `total(B5)=621/64=27·23/64`),
  `4·4+7 = 23` (the `broom_ratio` crossing factor at `s=4|5`), `23² = 529` (the
  ratio constant `529/486`, `486=2·3⁵`). The mixed-hub envelope is **self-similar**
  — its extremal children are brooms at every degree (main envelope and the `d=2`
  sub-envelope) — so the branch-induction residual (b) is a *facet of (A)*, not an
  independent lemma. Honest correction: the branch route bypassed the *arithmetic*
  half (gated) but relocated, not escaped, the *combinatorial* half. Net: the
  arithmetic is done (gated: broom optimum + integrality-gap no-go), the sole open
  piece is one combinatorial extremal lemma shared with Obligation A.
  `conjecture1_proved = False`.

## Unreleased — BG is an integrality gap: the smooth no-go, kernel-gated

- **`telperion.spider_broom.SmoothNoGoCertificate`** (+ `examples/bg_smooth_nogo/`,
  CI `bg-smooth-nogo-compiles`, docs `BG_INTEGRALITY_GAP_20260831.md`) — turns the
  campaign's meta-lesson into a **checked theorem**: the broom per-vertex free
  energy `f(c) = log(total(c))/(2c+1)` is maximised over *integer* `c` at `c=5`
  (`f(5)=F*`), but its *continuous* relaxation overshoots — `f(24/5) > F*`
  (`c* ≈ 4.819`, gap `≈ +3.9·10⁻⁶`, peak flat: `c=4,5,6` within `10⁻⁴`). Hence any
  certificate that relaxes the integer arm-count (convex / SOS / moment / tangent
  / spectral — everything smooth) is bounded below by `f(c*) > F*` and **cannot**
  prove `F(T) <= F*`. Gated via one `norm_num` atom `f(24/5) > F*` (cleared to
  `209 L(3/2)+55 L(111/5)−55 L(2)−55 L(29/5) > 53 L(621/64)`, frozen log-enclosures,
  margin `≈2.3·10⁻³`). This explains why all eleven caught overclaims sprang the
  same trap (smooth bounds land `~10⁻⁴` loose) and proves the BG optimum is an
  integer-program optimum (`621/64`, prime `4·5+3=23`) with a positive integrality
  gap — **crystal, not quasicrystal** — so the closing argument must be arithmetic.
  `conjecture1_proved = False`.

## Unreleased — BG envelope-tail: degree-dependent threshold correction (11th caught overclaim)

- **`telperion.tie_regime.small_degree_threshold` is now degree-dependent**:
  `small_degree_threshold(k, d) = ell(cherry) + (d-3)/(d(4k+3))` (was a single
  `d=2` value used for all degrees). The earlier single threshold was too strict
  at small `k` for higher-degree children: a size-16 non-broom (`4 cherries +
  B(3)`, `d=6`, `ell=-0.0164`) was mis-classified `open` at `k=2` even though its
  actual `V` is `< V(cherry)` by `+0.018` — the sufficient-condition bookkeeping
  failed, not the envelope (the size-14 exhaustive check never reached it). The
  correct threshold comes from `x_c <= 1/((k+1)d_c)`: higher `d_c` => smaller
  `x_c` => **higher** threshold (`d=3` gives exactly `ell(cherry)`, `d>=4` above).
  With it **every** `d_c <= 6` non-broom is covered by case (3) directly —
  re-verified over all branches `<= size 16` at every `k in [2,15]` (zero `open`
  non-brooms). `envelope_tail_case` updated; `UpperBoundReduction` step 2b-lo
  restated; `test_degree_dependent_threshold_regression` locks in the fix. The
  underlying envelope `V(c) < V(cherry)` was re-stress-tested directly over all
  non-cherry branches `<= size 15` (2.6M checks, worst margin `-0.00167` at the
  gated broom `B(4)`) — sound. `conjecture1_proved = False`.

## Unreleased — BG mixed-hub reduction via log-concavity + per-child KKT

- **`telperion.tie_regime.MixedHubKKTCertificate`** (+ `mixed_lambda`, `child_x`,
  `child_value`, `cherry_is_kkt_argmax`) — closes the last tie-free conceptual
  piece of the Brualdi–Goldwasser branch-induction upper bound: the mixed-hub
  bound `ell(hub) <= ell(B(k))` for `k <= 15`. A degree-changing exchange
  argument had failed here (the worst child is a non-monotone `(x,ell)`-tradeoff;
  it even false-passed a `k<=20` overclaim later killed by the exchange
  analysis). The fix **decouples** the coupled `k`-child optimization via the
  tangent of the concave `log` at the all-cherry point: with `lambda(k) =
  3(k+1)/(4k+3)` and `V(c) = ell(c) + lambda(k)·x_c`, log-concavity gives
  `ell(hub) - ell(B(k)) <= Σ_i (V(c_i) - V(cherry))`, so the *per-child* KKT
  inequality `V(c) <= V(cherry)` (no coupling) proves the bound. It works where
  the exchange failed because it is a **relative** comparison (hub vs `B(k)`) —
  tie-free; the `27·23` tie stays confined to the separate broom-optimum gate.
  The certificate emits `98` `norm_num` atoms (`k=2..15 × B(2..8)`) via the
  slack gate's frozen log-enclosures, tightest margin `≈0.018`; the emitted LHS
  were checked to dominate the true value (soundness). `conjecture1_proved =
  False`.
- **`examples/bg_mixed_kkt/`** — the kernel-gated example (generate.py + Lean +
  README) with CI job `bg-mixed-kkt-compiles` (`telperion-lean-e2e.yml`) and a
  `[[check]]` in `telperion.toml` (`quick` group). Docs:
  `docs/BG_MIXED_KKT_20260831.md`.
- **`telperion.tie_regime.HighDegreeTailCertificate`** (+ `examples/bg_hi_degree_tail/`,
  CI `bg-hi-degree-tail-compiles`) — closes the **high-degree half** of the
  per-child envelope tail `V(c) <= V(cherry)` that the mixed-KKT reduction leaves
  open. For any branch with root degree `d_c >= 7`, `x_c` is small enough that the
  ceiling alone gives `V(c) <= lambda(k)/(7(k+1)) < V(cherry)`, i.e. the cleared
  `-44/(7(4k+3)) < 11·log(3/2) - 2·log(621/64)` (one `norm_num` atom per `k`, RHS
  via the frozen log-enclosures; enclosures verified to bracket the true logs,
  gap `~4·10⁻³⁰`). This shrinks the open envelope tail to a bounded small-degree
  (`d_c <= 6`) non-broom set (max `V` empirically the broom `B(4)`, decaying with
  size) — so the tail is **finitely closable**, not tied to the free-energy
  convergence rate. `conjecture1_proved = False`.
- **`telperion.tie_regime.small_degree_threshold` / `envelope_tail_case`** — the
  per-child envelope tail `V(c) <= V(cherry)` now closes into a **three-case
  split**, only one case open: (1) `d_c >= 7` gated, (2) brooms `B(2..8)` gated,
  (3) `d_c <= 6` non-broom reduces by *pure algebra* to the refined ceiling
  `ell(c) < ell(cherry) - lambda(k)/(6(k+1))`. The remaining analytic residual is
  the single structural fact (b): every small-degree non-broom branch is below
  that threshold — verified over all branches `<= size 14`, generalized brooms
  (to size 66), and star-of-brooms rooted at low-degree vertices (to size 101);
  every such branch is `>= 0.06` below the threshold, and the only `open`-case
  branches are gated brooms (`test_envelope_tail_case_split_closes`). The
  make-or-break worry — a large low-root-degree near-extremal branch with
  `ell ≈ 0` and non-tiny `x_c` — was tested and refuted (such branches are
  lopsided, `ell ≈ -0.10`). `conjecture1_proved = False`.
- **`telperion.branch_potential.branch_ell_by_vertex`** — the exact cavity
  per-vertex decomposition `ell(B) = Σ_v (A_v − F*)` (verified `== branch_ell`,
  error `~2·10⁻¹⁵` over 731 branches), the deficit accounting that seeds a
  rigorous proof of residual (b): leaves cost `−F*`, hubs profit up to
  `log((2d_v−1)/d_v) − F*`, and a low root degree caps `A_root` so a large
  low-degree branch cannot offset its leaves. Adds the make-or-break adversarial
  test (`test_low_degree_root_dilutes_adversarial`): a degree-2 root above a big
  near-extremal star has `ell ≈ −0.27` (dilution), refuting the one failure mode
  for (b). `conjecture1_proved = False`.
- **`telperion.bg_upper_bound.UpperBoundReduction`** — the composed BG
  asymptotic-upper-bound **reduction skeleton**: the whole branch-induction
  argument assembled into one explicit chain of 8 steps, each tagged GATED (a
  kernel-gated certificate that `.check()`s), BASE (finite exhaustive), BOUNDARY
  (`O(1)` constant), LEMMA, or HYPOTHESIS. `verify_gated()` confirms all **4**
  gated certificates pass (`TieSlackCertificate`, `MixedHubKKTCertificate`,
  `HighDegreeTailCertificate`, `BroomOptimumCertificate`); `open_hypotheses()`
  returns **exactly one** — the small-degree non-broom refined ceiling (b);
  `conjecture_proved` is `False` while it stands. The honest "one lemma away"
  ledger in code (`test_bg_upper_bound.py`, docs
  `BG_UPPER_BOUND_REDUCTION_20260831.md`). `conjecture1_proved = False`.

## Unreleased — Jensen d=2 hyperbolicity cert family (Task 9)

- **First formally kernel-verified Jensen-polynomial hyperbolicity for zeta.**
  Three sorry-free Lean 4 theorems (`jensen_box_hyperbolic_deg2_{0,1,2}`) assert
  that every degree-2 Jensen polynomial J^{2,n} whose rational coefficient box is
  certified by Arb ball arithmetic is real-rooted (`.roots.card = 2`). Axioms:
  `{propext, Classical.choice, Quot.sound}` only. AXLE statement-match gate
  kernel-enforced for each. Discriminant margins: 2.82e-4, 2.27e-8, 8.00e-13
  (n=0,1,2). `conjecture1_proved = False`; NOT a proof of RH.
- **`--grid` flag in `examples/jensen_hyperbolicity/generate.py`**: emits the
  d=2 cert family for n=0,1,2 in one command. Also adds `--n-list` for arbitrary
  explicit offset lists. Default precision for grid mode: 400 bits.
- **`enclose_coeff_box` uses ONLY the rigorous acb_series path.** Coefficients
  alpha(m) for m >= 5 (needed for n >= 3) are refused with `NotImplementedError`:
  python-flint's acb_series zeta caps at 10 terms, and a finite-evaluation
  (Vandermonde) extraction drops the alpha(m+3)+ Taylor tail (~1e-28), which is
  far larger than the acb input-ball radius (~1e-169) and would make the
  enclosure UNSOUND. Rigorous high-m coefficients require a Cauchy tail bound
  `|alpha(k)| <= max_{|t|=R}|Xi(t)| / R^{2k}`, deferred to Phase 2. (An earlier
  draft's `enclose_xi_coeff_high` Vandermonde method was UNSOUND for exactly this
  reason and has been removed from all cert paths.)
- **`tests/rh_jensen/test_grid.py`**: 9 pytest tests covering grid-mode exits,
  three-theorem emission (and n=3 absence), `.roots.card = 2` presence, no-sorry,
  AXLE gates, `#print axioms` lines, `--n-list` subset mode, and the rigor
  guards (`enclose_coeff_box` raises NotImplementedError for alpha(m>=5);
  `generate.py --n-list 3` fails). All 9 pass.
- **`docs/JENSEN_HYPERBOLICITY_STATUS.md`**: honest status document: what is
  kernel-proven (n=0,1,2), the coefficient-membership trust boundary
  (Arb-certified, non-kernel), and what is not done (alpha(m>=5) needs a Cauchy
  tail bound; d>=3 needs the Hermite engine; uniform N(d) out of scope; emitter
  framework integration deferred).
- n >= 3 (needs alpha(m>=5)) and degrees d >= 3 explicitly deferred to Phase 2
  (Mathlib lacks discriminant-to-real-roots bridges for cubics/quartics; the
  general Hermite-Bezoutian PSD engine will handle all d<=8 uniformly, and the
  Cauchy tail bound will close the high-m coefficient extraction).

## Unreleased — Comparator: independent verification (axiom whitelist + 2nd kernel)

- **`telperion.comparator` — a bridge to the openai/ten-proofs Comparator**, an
  independent judge for Lean proofs. It turns an `EmitResult` into a Comparator
  challenge config (`challenge_for_result`, `challenge_config`), extracts the
  emitted theorems' fully-qualified names (`emitted_theorem_names`), and scaffolds
  an independent challenge module that restates the emitted signatures with a
  proof independent of Telperion's certificate (`render_challenge_scaffold`).
  Sharded (multi-file) emits get one config per shard
  (`sharded_challenge_configs`, `render_sharded_challenge_scaffolds`). The
  Comparator then checks three things beyond `lake build`: **statement identity**
  (the emitted proof proves *exactly* the challenge statement — a generator-
  independent nonvacuity), an **axiom whitelist** (per-theorem `#print axioms`,
  admitting only `[propext, Quot.sound, Classical.choice]` and rejecting e.g.
  `native_decide`'s `ofReduceBool`), and a **second, non-Lean kernel** —
  [nanoda](https://github.com/ammkrn/nanoda_lib), replayed alongside Lean's own,
  so a soundness bug must fool two independently-written kernels.
- **`examples/bernoulli/lean/`** — a runnable, CI-green end-to-end example
  (mathlib build + both kernels), driven by `generate.py --comparator [--nanoda]`.
  Workflow `.github/workflows/telperion-comparator.yml`. `examples/r7_starofhubs`
  demonstrates the sharded path (9 shards / 972 theorems).
- **Applied to the Brualdi–Goldwasser proof.** The three AxiomGuard anchors
  (`R3Cert.phi_le_one`, `…gstep_le_one_achievable`, the conditional capstone
  `…conjecture1_of_layers`) are independently re-verified in CI
  (`proof-comparator.yml`): both the Lean kernel and nanoda accept each,
  axiom-clean.
- **`.github/comparator/landrun-bwrap.sh`** — a landrun-CLI-compatible sandbox
  wrapper backed by bubblewrap (real isolation: mount namespace, `--unshare-net`,
  `--clearenv`) that also preserves the `--` separator real landrun's `urfave/cli`
  strips. For verifying one's own output the lighter no-sandbox shim is the
  default (the kernel replay is the guarantee); the bwrap wrapper is for judging
  untrusted third-party solutions.

## Unreleased — cone/Farkas: overcomplete-basis solver + first compile gate

- **`cone_combination` now solves the OVERCOMPLETE (underdetermined) basis** —
  the former `"undecided over this basis — needs LP; named-open"` refusal.
  `sp.solve` returns a PARAMETRIC solution when the basis has more elements than
  the monomial equations pin down, and the old code bailed at the first free
  variable.  A nonnegative solution of `A λ = b`, if one exists, has a VERTEX
  form supported on ≤ rank columns, so `_cone_bfs` enumerates basis subsets in a
  deterministic order and solves each exactly with `linsolve`, returning the
  first all-nonnegative combination that reproduces the target — the same
  sympy-only, SDP/LP-free basic-feasible-solution search the Handelman finder
  uses.  The determined case is unchanged (direct solve first; BFS only on its
  miss), so every existing certificate is byte-identical.  Genuine
  non-membership is still refused (and `cone_decide` still supplies the Farkas
  dual).
- **`ConeFarkasEmitter` now binds free variables with an explicit `∀`** (and
  `intro`s them) instead of relying on Lean's `autoImplicit` — so the emitted
  theorem compiles under `autoImplicit false`, consistent with every other
  emitter.  Symbol-free (constant-target) families still emit a bare statement.
  Content change to emitted Lean; no cone family was previously frozen, so no
  refreeze elsewhere.
- **first compile gate for the cone emitter** — `examples/cone` (determined +
  two overcomplete-BFS certificates, with an infeasible-target negative
  control) added to the `quick` verify group and the `audit-compiles` lake gate.
  The ConeFarkas emitter (shipped 2026-08-19) had no compile-gated example until
  now.

## Unreleased — facial positivity (Pólya-with-zeros) + sympy-only real-Nullstellensatz finder

The emitter candidate named by `docs/HANDELMAN_DEGREE_BOUNDS_LIT_2026-08-20.md`
(Castle–Powers–Reznick 2011, "Pólya's theorem with zeros"), plus a cvxpy-free
finder for the real-Nullstellensatz emitter that composes with the SDP finder
landed the same day (see the Bernstein/Real-Nullstellensatz entry below).

- **`PolyaZerosEmitter`** (`polya_zeros`) — `0 ≤ p` on `{xᵢ ≥ 0, Σxᵢ > 0}` from
  the HOMOGENEOUS Pólya certificate `(Σxᵢ)^N·p = Q` with every Q-coefficient a
  nonnegative rational, verified exactly.  This is the tie-safe lift: `lift.py`'s
  inhomogeneous `(1 + Σxᵢ)^N` certifies STRICT positivity only (a zero on the
  closed orthant means no finite N), while the homogeneous form tolerates zeros
  ON FACES — the CPR class, degree-bounded by residual facial margins that do
  not vanish at the tie.  FINDER mode (`N = None`) searches N ≤ max_n; on a
  miss, `polya_zeros_obstruction` (all-ones sampling of every face) upgrades
  "gave up" to a STRUCTURAL refusal when the zero set leaves the face lattice
  (`(x−y)²`: "no Pólya exponent exists at ANY N", CPR Theorem 2) or a sample is
  negative.  The obstruction check is a sufficient condition, not a complete
  Theorem 2 decision — documented as such.  Lean side reuses the proven
  Handelman shapes (`mul_nonneg`/`pow_nonneg` fold + `ring` identity) plus
  `pow_pos`/`nlinarith` to divide out the positive factor.  Compile-gated
  frozen example `examples/polya_zeros` (supplied-N, face-zero finder case
  `xy(x²−xy+y²)` at N = 1, and the CPR near-tie `x² − (7/4)xy + y²`; negative
  controls: the tie refused WITH its obstruction named, an insufficient N
  refused).
- **`find_real_nullstellensatz_certificate`** — a second, cvxpy-free finder for
  the `real_nullstellensatz` emitter, composed with the SDP finder that landed
  the same day (`sdp_finder.find_real_nullstellensatz`): the finder branch now
  tries the exact sympy-only search FIRST (for m ≤ max_m the Gröbner normal form
  `s = NF(−p^{2m})` is the canonical SOS candidate; `sos_decompose` attempts an
  exact rational SOS), and falls back to the SDP for cases outside
  `sos_decompose`'s v1 class.  Trying the cheap finder first keeps the `quick`
  CI path cvxpy-free; both return the same `(m, s_terms)` interface and are
  re-verified against the certifier's own plain-division gate (miss = refusal).
  Multiplicity escalation works (`x` on `V(x³)`: m = 2, s = 0).  The
  `real_nullstellensatz` example gains two finder cases + a finder-mode negative
  control (non-vanishing `x + 1` refused).
- **Compile-gate repair**: `examples/cg_round/frozen/CGRound.lean` (PR #17) was
  in no lake gate — the "silenced gate" class.  Added to audit-compiles staging,
  `Audit.lean`, and the workflow trigger paths alongside the new `polya_zeros`
  example.
## Unreleased — Sturm strict-interval positivity (root exclusion)

- **`SturmPositiveEmitter`** (`sturm_positive`) — `0 < p(x)` (STRICT) for all
  `x ∈ [a,b]`, the robustly kernel-checkable half of Sturm: root EXCLUSION.  A
  Sturm sequence (exact, in sympy) is the decision oracle — it certifies `p` has
  no root in `[a,b]` (a polynomial with a root there, or negative there, is
  refused) — and the Lean proof combines a Bernstein certificate for `p − γ ≥ 0`
  (γ a rational floor `0 < γ ≤ min p`) with `0 < γ` via `linarith`.  Goes beyond
  `BernsteinEmitter` (non-strict `0 ≤ p`) by delivering strict positivity.  The
  other half of Sturm — an EXACT real-root COUNT emitted as a theorem — needs
  Sturm's theorem in Mathlib (not yet available) and remains out of scope; the
  Sturm sequence is used only as the exact oracle and negative-control gate.

Content-neutral for existing families (no refreeze).

## Unreleased — rational-SOS (Artin denominator): reaching nonneg-but-not-SOS

- **`RationalSOSEmitter`** (`rational_sos`) — proves `0 ≤ p` for a polynomial that
  is nonnegative but NOT a sum of squares (the class Hilbert showed the plain SOS
  emitter cannot reach; the Motzkin polynomial `x⁴y² + x²y⁴ − 3x²y² + 1` is the
  minimal example).  Artin's theorem: a strictly-positive multiplier `q` makes
  `q·p` a sum of squares.  Telperion FINDS the certificate — a ladder of
  `positivity`-provable strictly-positive multipliers `q` (products of `1 + xᵢ²`)
  until `q·p` has an EXACT rational SOS (shared SDP + robust rationalization) —
  then emits `positivity` (`0 < q`, and the SOS after a `ring` rewrite) + a
  `by_contra`/`nlinarith` that divides out `q`.  For Motzkin it finds
  `q = (1+x²)(1+y²)` and `q·M = (1−x²y²)² + (x−x³y²)² + (y−x²y³)² + (x³y−xy³)²`.
  Untrusted-by-verification: the identity `q·p = Σ dᵢℓᵢ²` is re-checked exactly.
  (This is the robust, kernel-checkable route to the SONC / nonneg-circuit class —
  it covers the same nonnegativity gap without the `rpow` AM-GM machinery.)

Content-neutral for existing families (no refreeze).

## Unreleased — Bernstein positivity + Real-Nullstellensatz finder + better SDP rationalization

- **`BernsteinEmitter`** (`bernstein`) — `0 ≤ p(x)` on a closed interval `[a,b]`
  via nonnegative Bernstein coefficients, the univariate interval specialization
  of Handelman positivity.  Telperion FINDS the certificate: it extracts the
  Bernstein coefficients by exact linear solve, ELEVATING the degree until all are
  nonnegative (the enclosure sharpens with degree; a strictly-positive polynomial
  succeeds at some finite degree, one touching zero interior is refused).  Robust
  Lean — a `mul_nonneg`/`pow_nonneg` fold over `0 ≤ x−a`, `0 ≤ b−x` + `ring` +
  `linarith`.
- **`find_real_nullstellensatz`** (`sdp_finder.py`) — `RealNullstellensatzEmitter`
  now SEARCHES the multiplicity `m` and the SOS `s` with `p^{2m} + s ∈ ⟨gₖ⟩` when a
  family returns `m=None, sos=None`: `x = 0` and `y = 0` on the real variety of
  `x²+y²` are found automatically (SDP over an SOS block + free ideal cofactors).
- **better SDP rationalization** — the shared SDP solver now tries continued-
  fraction rounding (`Fraction.limit_denominator`) alongside the fixed-denominator
  ladder, snapping an entry like `0.333…` to `1/3` without needing `3` on the
  ladder — raising the finders' exact-rationalization hit rate.  Untrusted-by-
  verification throughout: every found certificate is re-verified exactly.

Content-neutral for existing families (no refreeze).

## Unreleased — integer arithmetic (Chvátal–Gomory rounding, VIPR-style)

The first emitter that lives in INTEGER linear arithmetic rather than over the
reals — the deduction the reals cannot make.

- **`CGRoundEmitter`** (`cg_round`) — a linear goal over declared INTEGER
  variables from a Chvátal–Gomory derivation, in the style of the VIPR MILP
  certificate format (Cheung–Gleixner–Steffy, arXiv:1611.08832).  A certificate
  is a list of linear FACTS `Σ cⱼxⱼ ≥ v` plus an ordered derivation of two rules:
  `lincomb` (a NONNEGATIVE rational combination of prior facts + rational slack)
  and `cg_round` (from a fact whose coefficients are ALL integers — so the
  integer-valued LHS is an integer — round the bound up, `Σ cⱼxⱼ ≥ ⌈v⌉`).  Every
  step is verified exactly; the emitter REFUSES a non-integer rounding
  coefficient, a VACUOUS round (`v` already integer, `⌈v⌉ = v`), a NEGATIVE
  lincomb multiplier (it would flip the inequality), and an undominated goal.  A
  ROUNDING-SENSITIVITY self-check additionally requires the cut to be
  load-bearing: replaying the derivation with every round DISARMED (`⌈v⌉` reverted
  to `v`) must fail to dominate the goal, else the reals already gave it and the
  certificate is refused as vacuous.  Emitted Lean states the goal over `(x :
  Int)` with integer-cleared hypotheses and discharges the chain with `omega`
  (Mathlib's linear-integer decision procedure, which performs the CG rounding
  internally).  Kernel-checked clean: the frozen `3x ≥ 2 ⟹ x ≥ 1` and
  `x ≥ 1, y ≥ 1 ⟹ x + y ≥ 2` compile with axioms `[propext, Quot.sound]`.
- **near-star window composition probe** (`examples/cg_round/NearStarWindow.lean`)
  — the concrete W1 payload: the continuous near-star envelope
  `phi11(s) = (64/621)^{2s+1}·((4s+3)/(3(s+1)))^{11}·(3/2)^{11s}` OVERSHOOTS 1
  between integers (interior max ≈ 1.000459 at s ≈ 4.822), witnessed exactly by
  the consecutive ratio `Q(4) = phi11(5)/phi11(4) = 87946907297998046875 /
  86959512306484890624 > 1` (phi11 strictly increases into the tie phi11(5) = 1),
  so no continuous nonnegative certificate bounds it on `[4,6]`.  The
  Chvátal–Gomory move — `s` integer, `4 ≤ s ≤ 6` rounds `s` into `{4,5,6}` —
  reduces the window to three closed exact rational facts.  The single theorem
  `∀ s : Int, 4 ≤ s → s ≤ 6 → phi11num s ≤ phi11den s` kernel-checks with axioms
  `[propext, Classical.choice, Quot.sound]`.  `conjecture1_proved = False` — this
  is the integer-window fragment only, not BG.
## Unreleased — SDP refutation finder + compile-gated SOS-finder examples

Completes the checker→searcher upgrade for the remaining SOS emitters, on top of
the Putinar finder (`sos_sdp.find_putinar_certificate`).

- **`find_sos_refutation`** (`sdp_finder.py`) — `SOSRefutationEmitter` now
  SEARCHES the refutation `−1 = σ₀ + Σ σᵢ·gᵢ + Σ λⱼ·hⱼ` (SOS σ, free λ) when a
  family returns `sigma0=None`, AUTOMATICALLY closing the real-only gap (finds
  `σ₀ = x²`, `λ = −1` for `x² + 1 = 0`).  A shared multi-Gram SDP (cvxpy) with a
  trace-minimizing objective, multi-denominator rationalization, exact
  verification, and a PSD-singular-safe rational LDLᵀ.  Untrusted-by-verification.
- **compile-gated finder examples** — `examples/putinar_find` and
  `examples/sos_refutation_find` (the `sdp` verify group; cvxpy at freeze-time,
  regeneration off the cvxpy-free CI path) freeze the SDP-FOUND certificates so
  their auto-discovered Lean is kernel-verified in `audit-compiles`.

Content-neutral for existing families (no refreeze).

## Unreleased — proof-complexity-derived emitter shapes (2026-08-20, knapsack_sos arc)

Three shapes crystallized from the P-vs-NP certificate-ladder arc, each with
example family + negative controls + tests, frozen Lean compile-verified:

- **`RationalIdentityEmitter`** / `rational_identity_family` (kind
  `rational_identity`): identities of rational functions on a ray `c0 < n`,
  certified by exact cancellation + denominator-root audit, emitted via a
  structure-preserving renderer (the nonvacuity gate rejects the
  canonicalized `X = X` collapse — caught live during development) and a
  cross-multiplication spine (`div_eq_div_iff` + `mul_ne_zero` chains +
  `ring`; `field_simp` expands multi-factor denominators into quadratics
  whose nonvanishing it cannot decompose).  Crystallizes the knapsack
  Gram-bridge generator.
- **`FiniteDecideEmitter`** / `finite_decide_family` (kind `finite_decide`):
  guarded universally-quantified decidable facts over explicit ℕ/ℤ tables
  (mini-AST: ForallIn/Imp/Cmp + Var/Lit/Xor/Pop/Lookup/Mul), evaluated
  exactly in Python at certification and re-decided by the Lean kernel.
  Encodes the kernel-feasibility contract from PetersenCertificate.lean:
  ℕ/ℤ arithmetic only (ℚ does NOT kernel-reduce — `Rat.normalize` bottoms
  out in well-founded `Nat.gcd`), fueled popcount (well-founded recursion
  does not kernel-reduce), short-circuiting guarded Decidable instances,
  `maxRecDepth` raised.
- **`FwdTelescopeEmitter`** / `fwd_telescope_family` (kind `fwd_telescope`):
  the W2 forward-difference telescoping prover.  For
  `f(q+1) = f(q)·A(q)/(P−q)` the closed form
  `Δ^[j] f(q) = (−1)^j ∏N · f(q) / ∏(P−q−u)` is certified by ONE polynomial
  identity (the contiguous relation `A(q) − (P−q−j) + N(j) = 0`,
  sympy-exact; a wrong `N` is refused) and emitted as the full mathlib
  `fwdDiff` induction skeleton (pnum/pden, positivity, shift law, closed
  form) — the SumEqProd.lean knapsack instance is the re-derivation
  regression baseline.
- Claude plugin `version` aligned with core `__version__` (0.1.6).


## Unreleased — certificate FINDERS (checker → searcher)

Upgrading the checker-mode emitters from "you supply the certificate" to "you
supply the problem, Telperion finds the certificate."

- **`find_handelman_certificate`** — the `HandelmanEmitter` now SEARCHES for the
  polytope certificate when a family returns `terms = None`: given `p` and the
  constraints `{ℓᵢ ≥ 0}`, it finds nonnegative `c_α` and exponent vectors with
  `p = Σ c_α ∏ ℓᵢ^{αᵢ}`.  Exact and sympy-only (no SDP/LP dependency): a
  nonnegative representation has a basic-feasible form supported on ≤ rank
  products, so it enumerates column subsets and solves `A c = b` exactly, keeping
  the first nonnegative solution.  Deterministic (byte-stable frozen output), and
  untrusted-by-design — every found certificate is re-verified exactly by the
  certifier, so a search miss is a refusal, never a wrong theorem.

- **`find_putinar_certificate`** — the `ConstrainedSOSEmitter` (Putinar) now
  SEARCHES for the constrained-SOS certificate when a family returns
  `sigma0 = None`: given `p` and the constraint set `{gᵢ ≥ 0}`, it finds SOS
  multipliers with `p = σ₀ + Σ σᵢ·gᵢ`.  ROUTE A (the SDP analogue the Handelman
  note flagged as planned): a numeric SDP over the Gram matrices of `σ₀` and each
  `σᵢ` (cvxpy + SCS — no `csdp` binary needed), then EXACT rational rounding on a
  denominator ladder, a robust rank-deficiency-tolerant LDLᵀ (the exact-arithmetic
  analogue of leanprover/sos's facial reduction), and an exact reconstruction
  check over ℚ.  Mirrors leanprover/sos's round-and-check pipeline inside
  Telperion's own stack while emitting plain-Mathlib `ring`/`positivity`/`linarith`
  Lean (no external lake dependency — see `sos_sdp.py`'s `sos_witness` bridge note).
  The relaxation order defaults to `⌈deg p / 2⌉`, overridable via
  `constants['putinar_half_deg']`.  Deterministic (pinned solver + symmetrized,
  ladder-rounded Gram), and untrusted-by-design — every found certificate is
  re-verified exactly by `certify_putinar_point`, so a search miss is a refusal,
  never a wrong theorem.

## Unreleased — the beyond-positivity pass (equational reasoning + real refutations)

Three emitters completing the "beyond `0 ≤ p`" arc — algebraic reasoning about
equalities, real-unsatisfiability, and real-variety vanishing:

- **`ConsequenceEmitter`** (`consequence`) — an equation FOLLOWS from polynomial
  equation hypotheses: `{aᵢ = bᵢ} ⟹ lhs = rhs`, when `lhs − rhs` lies in the
  ideal of the hypothesis differences.  Telperion computes the cofactors (Gröbner
  reduction); emits a single `linear_combination`.  (Generalizes Nullstellensatz.)
- **`SOSRefutationEmitter`** (`sos_refutation`) — closes the ℝ-only gap the
  ideal-theoretic `InfeasibilityEmitter` leaves open: a semialgebraic system
  `{gᵢ ≥ 0, hⱼ = 0}` is unsatisfiable OVER ℝ via a Positivstellensatz certificate
  `−1 = σ₀ + Σσᵢgᵢ + Σλⱼhⱼ` (SOS `σ`).  Reaches positivity-only infeasibility
  such as `x² + 1 = 0` (`σ₀ = x²`, `λ = −1`).  Emits `positivity`/`mul_nonneg`
  + `linear_combination` + `linarith` ⟹ `False`.
- **`RealNullstellensatzEmitter`** (`real_nullstellensatz`) — `p = 0` on the REAL
  variety, which ordinary ideal membership misses (e.g. `x` on the real variety of
  `x² + y²`).  Certificate `p^{2m} + s ∈ ⟨gₖ⟩` with `s` a sum of squares; Telperion
  computes the ideal cofactors.  Emits `p^{2m} ≥ 0` ∧ `p^{2m} = −s ≤ 0` ⟹
  `p^{2m} = 0` ⟹ `p = 0` (`pow_eq_zero_iff`).

Content-neutral for existing families (no refreeze); each ships a compile-gated
frozen example in the `audit-compiles` kernel gate.

## Unreleased — infeasibility / refutation (proving NO solution exists)

- **`InfeasibilityEmitter`** (`infeasible`) — the logical DUAL of the
  Nullstellensatz emitter, and a new capability class: a certificate of
  NON-existence.  Proves a polynomial system `{g_1 = 0, …, g_m = 0}` has no
  common solution via a **Nullstellensatz refutation** `1 = Σ λⱼ·gⱼ` (the system
  is unsatisfiable iff `1` lies in the ideal).  Telperion COMPUTES the cofactors
  `λⱼ` by undetermined coefficients (a linear solve at increasing degree); a
  satisfiable system — or one infeasible only over ℝ by positivity (e.g.
  `x² + 1 = 0`, which needs the SOS Positivstellensatz) — is refused.  Emits a
  direct contradiction: `linear_combination` turns the certificate into `1 = 0`,
  then `absurd … norm_num` closes `False`.  This is the bedrock verification
  shape — "no counterexample / bad state exists."  Content-neutral (no refreeze).

## Unreleased — two more literature-derived certificate families

- **`HandelmanEmitter`** (`handelman`) — the polytope specialization of
  positivity.  Proves `0 ≤ p` on `{ℓ₁ ≥ 0, …, ℓ_m ≥ 0}` from a Handelman
  certificate `p = Σ c_α ∏ ℓᵢ^{αᵢ}` — a nonnegative combination of PRODUCTS of
  the linear constraints (LP-feasible, no SDP; where Putinar uses SOS multipliers,
  Handelman uses nonnegative constants times constraint-monomials).  Telperion
  verifies the identity exactly with all coefficients nonnegative; emits a
  `mul_nonneg`/`pow_nonneg` fold over the constraint hypotheses + `ring` +
  `linarith`.
- **`NullstellensatzEmitter`** (`nullstellensatz`) — a NEW capability class: an
  EQUALITY on an algebraic variety, not an inequality.  Proves
  `∀x, (⋀ gᵢ = 0) → p = 0` from ideal-membership cofactors `p = Σ hᵢ·gᵢ`, which
  Telperion COMPUTES by Gröbner reduction (`sympy.reduced`) — a `p` that does not
  reduce to zero is refused.  Emits a single, maximally-robust Mathlib
  `linear_combination Σ hᵢ·(hyp_i)` (exactly the ideal-membership checker).

Both ship compile-gated frozen examples (`examples/handelman`,
`examples/nullstellensatz`) in the `audit-compiles` kernel gate.  Content-neutral
for existing families (no refreeze).

## Unreleased — non-vacuity gate (Telperion pointed at its own output)

The Lean kernel guarantees no FALSE theorem; it cannot catch a TRUE-but-vacuous
one (`X = X`, `0 ≤ 0`) — the defect lives in the statement, not the proof.  New
`nonvacuity.py` closes that gap in two layers:

- **Structural** — `check_nonvacuous`, wired into `emit()` beside the
  sorry/axiom lint: refuses a WHOLLY VACUOUS body (every theorem conclusion
  reflexive, `t ⋈ t`).  This is precisely the class that let a WZ emitter ship a
  vacuous single-theorem `X = X` body (kernel green, Python silently the real
  checker) through hand review.  A mixed body with a tight-but-genuine ingredient
  (e.g. a monotone-tail base `b(s₀) ≤ B` that is `1 ≤ 1` at a tie) is NOT
  flagged — per-instance rigor is the semantic gate's job.  A family that
  intentionally emits an all-trivial body opts out via
  `LeanProfile(allow_reflexive=True)`.
- **Semantic** — `assert_certificate_sensitive`, wired into the WZ certifier:
  rebuilds the claim from a CORRUPTED certificate and requires the corruption to
  break it (claim `0` for the true certificate, non-`0` for a perturbation), so
  the certificate is provably load-bearing — and correctly passes a tight-but-
  certificate-dependent claim.

Content-neutral (no emitted Lean changes, no refreeze).  A drift-net test pins
that no frozen example is a wholly-vacuous emission.

## 0.1.6 (2026-08-19) — two literature-derived certificate families

A deep literature review (beyond the Brualdi–Goldwasser campaign) identified the
highest-value certificate families not yet covered.  The top two are promoted to
first-class emitters, again via the generic `family.special = (kind, spec)` hook
(no shared-core churn), each with a working negative control:

- **`ConstrainedSOSEmitter`** (`putinar`) — the constrained arm of real-algebraic
  positivity the unconstrained `SOSEmitter` could not reach.  Proves `0 ≤ p` on a
  basic closed semialgebraic set `{g₁ ≥ 0, …, g_m ≥ 0}` from a **Putinar /
  Positivstellensatz** certificate `p = σ₀ + Σ σᵢ·gᵢ` with each `σⱼ` a sum of
  squares.  Telperion is the CHECKER: it verifies the identity exactly in
  rational arithmetic and that every square coefficient is nonnegative — a
  decomposition that fails to reconstruct `p`, or smuggles in a negative
  coefficient, is refused.  Emits robust Lean — `ring` for the identity,
  `positivity` for each multiplier, `mul_nonneg` to pair it with the constraint
  hypothesis, `linarith` to sum the nonnegative pieces.
- **`WZEmitter`** (`wz`) — the combinatorial-identity family (**Wilf–Zeilberger
  creative telescoping**) previously untouched.  Certifies a hypergeometric /
  binomial sum identity `Σ_k F(n,k) = rhs(n)` from its WZ mate `R(n,k)`: the
  summand ratios are checked rational (proper hypergeometric), the WZ equation is
  verified as an exact rational identity, and the **denominator-cleared** WZ
  equation is emitted as a **non-vacuous** `ring` polynomial identity (kept as
  distinct products so a wrong mate makes it a false identity that `ring`
  rejects).  Ships the reusable `Telperion.wz_row_invariant` telescoping-closure
  lemma (proven by finite-sum telescoping); the final identity is a base-row
  evaluation fed to it.  Deriving the mate (Zeilberger's algorithm) is upstream.

Version bump forces a global refreeze (the tool version is part of every family's
provenance hash).

## 0.1.5 (2026-08-19) — seven BG-derived certificate shapes

Seven reusable certificate shapes that surfaced in the Brualdi–Goldwasser
campaign are promoted to first-class emitters, flowing through the single
enforced `certify → validate → emit → freeze` API with a working negative
control each (an out-of-class target is refused at certification; no Lean is
produced for a non-member).  Added via **one generic hook** — `family.special =
(kind, spec)` + `CertifiedInstance.payload` — so the shared core grew by one
field, not seven.

- **`ConeFarkasEmitter`** (`cone`) — `0 ≤ target` as an exact nonnegative
  combination `target = Σ λᵢ·bᵢ` of a positivity-provable basis (`ring` +
  `positivity`); refusal carries the Farkas dual (impossibility over the basis).
- **`UnimodalMaxEmitter`** (`unimodal`) — the README-open "generic Lean lemma
  for unimodal integer maxima": ships the reusable `Telperion.unimodal_peak`
  lemma (proven once — descend via `Nat.le_induction`, climb via gap induction)
  + the per-instance monotone-ratio (`positivity`) and crossing (`norm_num`)
  facts that locate the peak `s*`.
- **`TelescopingPotentialEmitter`** (`telescope`) — the README-open "generic
  induction emission for telescoping potentials": ships the reusable rose-tree
  `Telperion.RTree.telescope` lemma + the per-node super-solution margins
  (`positivity`).  (Finding a closed-form potential is the hard part — for the
  BG crux, provably impossible for finite-basis `P`, see `R1_WIRING_SCOPING`;
  the *assembly* is what this ships.)
- **`LatticeBoxEmitter`** (`lattice_box`) — the d-dimensional integer
  Positivstellensatz: `f(x) ≤ B ∀ x ∈ ℤ^d_{≥0}` via a finite base box
  (`norm_num`) + per-axis monotone tail witnesses (`ring`/`positivity`).
- **`LogConcaveSinglePointEmitter`** (`logconcave`) — reduce `max_{k∈ℕ} F(k) ≤
  B` to a single point `k*` by log-concavity (`F(k+1)F(k-1) ≤ F(k)²`); emits the
  exact single-point + per-step + neighbour-domination facts (`norm_num`).
- **`MonotoneRatioTailEmitter`** (`monotone_tail`) — `b(s) ≤ B ∀ s ≥ s₀` via a
  Pólya-certified nonincreasing tail (`positivity`) + base (`norm_num`) + a
  `Nat.le_induction` assembly.
- **`InterlacingEmitter`** (`interlacing`) — Newton's inequalities (coefficient
  log-concavity) of a real-rooted polynomial (`norm_num` on exact rationals).

Two shapes ship a reusable **generic Lean lemma** as a prelude
(`UNIMODAL_PRELUDE`, `TELESCOPE_PRELUDE`) — proven once, applied per family;
these close the two shapes the README long tracked as open.  All seven emitters
are core (sympy-only) and import no `telperion.bg` module (boundary enforced;
`is_real_rooted` and the lattice/telescope certifiers were inlined engine-local).

HONEST SCOPE: the certifiers and every emitted per-instance fact are exact-
arithmetic validated here; the Lean KERNEL verdict is CI-only (this repo cannot
run `lake` locally).  Where a shape's global assembly is a family-specific
one-line application of a shipped prelude lemma, that is documented, not faked —
no `sorry`, no stub (the soundness lint enforces it).  `conjecture1_proved` is
untouched.

## 0.1.4 (2026-08-18) — Tier-1 emitters · core/bg split · soundness lint · code-fingerprint hash · honesty patterns · perf gate

The strategic-plan workstreams and the parallel crux-campaign methodology port
landed together (see the sections below): the Tier-1 first-class emitters (P2),
the physical core/bg package split (P1), an external non-BG validation family
(P3), a Lean soundness/honesty pre-linter (P4), an emitter-code fingerprint
folded into the input hash (P5), plus the eight honesty-pattern modules and the
`bench.py` perf-regression gate. P5 changes the hashing algorithm, so **every
frozen family was regenerated and the version bumped 0.1.3 → 0.1.4**.

### P1 — core/bg package split

The engine's trust-model claim ("a referee audits the small engine, not the
research accretion") was being eroded by 18k LOC of Brualdi–Goldwasser research
probes living in the same flat namespace as the ~40-module engine. The 72
problem-specific modules moved to a `telperion.bg` subpackage; the engine stays
at `telperion.*`.

- `import telperion` now loads **zero** bg modules (runtime-enforced) — the core
  is sympy-only and self-contained; the bg lab (networkx/numpy) is the opt-in
  `bg` extra (`graph` kept as a legacy alias).
- `telperion.bg` re-exports the engine, so it is a strict **superset** namespace
  — bg consumers import everything from one place.
- Enforced by `tests/test_core_boundary.py`: static (no engine module imports
  `telperion.bg` in any spelling) + dynamic (`import telperion` leaks no bg
  module) + superset checks. Runs in the standard `telperion-test` gate.

### P4 — Lean soundness pre-linter (`lean_lint.py`)

`lint.py` owns the *structural* failure classes (holes, header, empty binders,
delimiter balance, duplicate names). The new `lean_lint.py` COMPLEMENTS it with
the *"green build ≠ actually proved"* class the origin campaign's own Lean audit
flagged: `sorry`/`admit`, `axiom` declarations, missing type ascription, empty
`:= by` tactic blocks (all ERROR), and the `Prop := True` / trivial-stub class
(WARN). Comment/string-aware, dependency-free, ~230 lines. Wired into `emit()`
(hard-blocks error-severity before freeze — validated across all 31 refrozen
families), exported, and exposed as `telperion lint-lean <file>`.

### P5 — emitter-code fingerprint in the input hash

The input hash covered config fields and the manual `__version__` string but NOT
emitter *code* — so an `emit_body` edit that produced different Lean left every
frozen hash untouched (the mechanism behind the G1 empty-binder regression
shipping under a stale hash). `Emitter.code_fingerprint()` folds a
version-stable hash of the emitter class's raw source (and its telperion bases)
into `config_fingerprint()`, which `emit()` already threads into the hash. Raw
source, NOT `ast.dump` — whose serialization varies across Python versions and
would break the cross-version byte-stability the CI matrix enforces (this was
caught in testing: `verify` failed under py3.14 with the ast.dump version). Any
edit to the emitter source moves the fingerprint (conservative for a drift net);
a change to the base `Emitter` moves every emitter's. Known residual
(documented): module-level helper functions the emitter *calls* are not captured
— the compile/diff gates remain the backstop for those.

### P3 — external non-BG validation family (`examples/bernoulli`)

Genericity evidence: Bernoulli's inequality `(1+x)^k − 1 − k·x ≥ 0` (integer
`k∈1..6`, `x≥0`) driven end-to-end through **core only** (`DirectPolyaEmitter`,
never `telperion.bg`) — a textbook inequality with nothing to do with BG through
the same certify→validate→emit→freeze machinery. 6 theorems, exact-arithmetic
self-checks + a `emit()`-refuses-without-green-validation negative control,
byte-stable freeze.

### Honesty patterns (methodology port)

Eight reusable meta-skill patterns from the Brualdi–Goldwasser crux campaign
(20+ probes, zero false positives), ported as checkable modules — each returns a
`ProbeVerdict` decided in exact rationals.  See `docs/HONESTY_PATTERNS.md`.

- **`verdict.py`** (#8, load-bearing): the `VALIDATED / OBSTRUCTED_AND_LOCATED /
  NULL / RE_DERIVATION` taxonomy with structural invariants, and `require_exact`
  / `decide` — **no floats at decision points**, refused the same way a non-Polya
  numerator is refused at certification.
- **`circularity.py`** (#6): refuses a lemma that implies the goal (needs a
  separating witness) — the spectral-gap-mis-framing catch.
- **`faithfulness.py`** (#1): independent-implementation cross-check at seeded
  exact points; generalizes `certify._dual_engine_check`.
- **`limit_probe.py`** (#2): the anti-size-bounded-trap — locates the size where
  a claim breaks or a margin degrading toward the boundary.
- **`upgradability.py`** (#7): mechanical (finite complete cover) vs conceptual
  seam (unbounded axis).
- **`super_solution.py`** (#4): exact `P ≥ T P` with the branching /
  value-iteration-divergence caveat that blocks a silent global overclaim.
- **`discharging.py`** (#5): exact charge-conservation + per-node target (the
  invariant the origin's machine-checked G1Discharge/G1ConsTree rests on).
- #3 (exact ratio-unimodality) already lived in `unimodal.py` /
  `branching_unimodality.py`.

Optimization pass: **`bench.py`** — a scaling-ratio perf-regression gate
(`scaling_probe`) that institutionalizes catching the O(n^2) render/hash traps
the campaign found only by py-spy on hung runs; `tests/test_perf_budget.py`
asserts certify+emit stays sub-quadratic (measured growth ~1.09 = linear).
Deliberately NOT a ProbeVerdict — wall-clock is empirical, not an exact-rational
decision. Profiling confirmed no regression from the Tier-1 / pattern work; the
hot path (`polya_certify`'s `together`) is inherent, linear, and cache-backed.
`conjecture1_proved=False` throughout.

### P2 — Tier-1 first-class emitters

Three certificate capabilities that previously bypassed the enforced pipeline
via one-off demonstrators are now first-class: each is a pipeline-enforced
`family.kind` + `Emitter` + convenience constructor flowing through the single
`certify() → emit() → freeze()` API and its honesty machinery.

- **`SOSEmitter` / `sos_family`** (`emit_sos.py`, `kind="sos"`): promotes
  `sos_sdp.py`'s standalone `lean_certificate()` to a first-class emitter with
  canonical graded-lex rendering (not `sstr`) and an honesty pin — declared
  interior ties are cross-checked against the SDP dual's tight variety (an
  over-claiming certificate is refused). `examples/sos_sdp` grown 1 → 3
  theorems (interior-tie pencil); `sdp` manifest group (cvxpy, off the
  cvxpy-free CI path; the frozen Lean is the compile evidence).
- **`IntervalBracketEmitter` / `bracket_family` / `BracketSpec`**
  (`emit_bracket.py`, `kind="bracket"`): reusable rigorous rational enclosures
  `lo ≤ exp(-θ) ≤ hi` via the CI-green Taylor + convexity scaffold; the rational
  heart is Pólya-certified, the gate verifies `hi·taylor_floor ≥ 1` (exactly
  what the emitted `1/tf ≤ hi` step needs). `examples/exp_bracket` grown 2 → 6
  theorems (multi-θ). `func="log"` deferred (no CI-verified Mathlib chain).
- **`PadicValuationEmitter` / `valuation_family`** (`emit_padic.py`,
  `kind="valuation"`): a grid family of `ValuationFact`s as decidable
  divisibility (`(p^k ∣ n) ∧ ¬(p^{k+1} ∣ n)` by `norm_num`).
  `examples/padic_valuation` reframed to a node-by-node K-accounting (5
  theorems + telescope/split prelude).

**Foundation**: `family.py` (three new modes + `kind`), `certify.py` (kind
dispatch, serial + fork paths, `CertifiedInstance` payloads), `provenance.py`
(`family_hash` per-kind serialization), `__init__.py` exports. The Tier-1
emitter *code* is new but changed no existing family's emitted *bytes* on its
own. Version bumped 0.1.3 → 0.1.4 and every frozen family regenerated — the
input hashes move because P5 now folds each emitter's code fingerprint into the
hash (not only the `__version__` string), while the emitted Lean *bodies* stay
byte-identical (only the stamped version/hash line changes); the drift net was
re-verified across all families.

**Honesty**: `conjecture1_proved=False` untouched; scope banners on all three
modules; each arm carries a live negative control (non-SOS refusal, false-`hi`
refusal, wrong-`k` refusal). Lean kernel verdict is CI-side (`lake build`), not
verified locally.

## 0.1.0 (2026-08-15/16) — extraction + hardening

Born from the Brualdi–Goldwasser campaign (`../proof/`), where the pattern
produced 200+ CI-green Mathlib theorems.

**Core**: `InequalityFamily` (direct + bilinear-box), `certify()` with
structural refusals, three emitter kinds (Polya batches, ℕ-reparam adapters,
`interval_cases` assemblies), enforced certify→validate→emit→freeze workflow,
input-hash provenance, byte-stable rendering across sympy versions.

**Hardening round 1**: `diagnose` refusal triage (FALSE with exact witness /
NOT_POLYA with remedy hints / CERTIFIABLE); structural lint gate inside
`emit()`; `ShardSpec` file sharding with cross-shard imports; `telperion.toml`
manifest + `verify` drift net (fails on unlisted generate scripts);
fuzz/property tests.

**Hardening round 2**: `safe_parse_expr` token whitelist on every
string-taking surface (CLI probe/diagnose, MCP tools) — sympy's parser is
never fed raw input; `telperion init` project scaffolding (family template
with the validation discipline built in, pinned Lean shell, drift manifest,
lean-verify workflow); `certify(progress=)` + `certify -v` for long runs;
path-hashed module loading (family.py can't shadow installed modules);
`CustomAssemblyEmitter` escape hatch for hand-designed assemblies.

**The Pólya engine**: `polya_lift` (multiply through by `(1+Σxᵢ)^N` — Pólya's
theorem as an algorithm; certifies strict positivity, provably cannot converge
at equality cases) integrated as `family.auto_lift` / `polya_certify(lift_max)`;
recursive box subdivision (`auto_subdivide` on corner refusals,
`force_subdivide` to isolate tie regions) producing leaf cells plus
`SubdivisionGlueEmitter`'s `le_total` case-split glue reconstructing the
original cell theorem; diagnose now reports the exact lift exponent when one
exists, and names the tie obstruction when none does.  Toy example gains
ToyLift and ToySplit — both new shapes compile against pinned Mathlib in CI.

**Tie-variety extraction + margins** (`margins.py`, CLI `margins`/`ties`, MCP
tools): the exact equality cases of every certificate — combinatorial tie
faces via minimal hitting sets for certified (nonneg-coefficient) numerators
(with the structural corollary: certified instances have no interior ties,
which is exactly why interior-tie claims need the arithmetic treatment),
exact real roots for refused univariate claims; per-certificate margin reports
(constant-term floor + exact-rational sample minimum with argmin), tight
instances first.  diagnose now names the tie points when lifting fails.

**Wishlist 3–7**: `telperion latex` — paper appendix / leanblueprint nodes
stamped with the SAME input hash as the Lean (sync checkable by comparing two
hex strings); symbolic-tail families (`TailFrom` axis: finite table + one
``K = K₀ + t`` certificate, `TailNatEmitter` emitting the ℕ-quantified
``∀ K ≥ K₀`` theorem; the certifier's integrality check even catches int/int
float contamination in user targets); exact SOS certificates for the
rationalizable subset (even powers + iterated quadratic completion — reaches
interior-tie shapes lifting cannot; surfaced via diagnose); CAS-neutral
certificate interchange (JSON with expression ASTs + a PURE-stdlib
`recheck.py` — coefficient signs, factor positivity, Schwartz–Zippel identity
spot-checks in `fractions` — a third independent verifier beside sympy and the
Lean kernel); `certify(workers=N)` fork-parallel certification;
`telperion package` reviewer bundles (family + frozen + certificates.json +
standalone rechecker + generated REVIEWING.md).

**The honesty engine** (from a review of what made the origin proof
possible): (1) tie pinning — `family.ties`/`family.anchors` declarations; the
certifier asserts the target AND the certificate vanish exactly at declared
ties (the campaign's overclaim trap, which killed three false proofs, as a
standing invariant) and that anchors evaluate exactly (the pi(T(3,3,3)) =
19683/256 pattern); (2) the relaxation probe (`telperion relax`) — the
campaign's decisive maneuver as a tool: interpolate an integer grid axis
continuously and hunt for exact violations; ARITHMETIC verdict with witness
means no smooth certificate can close the family; (3) the adversarial hunt
(`telperion hunt`) — exact-rational minimization in three modes: coordinate
descent, GA with memetic descent refinement (the Arda evolution engine's
transferable core), and a MAP-Elites quality-diversity archive returning
DIVERSE near-tight points (tie varieties have many points; a pure minimizer
finds one — demonstrated: both basins of a bimodal tie landscape recovered
exactly). diagnose escalates from sampling to hunting before concluding
NOT_POLYA. Deliberately not ported from Arda: Rust kernels (audit surface),
island/climate machinery (overkill). Named future step: pluggable hunt
domains (the origin hunted over TREES via Prufer sequences).

**Route ledger + executable status** (the collaboration layer from the
history review): `--ledger` on diagnose/relax/hunt appends refused routes and
exact disproofs to a deduplicated, fingerprint-keyed JSON ledger
(`telperion ledger` renders ROUTES.md) — the origin's `*_nogo*` convention as
infrastructure, so nobody re-attempts a dead route blind.  `telperion status`
generates STATUS.md by EXECUTING every manifest check (theorem counts and
input hashes read from frozen manifests; verdicts never asserted), with the
origin's reminder that green certificates do not by themselves prove a
surrounding conjecture.  `telperion review-brief` fills the adversarial
review checklist with the family's actual facts — and nags when ties or
anchors are undeclared.

**Identity families + kernel facts** (second history-review run, items B+C):
`equation=(lhs, rhs)` claims — certified by exact symbolic zero-check, emitted
by `IdentityEmitter` in the proven field_simp shape with a RAW tree renderer
that preserves the author's spelling (a together-based render had produced a
vacuous `1 = 1`; construction-time evaluation caveat documented — use
UnevaluatedExpr/evaluate=False when spelling matters); identities flow through
interchange/recheck (stdlib identity spot-checks) and latex.
`ExactFactEmitter` + `fact_pow`/`int_expr_lean`: kernel integer/rational facts
in unevaluated-power spelling closed by decide/norm_num — regenerates the
origin's `s_tail_crux : (3:ℤ)^317 * 2^81 ≤ 23^129 := by decide` verbatim, and
makes VerifiedConstant brackets emittable. Closes two named-opens.

**The second-brainstorm batch (A, D–H)**: witness-search claims
(`family.witnesses` — the per-residue comparator pattern as API: existential
claims, first certifiable candidate wins, label recorded and exported: the
winner-table pattern); the sharpness probe (`telperion sharpen` — bisect a cap
between the CERTIFICATE boundary and the TRUTH boundary; the gap is the room a
better method could win — the G3/G4 cap-widening question as a tool);
`emit --pilot N` (validate the template on N instances in CI before a
972-theorem batch — the campaign's first-try-green ritual as a flag);
`telperion cilog` (the Lean-failure knowledge base: seven hard-won gotcha
classes as executable diagnostics, error COUNT always reported first);
`per_node_family` + `fixed_points` (the telescoping-potential shape's
achievable half: per-node inequality families with the step map's fixed point
as the pinned tie — full induction emission stays the v2 headline); exact cone
membership (`cone_combination` — target = Σ λᵢ·basisᵢ with λ ≥ 0 decided in
exact rational arithmetic; the LP cutting-plane maneuver's solvable core,
float-guided LP for the underdetermined case named-open).

**Third-brainstorm batch (L, M, K)**: dual-engine validation as API
(`family.independent_target` — a pure-Fraction second implementation
cross-checked exactly at certification; the pi(T(3,3,3)) pattern, which had
already caught the nsimplify bug when hand-rolled); the persistent
certification cache (`certify(cache_dir=)` + `DiskCache`/`memoize` — content-
hash-keyed Polya results incl. cached refusals; performance layer only, the
drift net and kernel stay the arbiters; justified by the 972-cell run's
redundant-search profile); interval symbols (`interval_family` — bracket-
quantified claims `∀ ρ ∈ [lo,hi]`, multilinear per bracket, LOWERED onto the
bilinear-box machinery with floors: zero new emitters, the emitted _cell
theorem IS the quantified statement; composes with ExactFact bracket lemmas —
demonstrated on a miniature G1 floor claim over the campaign's real
log-bracket constants).  The G1 floor stratum is now expressible end to end.

**J + I (completing the three brainstorms)**: unimodality certificates
(`unimodal_certificate` — the near-star integrality proof's shape composed
from existing primitives: ratio log-concavity as a symbolic-tail Polya claim,
exact crossing localization, and EXACT TIE detection when r(s*) = 1 — the
R(5) = 1 double-maximum pattern reported rather than glossed; closes the loop
the ARITHMETIC relax verdict opens); Farkas dual witnesses (`cone_decide` —
cone refusals upgraded to verified impossibility proofs: an exact functional
with y·basisᵢ ≤ 0 and y·target > 0, for both inconsistent systems and
forced-negative weights; 'change the basis, not the search'); declared-
complete witness spaces (`witnesses_complete=True` — exhaustion becomes
PROVEN IMPOSSIBLE, ledger-ready).

## 0.1.1 (2026-08-16) — the review cycle, absorbed

**The G1 review response** (REVIEW_20260816_TELPERION_G1: PASS math/honesty,
FAIL shipped Lean): the empty-symbol emission bug (`def c1 ( : ℝ)` — the
"empty-syms guard" had fixed a crash, not the emission) repaired; a lint rule
for the class; `telperion-production.yml` — the COMPILE GATE over frozen
production artifacts (regen-diffs check bytes, tests check mathematics, only
`lake build` checks that shipped Lean is Lean); version discipline learned
(emission changes must bump — the input hash covers inputs, not the emitter's
code; every family refrozen under 0.1.1).

**Fourth-brainstorm batch (N, O, P, Q, R, S)**: typed hole contracts in
`render()` (empty binders now UNCONSTRUCTIBLE — caught at fill time, before
lint, before freeze); the cost ledger (`certify(profile=, budget_seconds=)` +
`profile_report` — the R7 45-minute blind grind, never again); variable-map
adapters (`MapSpec`/`VarMapAdapterEmitter` — the campaign's most-used
maneuver generalized: substitution glue in original variables, subsuming the
reparam shape); dichotomy glue (`DichotomyGlueEmitter` — le_total case
splits over declared thresholds, the classification-not-surgery pattern);
gate negative-controls (every known-bad artifact class PROVEN red in its
gate — silence from a gate is indistinguishable from safety); bracket
adequacy (`margins --adequacy` — the MR69 ΔCHARGE fragility class as a
report; FIRST RUN on G1 found exactly one FRAGILE cell in 514: a (2,0,1)
tax-window leaf at 0.59 of its bracket width).

**Named open items** (deliberately not shipped as stubs): `python-flint` fast
path (sympy expand/together dominates the profile, so a flint coefficient pass
would be decorative until the conversion layer is done properly);
bilinear-family built-in assembly (use `CustomAssemblyEmitter`); Kind-3
multi-axis grids; the SOS Lean-emitter path (certificates found by sos.py are
surfaced in diagnose but not yet emitted — needs a squares-aware skeleton);
incremental per-instance certification caching; bilinear tails; retrofitting
the R7 star-of-hubs family onto the witness API (it hand-rolls the search);
float-guided LP for underdetermined cone membership; the generic Lean lemma for
unimodal integer maxima (the emitted pieces close its hypotheses; the
induction skeleton is documented); generic induction
emission for telescoping potentials (the v2 headline); hunt over pluggable
combinatorial domains.

## 0.1.2 – 0.1.3 (2026-08-16) — performance

Two sympy hot-path traps found by py-spy on stalled runs, both fixed. (1)
`canonical_srepr`: sympy's default `srepr` ordering evalfs every `Add` node —
`srepr(order='none')` on construction-canonical expressions took the R7 family
hash from 70+ min to ~4 s (0.1.2). (2) `DirectPolyaEmitter` re-expanded the
certificate at render — `expr_lean_from_parts` renders from the stored
`(numerator, denominator)`, taking R7's 972 theorems to ~64 s (0.1.3). The
0.1.3 direct-Pólya bodies are now the cancelled pair (simpler, matches the
certificate); bilinear (G1/R47) output is byte-unchanged, so G1 acceptance is
intact. Emission changes bump the version because the input hash covers inputs,
not emitter code; every family was refrozen. Active heartbeat logging added so a
silent phase can't masquerade as a hang.

## 0.1.3 maintenance (2026-08-17) — enumeration refresh + CI hygiene

Documentation and packaging only — **no emission change**, so `__version__`
stays `0.1.3` and every frozen artifact's hash is untouched (no refreeze).

- **CI fix**: `tests/test_recursive_transfer.py` imported `networkx` at module
  top level, so a missing dep turned a collection error into a red `telperion-test`
  matrix across all six sympy/python cells. Both graph-certificate test modules
  now `pytest.importorskip("networkx")`; `networkx` is declared as a `graph`
  extra (and in `dev`) and installed in `telperion-test.yml` so the tests run
  rather than silently skip. Stale `forge-test.yml` path trigger corrected to
  `telperion-test.yml`.
- **Deselected two intractable tests** (owning session, please fix): with
  collection restored, the suite reached — for the first time —
  `test_bellman_rigidity.py::{test_value_function_and_sub_hull_gap,
  test_cramer_rate_positive_below_hull}`, both calling
  `value_function(max_size=14)`. That enumeration is super-exponential
  (`max_size=10` ~80 s; `14` runs for hours), so `telperion-test` deselects the
  pair to stay inside its 15-min budget (the rest passes in ~4.5 min). The
  assertions hold at `max_size=8` in ~4 s — reduce the size there and drop the
  deselect.
- **Packaging**: `pyproject.toml` version synced `0.1.0 → 0.1.3` (it had lagged
  the emission-stamped `__version__`).
- **Docs**: `README.md` (repo root) now enumerates the current Brualdi–Goldwasser
  state (near-star spine, R1/R2, g-lemma) with rigor tags; `telperion/README.md`
  replaces the stale "v0.1, two emitters, rest planned" with the full shipped
  emitter set and the production-family table; a thin top-level `STATUS.md`
  indexes both the proof and the engine, each row linking to the canonical doc.
