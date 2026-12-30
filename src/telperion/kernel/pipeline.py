"""Door B on one composite replay: `KernelPipeline.check_built` and `CheckVerdict` (K-1 K1-5, sheet v0.3 §3, Q-3,
Q-10, Q-11, S-4; KERNEL_BRIDGE_ARCH v0.3 L2/L3). Nothing calls it yet (that is K-5); K-1 only shows, in the Lean
block, that it equals the three-replay path.

`check_built(module, theorems, ...)` runs:
- ONE composite replay of `module` (sheet Q-3's single rule): target `[module]`, trusted imports `["Mathlib"]`,
  `callback_takes_closure=True`, `allow_sorry` as given (default True, as missions' three runs today), a fresh
  DEFAULT_HEARTBEATS budget per section, one memory bound, one timeout (default 3600). Its sections are AUDIT (all
  theorems), FP (type mode, all theorems), and a PROBE for each theorem without a witness;
- one SEPARATE replay per theorem WITH a witness (Q-1 d), with today's probe callback, whose ReplayResult is kept so
  that its olean_sha256, olean_closure and trusted_env_sha256 can be compared with the composite's (S-4).
It takes no exceptions-file selector of any kind (Q-11): pinned_env runs with its defaults, so a below-floor env is
refused and every theorem is ERROR(INFRA). It prints nothing and adds no trust.claims status (Q-10).

Per theorem, the first matching row (Q-10, S-4):
| # | condition | verdict | passing |
|---|---|---|---|
| 1 | the replay could not be set up (env, manifest, pinned toolchain) | ERROR(INFRA) | no |
| 2 | the composite is PROTOCOL, or the AUDIT or FP section (they cover every theorem) or the theorem's probe section RAISED or held a foreign line | ERROR | no |
| 3 | the replay FAILED (a refusal) | REFUSED(<its text>) | no |
| 3b | the replay ended in any other ERROR | ERROR | no |
| 4 | missing from the audit's targets (or kind "missing"), or the audit verdict is not PASS | AUDIT_FAIL | no |
| 5 | its axioms are not a subset of the module list | ERROR(axioms) | no |
| 6 | its axioms include a refused or non-clean axiom | AXIOMS_UNCLEAN | no |
| 7 | no fingerprint for it | ERROR(fingerprint) | no |
| 8 | probe VACUOUS / REFUTED | VACUOUS / REFUTED | no |
| 9 | probe UNEXAMINED | UNEXAMINED | no |
| 10 | probe PROBE_ONLY | PROBE_ONLY | no |
| 11 | a WITNESSED separate run whose olean_sha256, olean_closure or trusted_env_sha256 differs from the composite's | ERROR(binding) | no |
| 12 | probe WITNESSED from a separate run bound to the composite: all three digests PRESENT (not None, closure not empty) on both sides and equal | WITNESSED | yes |
| 13 | anything not matched above | ERROR | no |
`passing` is data for K-5 (the same terms as missions.provenance.checks_problem for a WITNESSED probe).
An empty theorem list, or a theorem named twice, is refused with ValueError before any replay runs (bb P-4).

K-2 K2-8 adds `KernelPipeline.prove(unit)`, `prove --kernel` for one goal (K2_SHEET v0.3 section 2):
1. the input: kernel/validate's validate_input (the name, each symbol, no user --namespace) and R2 (render_stmt);
   a refusal is INPUT_REFUSED (10) and nothing else runs;
2. the set-up: the pinned env (no exceptions-file selector) and its trusted manifest; a failure is INFRA (9) before
   any rung;
3. the rungs, from `unit.rungs`, a LAZY source the caller supplies (kernel/ does not import prove), called with the
   forced namespace ("TelperionK.<name>",). For each rung that emitted text:
   - the tie tactic for its emitter class (none: NOT_TIED, row 3t, after the Cert text is validated);
   - assemble, which draws `<rand>` now, after the text is final;
   - validate_module on the Stmt, Cert and Tie texts and require_cert_theorem, all before any build (row 3);
   - the three builds in order, each in its own temporary folder, the Tie seeing the other two; a build that fails
     or raises stops them;
   - one composite replay of the three modules: AUDIT on main, TIE, FP of stmt (kernel/prove_plan), with sorry let
     through to the audit (T-3) and no exceptions-file selector;
   - kernel/verdict.judge on the fields, and a ledger line for KERNEL_REJECTED and NOT_TIED (a ledger write error is
     recorded and changes no verdict).
   A certify refusal is recorded, not an attempt; an emit-stage gate error is an attempt (row 2, 11).
4. the rungs' rule (T-7, m-1): the first KERNEL_CHECKED wins and stops the ladder; INFRA stops it at once and is the
   verdict; otherwise every rung is tried and the verdict is the FIRST rung's that reached the kernel stages (else
   the first emit gate error). With no attempt at all, `final` is None and the caller triages as K-0b does.
There is no parameter, environment variable or attribute that turns validation off (T-4)."""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from dataclasses import replace as _dc_replace
from pathlib import Path
from typing import Callable

from ..checks import lean_replay, negation_probe, vacuity_sections
from ..checks.audit import AuditResult, AuditSpec
from ..checks.fingerprint import Fingerprints
from ..checks.negation_probe import ProbeResult, ProbeSpec, TACTIC_IMPORTS
from ..checks.build import BuildResult, build_module
from ..checks.lean_replay import (default_manifest_path, default_wrapper, pinned_env, run_replay,
                                  verify_trusted_manifest)
from .. import parsing
from ..statement_authors import STATEMENT_AUTHORS
from ..trust import provenance
from ..trust.claims import Status
from ..trust.policy import (BATCH_MAX, CHECK_COMPOSITE_MAX, CHECK_RUN_MAX, DEFAULT_HEARTBEATS, DEFAULT_MEMORY_MB,
                            classify_axioms)
from . import assemble as _assemble
from . import cache as _cache
from .composite import render_composite, section_results, split_sections, plan_of
from .prove_plan import prove_sections
from .render_ref import RENDER_DIGEST, r2_witness, render_stmt
from .sections import AuditSection, FingerprintSection, ProbeSection, S3Section
from .telescope import TeleSection
from .tie_tactics import tie_tactic
from .validate import require_cert_theorem, validate_input, validate_module
from .verdict import (_REPLAY_INFRA, LEDGER_STATUSES, VACUITY_KINDS, RungFacts, RungVerdict, VacuityOutcome,
                      append_ledger, composite_facts, judge, ledger_entry, vacuity_results)

_SETUP = "cannot set up the replay"


@dataclass(frozen=True)
class TheoremVerdict:
    theorem: str
    verdict: str
    passing: bool
    detail: str = ""


@dataclass
class CheckVerdict:
    module: str
    theorems: dict[str, TheoremVerdict]
    replay_status: str
    replay_detail: str
    axioms: list[str] | None
    olean_sha256: str | None
    olean_closure: list
    trusted_env_sha256: str | None
    audit: object = None                              # the AUDIT section's AuditResult (or ValueError)
    fingerprints: object = None                       # the FP section's Fingerprints (or ValueError)
    probes: dict[str, object] = field(default_factory=dict)   # theorem -> ProbeResult (composite or witnessed run)
    vacuity: dict[str, dict] = field(default_factory=dict)    # K5-2: theorem -> the injected vacuity function's facts
    mode: str = "full"                                # G7-S: "full", or "statements_only" (the island route's object)


def _same_binding(a, b) -> bool:
    """All three digests present on both sides (bb P-2) and equal."""
    present = all(x.olean_sha256 and x.olean_closure and x.trusted_env_sha256 for x in (a, b))
    return present and (a.olean_sha256, a.olean_closure, a.trusted_env_sha256) == \
        (b.olean_sha256, b.olean_closure, b.trusted_env_sha256)


@dataclass(frozen=True)
class RungEvent:
    """One rung from the caller's source: its emitter text and theorem (short name), or a certify refusal (not an
    attempt), or an emit-stage gate error (stage, exception type, message)."""
    emitter: str
    lean: str | None = None
    theorem: str | None = None
    refused: str | None = None
    stage_error: tuple | None = None


@dataclass(frozen=True)
class ProveUnit:
    """One `prove --kernel` goal: the theorem name, the user's expression text (for the ledger), the parsed sympy
    expression and symbols, the user's --namespace (refused when given), and the lazy rung source."""
    name: str
    expression: str
    expr: object
    symbols: tuple
    namespace: str | None
    rungs: Callable


@dataclass
class ProveOutcome:
    final: RungVerdict | None
    attempts: list = field(default_factory=list)
    statement_text: str | None = None
    division_total: bool = False
    refusals: list = field(default_factory=list)
    rand: str | None = None
    checked_modules: list = field(default_factory=list)
    reassembly: tuple | None = None                   # (stdout text, lean_block) for KERNEL_CHECKED
    olean_sha256: str | None = None
    trusted_env_sha256: str | None = None
    statement_fingerprint: str | None = None
    timings: list = field(default_factory=list)
    ledger_errors: list = field(default_factory=list)
    toolchain: str | None = None
    vacuity: dict | None = None                       # K3-6: the final rung's vacuity facts (null when not run)
    memory_mb: int | None = None                      # K4-2 (bb p-3): the Lean --memory bound this run used
    cache_state: str | None = None                    # K4-3: "on" | "refused" | None (off, or no set-up ran)
    cache_why: str | None = None                      # K4-3: why the cache was refused
    cache: str | None = None                          # K4-3: the final rung's Cert: hit | miss | stored | discarded...
    final_timings: dict | None = None                 # K3-6: the final rung's timings, for the printed time line
    # R2-1a a-1: what _input states about the statement (it alone sets these three; a source-read test pins it)
    provenance: object = None                         # trust.provenance.Provenance (rendered, author R2)
    hypotheses: tuple = ()                            # the declared registry hypothesis names (R2: none, ever)
    found: object = None                              # "guards" when the author's grammar yields no hypothesis


#: K-5 (K5-2 c-4, K5-4a z-3): the most theorems in ONE composite replay (e-2's registered bound, measured in the
#: block) and the most in one check-built run (four composites, bb z-3); defined once, in trust.policy (bb v-3).
COMPOSITE_MAX = CHECK_COMPOSITE_MAX
RUN_MAX = CHECK_RUN_MAX


def composites(theorems: list[str]) -> list[list[str]]:
    """K5-4a: the theorem list in order, in composites of at most COMPOSITE_MAX."""
    return [list(theorems[i:i + COMPOSITE_MAX]) for i in range(0, len(theorems), COMPOSITE_MAX)]


def _merge(module: str, parts: list[CheckVerdict]) -> CheckVerdict:
    """K5-4a: one CheckVerdict from the composites of one run. The composites that ended OK must be BOUND: the same
    olean_sha256, olean_closure, trusted_env_sha256 (all present) and axioms; else every theorem of those composites is
    ERROR(binding). A composite that did not end OK keeps its own verdicts (ERROR forms); the run's replay_status is
    then the first such composite's."""
    if len(parts) == 1:
        return parts[0]
    ok = [c for c in parts if c.replay_status == "OK"]
    bound = all(_same_binding(c, ok[0]) and c.axioms == ok[0].axioms for c in ok)
    theorems: dict[str, TheoremVerdict] = {}
    for c in parts:
        for t, v in c.theorems.items():
            if c.replay_status == "OK" and not bound:
                v = TheoremVerdict(t, "ERROR(binding)", False,
                                   "the run's composites differ in olean_sha256, olean_closure, trusted_env_sha256 or "
                                   "axioms (one run must replay one build)")
            theorems[t] = v
    bad = next((c for c in parts if c.replay_status != "OK"), None)
    head = ok[0] if ok and bad is None else (bad or parts[0])
    audits = [c.audit for c in parts if isinstance(c.audit, AuditResult)]
    audit = (_dc_replace(audits[0], targets=[x for a in audits for x in a.targets])
             if audits else parts[0].audit)
    fpl = [c.fingerprints for c in parts if isinstance(c.fingerprints, Fingerprints)]
    fps = (Fingerprints({k: v for f in fpl for k, v in f.items()}, fpl[0].olean_sha256, fpl[0].olean_closure,
                        fpl[0].axioms, fpl[0].mode, fpl[0].trusted_env_sha256) if fpl else parts[0].fingerprints)
    probes = {t: r for c in parts for t, r in c.probes.items()}
    vacuity = {t: f for c in parts for t, f in c.vacuity.items()}
    return CheckVerdict(module, theorems, head.replay_status, head.replay_detail, head.axioms, head.olean_sha256,
                        list(head.olean_closure), head.trusted_env_sha256, audit, fps, probes, vacuity,
                        mode=parts[0].mode)


class KernelPipeline:
    @staticmethod
    def check_built(module: str, theorems: list[str], *, project: Path | None = None, untrusted_paths=(),
                    trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
                    timeout: int = 3600, memory_mb: int | None = DEFAULT_MEMORY_MB, allow_sorry: bool = True,
                    witnesses: dict[str, str] | None = None, vacuity: Callable | None = None,
                    source_text: str | None = None, pinned_toolchain: str | None = None,
                    statements_only: bool = False) -> CheckVerdict:
        """K5-4a (z-3): at most RUN_MAX theorems, checked in composites of at most COMPOSITE_MAX
        (`_check_composite` each, one after another, with these arguments), bound into one CheckVerdict by
        `_merge`. G7-S (G7_STMT_NOTE v0.1; bb daafb52a): `statements_only` is the island route's mode, reached only
        through `telperion island check-statements`: the audit runs and is recorded but rows 4 to 6 (its judgement
        and the axioms) are not judged, no witness is taken, and no theorem passes."""
        if statements_only and witnesses:
            raise ValueError("check_built: a witness is not taken in the statements-only mode (an island has none)")
        kw = dict(project=project, untrusted_paths=untrusted_paths, trusted_env=trusted_env, manifest=manifest,
                  elan_home=elan_home, wrapper=wrapper, timeout=timeout, memory_mb=memory_mb, allow_sorry=allow_sorry,
                  witnesses=witnesses, vacuity=vacuity, source_text=source_text, pinned_toolchain=pinned_toolchain,
                  statements_only=statements_only)
        if not theorems:
            raise ValueError("check_built needs at least one theorem")
        if len(theorems) > RUN_MAX:
            raise ValueError(f"check_built: {len(theorems)} theorems; at most {RUN_MAX} in one run")
        repeated = sorted({t for t in theorems if list(theorems).count(t) > 1})
        if repeated:
            raise ValueError(f"check_built: repeated theorem(s) {repeated}")
        witnesses = dict(kw.pop("witnesses", None) or {})
        parts = [KernelPipeline._check_composite(module, chunk, witnesses={t: w for t, w in witnesses.items()
                                                                           if t in chunk}, **kw)
                 for chunk in composites(list(theorems))]
        return _merge(module, parts)

    @staticmethod
    def full_reading(module: str, theorem: str, *, vacuity: Callable, bind: tuple, witness: str | None = None,
                     source_text: str | None = None, project: Path | None = None, untrusted_paths=(),
                     trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
                     timeout: int = 3600, memory_mb: int | None = DEFAULT_MEMORY_MB,
                     pinned_toolchain: str | None = None, sorry_ok: bool = True) -> tuple[str, dict | None, str]:
        """K-5 K5-5 (K5_NOTE K5-5 v0.1 (B)): probe-negation's full-telescope reading of one theorem, from ONE more
        replay holding its S3 and TELE sections (and, with a witness, the witnessed S3 callback), bound to the probe's
        replay by `bind` = (olean_sha256, olean_closure) (the probe's JSON carries no trusted-env digest; the env is the
        same argument, verified against the same manifest). Returns ("ok", facts, ""), ("not-run", None, why) when the
        set-up refused a trusted env not on `pinned_toolchain`, or ("error", ERROR facts, why)."""
        def error(why: str) -> tuple[str, dict, str]:
            why = why[:300]
            return "error", {"label_v3": f"ERROR | {why} | UNDECLARED", "label_kind": "ERROR",
                             "examined": f"ERROR({why.replace('(', '[').replace(')', ']')})",
                             "examined_full": "ERROR", "V3FULL": "ERROR", "open_columns": None}, why
        sections = [S3Section(ProbeSpec(module, theorem)), TeleSection(ProbeSpec(module, theorem))]
        common = dict(project=project, untrusted_paths=untrusted_paths, trusted_env=trusted_env, manifest=manifest,
                      elan_home=elan_home, wrapper=wrapper, timeout=timeout, memory_mb=memory_mb,
                      allow_sorry=sorry_ok)
        if pinned_toolchain is not None:
            common["pinned_toolchain"] = pinned_toolchain
        try:
            r = lean_replay.run_replay([module], render_composite(sections), trusted_imports=["Mathlib"],
                                       heartbeats=DEFAULT_HEARTBEATS * len(sections), callback_takes_closure=True,
                                       **common)
            if (r.status == "ERROR" and pinned_toolchain is not None
                    and lean_replay.NOT_PINNED_PHRASE in (r.detail or "")):
                return "not-run", None, r.detail
            if r.status != "OK":
                return error(f"the second replay {r.status}: {r.detail}")
            if not (r.olean_sha256 and r.olean_closure and r.trusted_env_sha256) or \
                    (r.olean_sha256, [list(x) for x in r.olean_closure]) != (bind[0], [list(x) for x in bind[1]]):
                return error("the second replay is not bound to the probe's (olean_sha256 or olean_closure differs)")
            _, protocol = split_sections(r.output, r.tag, plan_of(sections), sections)
            if protocol is not None:
                return error(f"the second replay's sections: {protocol}")
            s3, tele = section_results(sections, r)
            wcols, wproblem = None, None
            if witness is not None:
                spec = ProbeSpec(module, theorem, witness, TACTIC_IMPORTS)
                ws = lean_replay.run_replay(spec.module, vacuity_sections.render_callback(theorem, witness),
                                            trusted_imports=spec.imports, **common)
                if ws.status != "OK":
                    wproblem = f"replay {ws.status}: {ws.detail}"[:300]
                elif not _same_binding(ws, r):
                    wproblem = "its olean_sha256, olean_closure or trusted_env_sha256 differs from the second replay's"
                else:
                    wcols = vacuity_sections.columns_from_replay(ws, spec)
            return "ok", vacuity(theorem=theorem, s3=s3, tele=tele, witness=wcols, witness_problem=wproblem,
                                 text=source_text), ""
        except Exception as exc:                        # noqa: BLE001 -- information only: an ERROR form, never a raise
            return error(f"{type(exc).__name__}: {exc}")

    @staticmethod
    def _check_composite(module: str, theorems: list[str], *, project: Path | None = None, untrusted_paths=(),
                         trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
                         timeout: int = 3600, memory_mb: int | None = DEFAULT_MEMORY_MB, allow_sorry: bool = True,
                         witnesses: dict[str, str] | None = None, vacuity: Callable | None = None,
                         source_text: str | None = None, pinned_toolchain: str | None = None,
                         statements_only: bool = False) -> CheckVerdict:
        """ONE composite (at most COMPOSITE_MAX theorems). See the module docstring. K-5 K5-2 (K5_NOTE v0.4 3.2): with `vacuity` (injected from above the kernel layer,
        as on the --kernel path: telperion.door_b_vacuity), every theorem also gets an S3 and a TELE section in the
        composite, a witnessed theorem a second separate replay (the witnessed S3 callback) bound to the composite by
        the three digests, and its facts are `vacuity(theorem=, s3=, tele=, witness=, witness_problem=,
        text=source_text)`. Row 9b: a theorem whose facts are missing or of kind ERROR is ERROR (not passing)."""
        if not theorems:
            raise ValueError("check_built needs at least one theorem")
        repeated = sorted({t for t in theorems if list(theorems).count(t) > 1})
        if repeated:
            raise ValueError(f"check_built: repeated theorem(s) {repeated}")
        witnesses = dict(witnesses or {})
        plain = [t for t in theorems if t not in witnesses]
        sections = [AuditSection(AuditSpec(imports=(module,), targets=tuple(theorems))),
                    FingerprintSection(list(theorems)),
                    *[ProbeSection(ProbeSpec(module, t)) for t in plain]]
        vac_index: dict[str, int] = {}
        if vacuity is not None:                         # K5-2: S3 and TELE for every theorem (they take no witness)
            for t in theorems:
                vac_index[t] = len(sections)
                sections += [S3Section(ProbeSpec(module, t)), TeleSection(ProbeSpec(module, t))]
        common = dict(project=project, untrusted_paths=untrusted_paths, trusted_env=trusted_env, manifest=manifest,
                      elan_home=elan_home, wrapper=wrapper, timeout=timeout, memory_mb=memory_mb,
                      allow_sorry=allow_sorry)
        if pinned_toolchain is not None:                # K5-4a (bb Z-2 tie 1): Door B's set-up checks the env
            common["pinned_toolchain"] = pinned_toolchain
        r = lean_replay.run_replay([module], render_composite(sections), trusted_imports=["Mathlib"],
                                   heartbeats=DEFAULT_HEARTBEATS * len(sections), callback_takes_closure=True,
                                   **common)
        results = section_results(sections, r)
        audit, fps = results[0], results[1]
        probes: dict[str, object] = {t: res for t, res in zip(plain, results[2:2 + len(plain)])}
        witnessed_runs = {}
        wcols: dict[str, object] = {}
        wproblem: dict[str, str] = {}
        for t, w in witnesses.items():
            spec = ProbeSpec(module, t, w, TACTIC_IMPORTS)
            wr = lean_replay.run_replay(spec.module, negation_probe.render_callback(t, w),
                                        trusted_imports=spec.imports, **common)
            witnessed_runs[t] = wr
            probes[t] = negation_probe.classify_replay(wr, spec)
            if vacuity is not None:                     # K5-2 (bb G-b): the witnessed S3 replay, bound like row 11
                ws = lean_replay.run_replay(spec.module, vacuity_sections.render_callback(t, w),
                                            trusted_imports=spec.imports, **common)
                if ws.status != "OK":
                    wproblem[t] = f"replay {ws.status}: {ws.detail}"[:500]
                elif not _same_binding(ws, r):
                    wproblem[t] = "its olean_sha256, olean_closure or trusted_env_sha256 differs from the composite's"
                else:
                    wcols[t] = vacuity_sections.columns_from_replay(ws, spec)
        facts: dict[str, dict] = {}
        for t, i in vac_index.items():
            try:
                facts[t] = vacuity(theorem=t, s3=results[i], tele=results[i + 1], witness=wcols.get(t),
                                   witness_problem=wproblem.get(t), text=source_text)
            except Exception as exc:                    # noqa: BLE001 -- fail closed: row 9b
                facts[t] = {"label_kind": "ERROR", "label_v3": f"ERROR | the vacuity function raised "
                                                               f"{type(exc).__name__}: {exc}"[:500]}
        protocol = None
        if r.status == "OK":
            _, protocol = split_sections(r.output, r.tag, plan_of(sections), sections)
        verdicts = {t: _verdict(t, r, protocol, audit, fps, probes.get(t), witnessed_runs.get(t), sections, plain,
                                vac=facts.get(t), vac_on=vacuity is not None, statements_only=statements_only)
                    for t in theorems}
        return CheckVerdict(module, verdicts, r.status, r.detail, r.axioms, r.olean_sha256, list(r.olean_closure),
                            r.trusted_env_sha256, audit, fps, probes, facts,
                            mode="statements_only" if statements_only else "full")


def _section_error(sections, plain, t, r) -> str | None:
    """Why a section covering theorem `t` is ERROR (RAISED or a foreign line), or None: the AUDIT and FP sections
    (they cover every theorem, bb P-1) and, for a witness-free theorem, its PROBE section."""
    if r.status != "OK":
        return None
    slices, why = split_sections(r.output, r.tag, plan_of(sections), sections)
    if slices is None:
        return None
    covering = [(0, "AUDIT"), (1, "FP")] + ([(2 + plain.index(t), "PROBE")] if t in plain else [])
    for i, name in covering:
        sl = slices[i]
        if sl.raised is not None:
            return f"{name} section RAISED: {sl.raised}"
        if sl.foreign is not None:
            return f"{name} section holds a foreign protocol line: {sl.foreign}"
    return None


def _verdict(t: str, r, protocol, audit, fps, probe, witnessed, sections, plain, *, vac=None,
             vac_on: bool = False, statements_only: bool = False) -> TheoremVerdict:
    def v(verdict, detail="", passing=False):
        return TheoremVerdict(t, verdict, passing, detail)

    if r.status == "ERROR" and r.detail.startswith(_SETUP):                                  # 1
        return v("ERROR(INFRA)", r.detail)
    if protocol is not None:                                                                 # 2
        return v("ERROR", f"composite PROTOCOL: {protocol}")
    pe = _section_error(sections, plain, t, r)
    if pe is not None:
        return v("ERROR", pe)
    if r.status == "FAILED":                                                                 # 3
        return v(f"REFUSED({r.detail})", r.detail)
    if r.status != "OK":                                                                     # 3b
        return v("ERROR", f"replay {r.status}: {r.detail}")
    if not isinstance(audit, AuditResult):                                                   # 4
        return v("ERROR", f"audit section: {audit}")
    target = next((x for x in audit.targets if x.name == t), None)
    if not statements_only:                           # G7-S: rows 4 to 6 are not judged in the statements-only mode
        if target is None or target.kind == "missing" or audit.verdict != "PASS":
            return v("AUDIT_FAIL", f"audit {audit.verdict or 'no verdict'}: {'; '.join(audit.failures)[:500]}")
        if not set(target.axioms) <= set(r.axioms or []):                                    # 5
            return v("ERROR(axioms)", f"{t}'s axioms {sorted(target.axioms)} are not in the module's {r.axioms}")
        _clean, refused, other = classify_axioms(target.axioms)                              # 6
        if refused or other:
            return v("AXIOMS_UNCLEAN", f"refused {list(refused)}, not clean {list(other)}")
    if not isinstance(fps, Fingerprints) or t not in fps:                                    # 7
        return v("ERROR(fingerprint)", str(fps)[:500] if not isinstance(fps, Fingerprints) else "not printed")
    if not isinstance(probe, ProbeResult):
        return v("ERROR", f"probe: {probe}")
    if probe.verdict in ("VACUOUS", "REFUTED"):                                              # 8
        return v(probe.verdict, probe.detail)
    if probe.verdict == "UNEXAMINED":                                                        # 9
        return v("UNEXAMINED", probe.detail)
    if vac_on and (not isinstance(vac, dict) or vac.get("label_kind") == "ERROR"):            # 9b (K5-2)
        return v("ERROR", f"vacuity: {str((vac or {}).get('label_v3', 'no facts'))[:500]}")
    if probe.verdict == "PROBE_ONLY":                                                        # 10
        return v("PROBE_ONLY", probe.detail)
    if probe.verdict == "WITNESSED" and witnessed is not None:
        if not _same_binding(witnessed, r):                                                  # 11
            return v("ERROR(binding)", "the witnessed run's olean_sha256, olean_closure or trusted_env_sha256 "
                                       "differs from the composite's")
        return v("WITNESSED", probe.detail, passing=True)                                    # 12
    return v("ERROR", f"unmatched: probe {probe.verdict}")                                   # 13


def _input(unit: ProveUnit, out: ProveOutcome):
    """Step 1, the input (K4-0: moved from _prove): R2's statement, or None with out.final INPUT_REFUSED.
    R2-1a a-1: then, before any rung is asked, the statement's provenance (rendered, author R2, the renderer's corpus
    digest, the input hash, the two counts), its hypotheses (none: R2's grammar has no hypothesis syntax) and what
    was found (the guards only, read from the author's declared V9, N-4). This is the one place in src that states
    them; every judge call after it carries them (_stated)."""
    try:
        validate_input(unit.name, [getattr(x, "name", x) for x in unit.symbols], unit.namespace)
        stmt = render_stmt(unit.expr, unit.symbols)
    except ValueError as exc:
        out.final = judge(RungFacts(emitter="", input_refused=str(exc)))
        return None
    out.statement_text, out.division_total = stmt.prop, stmt.division_total
    names = [getattr(x, "name", x) for x in unit.symbols]
    out.provenance = provenance.rendered(
        renderer="R2", renderer_digest=RENDER_DIGEST,
        input_sha256=provenance.input_sha256(unit.expression, names, unit.name, ()),
        typed_operations=parsing.typed_operation_count(unit.expression), rendered_operations=stmt.division_count)
    out.hypotheses = ()
    out.found = "guards" if STATEMENT_AUTHORS["R2"].v9 == provenance.v9_of(()) else "not read"
    return stmt


def _stated(out: ProveOutcome) -> dict:
    """R2-1a a-1 (h-1): the RungFacts fields _input stated for this goal, for every judge call after the set-up."""
    return {"provenance": out.provenance, "hypotheses": out.hypotheses, "found": out.found}


MEMORY_VAR = "TELPERION_LEAN_MEMORY_MB"
ROUND_VAR = "TELPERION_KERNEL_ROUND_MAX"


def _env_bound(var: str, cap: int, what: str) -> int | None:
    """K4-2: a lower-only bound from the environment: None if `var` is unset; its int value if it is digits only and
    from 1 to `cap`; ValueError otherwise (an empty value, 0, a sign, a space, a decimal point or anything above `cap`
    included)."""
    raw = os.environ.get(var)
    if raw is None:
        return None
    if not re.fullmatch(r"[0-9]+", raw) or not 1 <= int(raw) <= cap:
        raise ValueError(f"{var} must be an integer from 1 to {cap} ({what}; it can only lower it), not {raw[:40]!r}")
    return int(raw)


def _lower(value, bound):
    """The caller's value lowered by an environment bound (None: no bound from the environment)."""
    if bound is None:
        return value
    return bound if value is None else min(value, bound)


def _bounds(memory_mb, round_max):
    """K4-2 (sheet v0.4 2.4, F-6; bb p-2): the effective (memory_mb, round_max). TELPERION_LEAN_MEMORY_MB (1 to the
    policy's DEFAULT_MEMORY_MB) and TELPERION_KERNEL_ROUND_MAX (1 to BATCH_MAX) can each lower the caller's value,
    never raise it. ValueError for a bad value of either."""
    mem = _env_bound(MEMORY_VAR, DEFAULT_MEMORY_MB, "Lean's --memory bound in MB")
    rnd = _env_bound(ROUND_VAR, BATCH_MAX, "the most goals in one round")
    return _lower(memory_mb, mem), _lower(round_max, rnd)


@dataclass(frozen=True)
class CacheCtx:
    """K4-3: the run's build cache: the opened Cache (None: off or refused), its state, why it was refused, and the
    key's run-level parts."""
    cache: object = None
    state: str | None = None
    why: str | None = None
    toolchain: str = ""
    env_digest: str = ""
    lean_sha256: str = ""

    def parts(self, cert_text: str) -> dict:
        return {"toolchain": self.toolchain, "env_digest": self.env_digest, "lean_sha256": self.lean_sha256,
                "cert_sha256": hashlib.sha256(cert_text.encode("utf-8")).hexdigest()}


def _env_parts(pinned, manifest) -> tuple[str, str]:
    """(the trusted env's machine-independent digest, the pinned lean binary's sha256 as the verified manifest records
    it). The manifest already pins the toolchain string, the lean binary and every trusted file under the toolchain's
    lib/lean and the packages (lean_replay._trusted_files); the binary's sha256 in the key is belt and braces (bb r-3).
    ValueError if either cannot be read."""
    mpath = Path(manifest) if manifest is not None else default_manifest_path(pinned.root)
    env = lean_replay.trusted_env_digest(pinned, mpath)
    try:
        lean = json.loads(mpath.read_text(encoding="utf-8"))["files"][pinned.lean]
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise ValueError(f"the trusted manifest does not record the lean binary: {exc}") from None
    return env, lean


def _cache_ctx(pinned, manifest) -> CacheCtx:
    """K4-3: the cache for this run. A refused directory (or unreadable key parts) is a reason and a cold run, never
    INFRA: an ignored cache cannot change what runs (bb Q-3)."""
    cache, state, why = _cache.open_cache()
    if cache is None:
        return CacheCtx(None, state, why)
    try:
        env, lean = _env_parts(pinned, manifest)
    except ValueError as exc:
        return CacheCtx(None, "refused", f"the cache key's parts cannot be read: {exc}"[:300])
    return CacheCtx(cache, "on", None, pinned.toolchain, env, lean)


def _setup(trusted_env, manifest, elan_home, memory_mb=DEFAULT_MEMORY_MB, round_max=None):
    """Step 2, the set-up (K4-0: moved from _prove): (the PinnedEnv, the effective memory bound, the effective round
    size, the CacheCtx), or the INFRA verdict (row 3b). K4-2: the two environment bounds are read here, once per run and
    before anything is built; a bad value is the set-up's INFRA, checked before the env. K4-3: the cache is opened here
    after the env is verified (a refused cache is not INFRA)."""
    try:
        mem, rnd = _bounds(memory_mb, round_max)
    except ValueError as exc:
        return judge(RungFacts(emitter="", setup_error=str(exc)))
    try:
        pinned = pinned_env(trusted_env, elan_home)
        verify_trusted_manifest(pinned, Path(manifest) if manifest is not None else default_manifest_path(pinned.root))
    except (OSError, ValueError) as exc:
        return judge(RungFacts(emitter="", setup_error=f"cannot set up the trusted env: {exc}"))
    return pinned, mem, rnd, _cache_ctx(pinned, manifest)


def _stage_error(e: RungEvent) -> RungVerdict:
    """An emit-stage gate error's verdict (row 2; K4-0: moved from _prove)."""
    stage, kind, msg = e.stage_error
    return judge(RungFacts(emitter=e.emitter, emit_error=f"{stage} step raised {kind}: {msg}"))


class _GoalState:
    """Step 4, the rungs' rule, for one goal (K4-0: moved from _prove, so that a goal in a batch follows the same rule
    as alone). `add` records one attempt (and its ledger line) and says whether it is final; `finish` picks the final
    verdict when none was, and copies the final rung's facts onto the outcome."""

    def __init__(self, unit: ProveUnit, out: ProveOutcome):
        self.unit, self.out, self.infos = unit, out, []

    def refuse(self, e: RungEvent) -> None:
        self.out.refusals.append((e.emitter, e.refused))

    def add(self, e: RungEvent, v: RungVerdict, info: dict) -> bool:
        out, unit = self.out, self.unit
        out.attempts.append(v)
        self.infos.append(info)
        if v.status in LEDGER_STATUSES:
            try:
                append_ledger(ledger_entry(expression=unit.expression,
                                           symbols=[getattr(x, "name", x) for x in unit.symbols], name=unit.name,
                                           emitter=e.emitter, checked_modules=info.get("checked_modules", []),
                                           status=v.status))
            except OSError as exc:
                out.ledger_errors.append(f"{type(exc).__name__}: {exc}")
        if v.status in _FINAL or (v.status is Status.GATE_ERROR and v.stage in _VACUITY_STAGES):
            out.final = v                                  # K3-5: a vacuity finding is about the statement: final
            return True
        return False

    def finish(self) -> ProveOutcome:
        out, infos = self.out, self.infos
        pairs = list(zip(out.attempts, infos))              # bb s-2: each verdict with its own rung's facts
        final_info = next((i for a, i in pairs if a is out.final), None)
        if out.final is None and pairs:
            out.final, final_info = next(((a, i) for a, i in pairs if a.row != "2"), pairs[0])
        if final_info is not None:
            info = final_info
            for k in ("rand", "checked_modules", "reassembly", "olean_sha256", "trusted_env_sha256",
                      "statement_fingerprint", "vacuity", "cache"):
                if k in info:
                    setattr(out, k, info[k])
            out.final_timings = info.get("timings")
        out.timings = [i.get("timings", {}) for i in infos]
        return out


def _take_lock(lock):
    """K4-4: the door's lock policy, called after the input and the set-up and before the first build (note v0.2
    2.3): (the held lock or None, None) or (None, the set-up's INFRA verdict, row 3b). None takes no lock (the API)."""
    if lock is None:
        return None, None
    try:
        return lock(), None
    except ValueError as exc:                           # kernel_lock.LockRefused: busy, unusable, or a bad wait
        return None, judge(RungFacts(emitter="", setup_error=str(exc)[:500]))


def _wrapper_prefix(wrapper):
    """The Lean command prefix (the caller's, else the TELPERION_LEAN_WRAPPER setting) as (prefix, None), or (None, the
    set-up's INFRA verdict, row 3b) when the setting names a program that is not there (bb r-1): resolved after the
    input step and before the set-up, the lock and any build (z-4), so a mistyped setting is INFRA, never a
    traceback, whatever the env."""
    if wrapper is not None:
        return list(wrapper), None
    try:
        return default_wrapper(), None
    except ValueError as exc:
        return None, judge(RungFacts(emitter="", setup_error=str(exc)[:500]))


def _prove(unit: ProveUnit, *, trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
           timeout: int = 1800, memory_mb: int | None = DEFAULT_MEMORY_MB, vacuity: Callable | None = None,
           strict_vacuity: bool = False, lock=None) -> ProveOutcome:
    out = ProveOutcome(final=None)
    stmt = _input(unit, out)
    if stmt is None:
        return out
    prefix, bad = _wrapper_prefix(wrapper)             # r-1, z-4: a bad wrapper setting is INFRA, before the set-up
    if bad is not None:
        out.final = bad
        return out
    setup = _setup(trusted_env, manifest, elan_home, memory_mb)
    if isinstance(setup, RungVerdict):
        out.final = setup
        return out
    pinned, memory_mb, _rnd, cache = setup             # K4-2: the effective bound, for every Lean call below
    out.toolchain, out.memory_mb = pinned.toolchain, memory_mb
    out.cache_state, out.cache_why = cache.state, cache.why
    held, refused = _take_lock(lock)                   # K4-4: after the input and the set-up, before any build
    if refused is not None:
        out.final = refused
        return out
    try:
        return _prove_locked(unit, out, stmt, pinned, memory_mb, cache, prefix=prefix, wrapper=wrapper,
                             trusted_env=trusted_env,
                             manifest=manifest, elan_home=elan_home, timeout=timeout, vacuity=vacuity,
                             strict_vacuity=strict_vacuity)
    finally:
        if held is not None:
            held.release()


def _prove_locked(unit, out, stmt, pinned, memory_mb, cache, *, prefix, wrapper, trusted_env, manifest, elan_home,
                  timeout, vacuity, strict_vacuity) -> ProveOutcome:
    """_prove's rungs, with the lock (if any) held by the caller (K4-4: moved out of _prove as written)."""
    ns = f"TelperionK.{unit.name}"
    env = dict(pinned=pinned, prefix=prefix,
               trusted_env=trusted_env, manifest=manifest, elan_home=elan_home, wrapper=wrapper, timeout=timeout,
               memory_mb=memory_mb, vacuity=vacuity, strict_vacuity=strict_vacuity, cache=cache)
    g = _GoalState(unit, out)
    for e in unit.rungs((ns,)):
        if e.refused is not None:
            g.refuse(e)
            continue
        if e.stage_error is not None:
            v, info = _stage_error(e), {}
        else:
            v, info = _prove_rung(e, stmt, ns, stated=_stated(out), **env)
        if g.add(e, v, info):
            break
    return g.finish()


KernelPipeline.prove = staticmethod(_prove)


_FINAL = (Status.KERNEL_CHECKED, Status.VACUOUS, Status.VACUITY_OPEN, Status.INFRA,
          Status.CONDITIONAL)              # R2-1a a-1: the statement is fixed; a later rung proves the same one
_SHOWN = (Status.KERNEL_CHECKED, Status.VACUOUS, Status.VACUITY_OPEN,
          Status.CONDITIONAL)              # p-7: the re-assembly is shown, 14r (a-1: into lean_block only, U-3)
_VACUITY_STAGES = ("vacuity", "refuted", "inconsistent")


def _vacuity_error(why: str) -> VacuityOutcome:
    return VacuityOutcome("ERROR", f"ERROR | {why}", why)


def _call_vacuity(fn: Callable, **kw) -> VacuityOutcome:
    """The injected vacuity function, failing closed (q-2): an exception, a non-VacuityOutcome or an unknown kind is
    an ERROR outcome (row 14e), never a traceback and never KERNEL_CHECKED."""
    try:
        out = fn(**kw)
    except Exception as exc:                                     # noqa: BLE001 -- fail closed, by design
        return _vacuity_error(f"the vacuity stage raised {type(exc).__name__}: {exc}"[:1500])
    if out is None:
        return _vacuity_error("the vacuity stage returned None")
    if not isinstance(out, VacuityOutcome):
        return _vacuity_error(f"the vacuity stage returned {type(out).__name__}, not a VacuityOutcome")
    if out.kind not in VACUITY_KINDS:
        return _vacuity_error(f"the vacuity stage returned an unknown kind {out.kind!r}")
    return out


def _alone_witness(m, n: int, bind, common: dict, info: dict) -> tuple:
    """The ALONE witnessed S3 replay (route 1; w-3: only with symbols, R2's witness by arity), bound to `bind`: the
    composite alone, the goal's view of the round in a batch (bb c-1). (wcols, problem, infra): infra is row 3w's
    detail, else wcols or problem as the vacuity function takes them. K4-1 (bb j-2): moved out of _vacuity_stage."""
    main = f"TpK_{m.rand}.main"
    witness = r2_witness(n)
    wcols, problem = None, None
    if witness is not None:
        spec = ProbeSpec(m.tie_module, main, witness)
        t0 = time.monotonic()
        wr = run_replay([m.stmt_module, m.cert_module, m.tie_module],
                        vacuity_sections.render_callback(main, witness), **common)
        info["timings"]["replay_witness"] = round(time.monotonic() - t0, 3)
        if wr.status == "ERROR" and any(p.match(wr.detail) for p in _REPLAY_INFRA):
            return None, None, f"the witnessed replay: {wr.detail}"               # p-6: row 3w, INFRA
        if wr.status != "OK":
            problem = f"replay {wr.status}: {wr.detail}"[:500]
        elif not _same_binding(wr, bind):
            problem = "its olean_sha256, olean_closure or trusted_env_sha256 differs from the composite's"
        else:
            wcols = vacuity_sections.columns_from_replay(wr, spec)
    return wcols, problem, None


def _vacuity_outcome(vacuity: Callable, m, stmt, s3, tele, wcols, problem) -> dict:
    """The injected vacuity function on S3's and TELE's results and the witnessed columns or problem: the RungFacts
    field it adds. K4-1 (bb j-2): moved out of _vacuity_stage; a round's witnessed replay (W-2) calls it with the
    columns read from the goal's own slice."""
    return {"vacuity": _call_vacuity(vacuity, theorem=f"TpK_{m.rand}.main", stmt=stmt, s3=s3, tele=tele, witness=wcols,
                                     witness_problem=problem)}


def _vacuity_stage(vacuity: Callable, m, stmt, s3, tele, bind, common: dict, info: dict) -> dict:
    """K3-5, after the composite passed every row through 13 and 13v (q-1): the witnessed S3 replay, then the injected
    vacuity function. The RungFacts fields it adds. K4-0: S3's and TELE's results are given (alone, read from the
    goal's composite; in a batch, from the goal's own slices), and the witnessed run is bound to `bind`. K4-1 (bb j-2):
    the sequence of _alone_witness and _vacuity_outcome."""
    wcols, problem, infra = _alone_witness(m, len(stmt.symbols), bind, common, info)
    if infra is not None:
        return {"witness_infra": infra}
    return _vacuity_outcome(vacuity, m, stmt, s3, tele, wcols, problem)


@dataclass
class _Prepared:
    """A rung after its text stages (K4-0): the event, the three modules, the Cert theorem's full name, and the info
    dict the later stages fill (rand, checked_modules, timings)."""
    e: RungEvent
    m: object
    full: str
    info: dict
    ns: str = ""                                      # K4-3: for C-2's cold re-run of the same rung event
    cache_key: str | None = None                      # K4-3: the Cert's cache key (cache on)
    cache_parts: dict | None = None
    cert_files: dict | None = None                    # K4-3: a cold Cert build's files, kept for a store
    stated: dict = field(default_factory=dict)        # R2-1a a-1: _stated(out); empty is row 1u (h-1: never grants)


def _prepare(e: RungEvent, stmt, ns: str, cache: CacheCtx | None = None, stated: dict | None = None):
    """The rung's text stages, before any build (rows 3 and 3t; K4-0: moved from _prove_rung): a _Prepared, or
    (verdict, {}). R2-1a a-1: `stated` (the goal's _stated) rides on the _Prepared to every later judge call."""
    full = f"{ns}.{e.theorem}"
    try:
        tactic = tie_tactic(e.emitter, full)
    except ValueError as exc:
        return judge(RungFacts(emitter=e.emitter, validate_refused=f"the certificate's theorem name: {exc}")), {}
    if tactic is None:
        try:
            validate_module(e.lean, "cert", rand=_assemble.draw_rand(), namespace=ns)
        except ValueError as exc:
            return judge(RungFacts(emitter=e.emitter, validate_refused=str(exc))), {}
        return judge(RungFacts(emitter=e.emitter, no_tie_tactic=True)), {}
    key = parts = None
    if cache is not None and cache.cache is not None:  # K4-3: the content-derived Cert name (C-1, F-4)
        parts = cache.parts(e.lean)
        key = _cache.key(e.lean, cache.toolchain, cache.env_digest, cache.lean_sha256)
    try:
        m = _assemble.assemble(stmt.prop, e.lean, tactic, chash=key[:16] if key else None)
        tie_seen = m.tie_text                           # K4-3: validate_module's signature is pinned (no bypass
        if key:                                         # parameter); the Tie is assemble's own template, so its one
            tie_seen = tie_seen.replace(f"import {m.cert_module}\n", f"import TpK_{m.rand}_Cert\n", 1)   # Cert line
        for kind, text in (("stmt", m.stmt_text), ("cert", m.cert_text), ("tie", tie_seen)):
            validate_module(text, kind, rand=m.rand, **({"namespace": ns} if kind == "cert" else {}))
        require_cert_theorem(m.cert_text, full, namespace=ns)
    except ValueError as exc:
        return judge(RungFacts(emitter=e.emitter, validate_refused=str(exc))), {}
    info: dict = {"rand": m.rand, "checked_modules": m.checked_modules(), "timings": {}}
    return _Prepared(e, m, full, info, ns, key, parts, stated=dict(stated or {}))


def _build3(p: _Prepared, root, *, pinned, prefix, timeout, memory_mb, cache: CacheCtx | None = None
            ) -> tuple[dict, dict, bool]:
    """The three builds in order, each in its own folder under `root`, the Tie seeing the other two; a build that
    fails or raises stops them (K4-0: moved from _prove_rung). (builds, dirs, all three built). K4-3 (C-1): with the
    cache on, the CERT ONLY may come from it (a hit writes the entry's files into its build folder and no Lean runs);
    Stmt and Tie are built from this run's text, every run. A cold Cert build whose folder holds exactly the expected
    files keeps them for a store after the verdict (r-3)."""
    m, info = p.m, p.info
    builds: dict = {}
    dirs: dict = {}
    for kind, module in (("stmt", m.stmt_module), ("cert", m.cert_module), ("tie", m.tie_module)):
        wd = Path(root) / module
        wd.mkdir()
        search = list(pinned.entries) + ([str(dirs["stmt"]), str(dirs["cert"])] if kind == "tie" else [])
        t0 = time.monotonic()
        if kind == "cert" and cache is not None and cache.cache is not None and p.cache_key:   # C-1: "cert" only
            files = cache.cache.get(p.cache_key, p.cache_parts)
            if files is not None:
                try:
                    (wd / "build").mkdir()
                    for suffix, data in files.items():
                        (wd / "build" / f"{module}{suffix}").write_bytes(data)
                except OSError:                              # bb f-2: the cache's own file work: a miss, then
                    wd = Path(root) / f"{module}.cold"       # a cold build in a fresh folder
                    wd.mkdir()
                else:
                    info["timings"]["build_cert"] = round(time.monotonic() - t0, 3)
                    info["cache"] = "hit"
                    builds[kind], dirs[kind] = BuildResult(True, 0, wd / "build" / f"{module}.olean", "cache hit"), \
                        wd / "build"
                    continue
        try:
            b = build_module(m.texts()[module], module, workdir=wd, search=search, prefix=prefix, lean=pinned.lean,
                             timeout=timeout, memory_mb=memory_mb)
        except (subprocess.TimeoutExpired, OSError) as exc:
            builds[kind] = exc
            break
        finally:
            info["timings"][f"build_{kind}"] = round(time.monotonic() - t0, 3)
        builds[kind], dirs[kind] = b, wd / "build"
        if kind == "cert" and b.ok and cache is not None and cache.cache is not None and p.cache_key:
            want = {f"{module}{suffix}" for suffix in _cache.CERT_FILES}
            got = {f.name for f in (wd / "build").iterdir()}
            if got == want:                                  # r-3: exactly the expected files, or nothing is stored
                p.cert_files = {sfx: (wd / "build" / f"{module}{sfx}").read_bytes() for sfx in _cache.CERT_FILES}
                info["cache"] = "miss"
            else:
                info["cache"] = f"miss (not storable: the build folder holds {sorted(got)})"[:300]
        if not b.ok:
            break
    else:
        return builds, dirs, True
    return builds, dirs, False


def _vacuity_after(p: _Prepared, builds: dict, facts: dict, vacuity: Callable, stmt, s3, tele, bind,
                   common: dict) -> dict:
    """The vacuity stage when the rung's facts pass every row through 13 and 13v (q-1; K4-0: moved from
    _prove_rung): the RungFacts fields it adds, or none."""
    e, m = p.e, p.m
    pre = judge(RungFacts(emitter=e.emitter, rand=m.rand, cert_theorem=p.full, builds=builds, **facts, **p.stated))
    if pre.row == "14":                     # q-1: the composite passed every row through 13 and 13v
        return _vacuity_stage(vacuity, m, stmt, s3, tele, bind, common, p.info)
    return {}


def cert_module_kw(m) -> dict:
    """{"cert_module": ...} when the Cert's name is content-derived (K4-3), else {} (prove_sections' own name)."""
    return {"cert_module": m.cert_module} if m.cert_module != f"TpK_{m.rand}_Cert" else {}


def _single_replay(p: _Prepared, stmt, builds: dict, dirs: dict, *, trusted_env, manifest, elan_home, wrapper,
                   timeout, memory_mb, vacuity: Callable | None) -> dict:
    """One goal's composite replay of its three modules, and its vacuity stage (K4-0: moved from _prove_rung's
    for-else): the RungFacts fields."""
    m, info = p.m, p.info
    cm = cert_module_kw(m)
    sections = prove_sections(m.rand, **cm) if vacuity is None else prove_sections(m.rand, vacuity=True, **cm)
    common = dict(untrusted_paths=[str(dirs[k]) for k in ("stmt", "cert", "tie")], trusted_imports=["Mathlib"],
                  trusted_env=trusted_env, manifest=manifest, elan_home=elan_home, wrapper=wrapper,
                  timeout=timeout, memory_mb=memory_mb, allow_sorry=True)
    t0 = time.monotonic()
    r = run_replay([m.stmt_module, m.cert_module, m.tie_module], render_composite(sections),
                   heartbeats=DEFAULT_HEARTBEATS * len(sections), callback_takes_closure=True, **common)
    info["timings"]["replay"] = round(time.monotonic() - t0, 3)
    facts = composite_facts(sections, r)
    if vacuity is not None:
        s3, tele = vacuity_results(sections, r)
        facts.update(_vacuity_after(p, builds, facts, vacuity, stmt, s3, tele, r, common))
    return facts


def _judge_from(p: _Prepared, builds: dict, facts: dict, strict_vacuity: bool) -> tuple[RungVerdict, dict]:
    """judge on the rung's facts, its vacuity JSON, and the re-assembly when shown (rows 4-14r; K4-0: moved from
    _prove_rung). In a batch `facts["replay"]` is the goal's view of the round (its own entries and digest, bb c-1)."""
    e, m, info = p.e, p.m, p.info
    v = judge(RungFacts(emitter=e.emitter, rand=m.rand, cert_theorem=p.full, builds=builds,
                        strict_vacuity=strict_vacuity, cert_module=m.cert_module, **facts, **p.stated))
    if v.vacuity_label is not None:
        vo = facts.get("vacuity")
        info["vacuity"] = {"label_version": "v3", "outcome": vo.kind if isinstance(vo, VacuityOutcome) else "ERROR",
                           "label": v.vacuity_label, **(vo.facts if isinstance(vo, VacuityOutcome) else {})}
    if v.status in _SHOWN:
        r = facts["replay"]
        try:
            info.update(reassembly=_assemble.reassemble(m, olean_sha256=r.olean_sha256), olean_sha256=r.olean_sha256,
                        trusted_env_sha256=r.trusted_env_sha256,
                        statement_fingerprint=facts["fps"].get(f"TpK_{m.rand}.stmt"))
        except Exception as exc:                        # bb X-4: checked, but it cannot be shown; never a traceback
            v = RungVerdict(Status.GATE_ERROR, "14r", "reassemble",
                            f"checked, but the re-assembly cannot be shown: {type(exc).__name__}: {exc}"[:1500],
                            e.emitter)
    return v, info


def _cache_after(p: _Prepared, v: RungVerdict, info: dict, stmt, env: dict) -> tuple[RungVerdict, dict]:
    """K4-3, after an ALONE rung's verdict: C-2 and the store.
    - C-2: the Cert came from a hit and the verdict is not KERNEL_CHECKED: the entry is marked bad, this result is
      discarded (it is not an attempt, so no ledger line), and the same rung event is run again with the cache off;
      only that result is returned. So a hit can only give KERNEL_CHECKED or be thrown away.
    - Store: KERNEL_CHECKED from a cold Cert build whose files were kept: the entry is written (atomically).
    In a round, C-2 marks only where the round judges a goal directly, as alone would: a goal whose own build
    failed (bb f-1). A goal that does not pass its round goes alone, and C-2 marks there; a kept pass can only store
    (bb r-2)."""
    ctx = env.get("cache")
    if ctx is None or ctx.cache is None:
        return v, info
    if info.get("cache") == "hit" and v.status is not Status.KERNEL_CHECKED:
        ctx.cache.mark_bad(p.cache_key)
        v2, info2 = _prove_rung(p.e, stmt, p.ns, stated=p.stated, **dict(env, cache=None))
        info2["cache"] = f"discarded hit (row {v.row}), re-run cold"
        return v2, info2
    if v.status is Status.KERNEL_CHECKED and p.cert_files is not None:
        if ctx.cache.put(p.cache_key, p.cache_parts, p.cert_files):
            info["cache"] = "stored"
    return v, info


def _prove_prepared(p: _Prepared, stmt, *, pinned, prefix, trusted_env, manifest, elan_home, wrapper, timeout,
                    memory_mb, vacuity: Callable | None = None, strict_vacuity: bool = False,
                    cache: CacheCtx | None = None) -> tuple[RungVerdict, dict]:
    """A prepared rung's builds, composite replay, vacuity stage and verdict, alone (K4-0): _prove_rung after
    _prepare. A batch's round of one goal runs exactly this. K4-3: then C-2 and the store (_cache_after)."""
    builds: dict = {}
    facts: dict = {}
    with tempfile.TemporaryDirectory(prefix="telperion_kernel_") as root:
        builds, dirs, built = _build3(p, root, pinned=pinned, prefix=prefix, timeout=timeout, memory_mb=memory_mb,
                                      cache=cache)
        if built:
            facts = _single_replay(p, stmt, builds, dirs, trusted_env=trusted_env, manifest=manifest,
                                   elan_home=elan_home, wrapper=wrapper, timeout=timeout, memory_mb=memory_mb,
                                   vacuity=vacuity)
    v, info = _judge_from(p, builds, facts, strict_vacuity)
    env = dict(pinned=pinned, prefix=prefix, trusted_env=trusted_env, manifest=manifest, elan_home=elan_home,
               wrapper=wrapper, timeout=timeout, memory_mb=memory_mb, vacuity=vacuity, strict_vacuity=strict_vacuity,
               cache=cache)
    return _cache_after(p, v, info, stmt, env)


def _prove_rung(e: RungEvent, stmt, ns: str, *, pinned, prefix, trusted_env, manifest, elan_home, wrapper, timeout,
                memory_mb, vacuity: Callable | None = None, strict_vacuity: bool = False,
                cache: CacheCtx | None = None, stated: dict | None = None) -> tuple[RungVerdict, dict]:
    """One rung's kernel stages (module docstring, step 3; K4-0: _prepare, then _prove_prepared)."""
    p = _prepare(e, stmt, ns, cache, stated)
    if not isinstance(p, _Prepared):
        return p
    return _prove_prepared(p, stmt, pinned=pinned, prefix=prefix, trusted_env=trusted_env, manifest=manifest,
                           elan_home=elan_home, wrapper=wrapper, timeout=timeout, memory_mb=memory_mb,
                           vacuity=vacuity, strict_vacuity=strict_vacuity, cache=cache)
