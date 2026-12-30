"""The `prove --kernel` verdict of one rung (K-2 K2-7, K2_SHEET v0.3 section 8), from FIELDS only (T-3: Lean's output
is never searched), first matching row wins; exit codes; JSON; and the local ledger (n-7, m-2).

| row | condition (fields) | status | exit |
|---|---|---|---|
| 1 | input refused (validate_input, R2) | INPUT_REFUSED | 10 |
| 2 | emit-stage exception (K-0b) | GATE_ERROR | 11 |
| 3 | validate_module refused the Cert, Stmt or Tie text | GATE_ERROR | 11 |
| 3t | no tie tactic for the emitter class (section 7, stated in JSON) | NOT_TIED | 6 |
| 1u | (R2-1a a-1) the statement's provenance is not a bound kind (rendered, card, benchmark): None (the facts state none, h-1) or unsigned. After rows 2, 3, 3t and 3b's set-up, before any build: never built or checked | STATEMENT_UNSIGNED | 16 |
| 3b | the pipeline's set-up failed (env, manifest, floor: K2-8, before any rung); a build raised TimeoutExpired or OSError or ended killed by a signal (rc < 0, or rc >= 128 through the leanlock wrapper's `exit $?`: K2-9d, bb X-1); the replay timed out, was killed (the same two forms), hit an OSError, or its set-up failed | INFRA | 9 |
| 4 | Stmt build failed: rc > 0, or rc == 0 with no olean | GATE_ERROR | 11 |
| 5 | Cert build failed | KERNEL_REJECTED | 5 |
| 6 | Tie build failed (Cert built) | NOT_TIED | 6 |
| 8 | ReplayResult FAILED (a kernel rejection, an untrusted axiom, a re-declaration) | KERNEL_REJECTED | 5 |
| 9 | ReplayResult ERROR other than 3b; the composite PROTOCOL; a section RAISED or holding a foreign line | GATE_ERROR | 11 |
| 10 | the TIE line is not MATCH | GATE_ERROR | 11 |
| 11 | main's AUDIT axioms: any refused or not clean | AXIOMS_UNCLEAN | 7 |
| 11b | the whole replayed closure's axioms (ReplayResult.axioms): any refused or not clean | AXIOMS_UNCLEAN | 7 |
| 11c | main's axioms not a subset of the closure's | GATE_ERROR | 11 |
| 12 | AUDIT verdict not PASS, or main missing from it | GATE_ERROR | 11 |
| 13 | no fingerprint for stmt | GATE_ERROR | 11 |
| 13p | (R2-1a a-1) a card or benchmark provenance whose fingerprint is not the run's statement fingerprint, or a card whose env is not the run's | GATE_ERROR (provenance) | 11 |
| 13v | (K3-5) the S3 or TELE section RAISED or holds a foreign line (p-3) | GATE_ERROR | 11 |
| 3w | (K3-5) the witnessed S3 replay timed out, was killed or failed set-up (3b's forms; q-1) | INFRA | 9 |
| 14e | (K3-5) the vacuity outcome is ERROR, or not a VacuityOutcome of a known kind (q-2) | GATE_ERROR | 11 |
| 14f | (K3-5) the vacuity outcome is REFUTED: the evaluator and the kernel disagree | GATE_ERROR | 11 |
| 14i | (K3-5) the vacuity outcome is INCONSISTENT | GATE_ERROR | 11 |
| 14v | (K3-5) the vacuity outcome is VACUOUS | VACUOUS | 12 |
| 14o | (K3-5) the vacuity outcome is OPEN: KERNEL_CHECKED (stage open, K3-6), or VACUITY_OPEN with strict | 0 / 8 |
| 14 | everything passed (with a vacuity outcome: FULL) | KERNEL_CHECKED | 0 |
| 14h | (R2-1a a-1) at the unconditional exit: `found` not stated or "not read"; declared and found hypotheses differ; an author's declared V9 not the list's; FULL with hypotheses (nothing witnesses them); a CONDITIONAL vacuity label whose names are not the list's | GATE_ERROR (hypotheses) | 11 |
| 14c | (R2-1a a-1) at the unconditional exit with a non-empty, declared and found hypothesis list: no vacuity outcome, OPEN (strict or not: the list is the stronger fact, N-8), or a CONDITIONAL label naming exactly the list | CONDITIONAL | 14 |

R2-1a a-1: every KERNEL_CHECKED return goes through `_unconditional` (one exit, p-6), and the VACUITY_OPEN one too, so
a statement with hypotheses never reads KERNEL_CHECKED or VACUITY_OPEN; its rows (14h, 14c) are decided there.
| 14r | (kernel/pipeline, K2-9d bb X-4) checked, but the re-assembly cannot be shown | GATE_ERROR | 11 |

native_decide, as the K-2 block measured it (bb B-1): on Lean v4.35.0 a module that uses native_decide DECLARES an
axiom of its own (`<thm>._native.native_decide.ax_1_1`), so a replay that reaches one is FAILED, row 8, KERNEL_REJECTED
(5), before the axioms rows; it is not row 11's AXIOMS_UNCLEAN (7). Lean.ofReduceBool stays a refused name (other
toolchains or routes may still produce it; in main's axioms it is row 11, 7). In the product path validate refuses the
native_decide token before any build (11).

Row 3t is section 7's "an emitter class with no entry cannot be tied: NOT_TIED (6)", placed where it is decided
(before any build). Row 3b's replay cases are read from ReplayResult.detail as run_replay words them (the set-up
failure, "replay did not finish", "lean exited -N", the copy OSError): run_replay has no other field for them.

The ledger: KERNEL_REJECTED and NOT_TIED attempts, one JSON line each, appended to
$TELPERION_HOME/kernel_ledger.jsonl (default ~/.telperion/kernel_ledger.jsonl), created 0600, never followed through
a symlink. It holds the user's input; nothing in Telperion reads it back or sends it anywhere.
TELPERION_KERNEL_LEDGER=off writes nothing (it changes no verdict)."""
from __future__ import annotations

import json
import os
import re
import subprocess
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

from ..checks.audit import AuditResult
from ..checks.build import BuildResult
from ..checks.fingerprint import Fingerprints
from ..checks.lean_replay import ReplayResult
from ..statement_authors import STATEMENT_AUTHORS
from ..trust.claims import KERNEL_EXIT, Status
from ..trust.policy import classify_axioms
from ..trust.provenance import BOUND, v9_of
from .composite import plan_of, section_results, split_sections
from .prove_plan import attributed as _attributed
from .identity import TieResult

BUILD_STAGES = ("stmt", "cert", "tie")
_REPLAY_INFRA = tuple(re.compile(p) for p in (r"cannot set up the replay", r"replay did not finish",
                                               r"(?:list run: )?lean exited (?:-\d+|12[89]|1[3-9]\d|2\d\d)\b",
                                               r"cannot copy or hash a listed untrusted file"))
_BUILD_FAIL = {"stmt": ("4", Status.GATE_ERROR), "cert": ("5", Status.KERNEL_REJECTED), "tie": ("6", Status.NOT_TIED)}


@dataclass(frozen=True)
class RungFacts:
    """Everything one rung's verdict is read from. A stage that did not run is None (or absent from `builds`)."""
    emitter: str
    rand: str | None = None
    cert_theorem: str | None = None
    input_refused: str | None = None
    emit_error: str | None = None
    validate_refused: str | None = None
    no_tie_tactic: bool = False
    setup_error: str | None = None                      # the pipeline's own set-up (pinned env, manifest)
    cert_module: str | None = None                      # K4-3: the Cert's module name (default TpK_<rand>_Cert)
    builds: dict = field(default_factory=dict)          # stage -> BuildResult | TimeoutExpired | OSError
    replay: ReplayResult | None = None
    protocol: str | None = None
    section_errors: tuple = ()
    audit: object = None                                # AuditResult or ValueError
    tie: object = None                                  # TieResult
    fps: object = None                                  # Fingerprints or ValueError
    vacuity_section_errors: tuple = ()                  # K3-5 p-3: the S3 and TELE sections' RAISED / foreign lines
    witness_infra: str | None = None                    # K3-5 p-6: the witnessed replay's INFRA detail (row 3w)
    vacuity: object = None                              # K3-5: the injected VacuityOutcome; None is K-2's path (q-3)
    strict_vacuity: bool = False                        # K3-5: --strict-vacuity (its CLI flag lands at K3-6)
    # R2-1a a-1 (h-1): each default does NOT grant. No provenance is row 1u; `found` not stated is row 14h.
    provenance: object = None                           # trust.provenance.Provenance, stated by pipeline._input only
    hypotheses: tuple = ()                              # the declared registry hypothesis names
    found: object = None                                # "guards", "not read", or a tuple of registry binders found


VACUITY_KINDS = ("ERROR", "REFUTED", "INCONSISTENT", "VACUOUS", "OPEN", "FULL", "CONDITIONAL")   # R2-1a a-1
_COND_LABEL = re.compile(r"verified; non-vacuity CONDITIONAL on: (?P<names>.+)")
_CONDITIONAL_WEAKNESS = "joint satisfiability not shown; no refutation attempt run"     # Q-3, while C-2's are not_run


@dataclass(frozen=True)
class VacuityOutcome:
    """Label v3's outcome for one rung, computed above the kernel layer (kernel_vacuity, p-4) and handed to judge as
    a field. `kind` is one of VACUITY_KINDS; `label` is the label v3 text; `facts` are for K3-6's JSON."""
    kind: str
    label: str
    detail: str = ""
    facts: dict = field(default_factory=dict)


@dataclass(frozen=True)
class RungVerdict:
    status: Status
    row: str
    stage: str
    detail: str
    emitter: str
    attributed: bool | None = None
    axioms: tuple | None = None
    vacuity_label: str | None = None                   # K3-5: label v3's text; None is K-2's unexamined label

    @property
    def exit_code(self) -> int:
        return KERNEL_EXIT[self.status]

    @property
    def telperion_bug(self) -> bool:
        return self.status in (Status.GATE_ERROR, Status.KERNEL_REJECTED)

    @property
    def label(self) -> str:
        checked = self.status in (Status.KERNEL_CHECKED, Status.VACUOUS, Status.VACUITY_OPEN, Status.CONDITIONAL)
        attributed = ("" if self.attributed else "attributed=false; ") if checked else ""
        if self.status is Status.CONDITIONAL:          # R2-1a a-1 (Q-3): the label prints the weakness
            tail = f" | {self.vacuity_label}" if self.vacuity_label is not None else ""
            return f"CONDITIONAL; {_CONDITIONAL_WEAKNESS}; {attributed}hypotheses: {self.detail}{tail}"
        if self.vacuity_label is not None:
            return f"{self.status.value}; {attributed}{self.vacuity_label}"
        if self.status is Status.KERNEL_CHECKED:
            return "KERNEL_CHECKED; " + attributed + "vacuity not examined"
        return self.status.value

    def to_json(self) -> dict:
        return {"emitter": self.emitter, "status": self.status.value, "exit": self.exit_code, "row": self.row,
                "stage": self.stage, "detail": self.detail, "telperion_bug": self.telperion_bug,
                "attributed": self.attributed, "axioms": None if self.axioms is None else list(self.axioms),
                "label": self.label}


def exit_code(status: Status) -> int:
    """The --kernel exit code of `status` (trust.claims.KERNEL_EXIT); KeyError for a status --kernel never gives."""
    return KERNEL_EXIT[status]


def _build_infra(b) -> str | None:
    if isinstance(b, (subprocess.TimeoutExpired, OSError)):
        return f"{type(b).__name__}: {b}"
    if isinstance(b, BuildResult) and (b.rc < 0 or b.rc >= 128):
        sig = -b.rc if b.rc < 0 else b.rc - 128
        return f"killed by signal {sig} (exit {b.rc})"
    return None


def _bad(axioms) -> list[str]:
    _clean, refused, other = classify_axioms(list(axioms))
    return sorted(set(refused) | set(other))


bad_axioms = _bad                                      # K4-1 (bb e-5): the public name kernel/batch.py imports


def _found_names(found) -> tuple | None:
    """The registry binders `found` names: () for the kind's guards only, the tuple itself, or None (not stated,
    "not read", or another value: the reading is missing, which is not "none")."""
    if found == "guards":
        return ()
    if isinstance(found, tuple) and all(isinstance(x, str) for x in found):
        return found
    return None


def _binding_problem(f: RungFacts) -> str | None:
    """Row 13p (p-3): a card or a benchmark item binds the STATEMENT, so its fingerprint must be the run's (and a
    card's env the run's)."""
    kind = getattr(f.provenance, "kind", None)
    if kind not in ("card", "benchmark"):
        return None
    data = f.provenance.data
    fp = f.fps.get(f"TpK_{f.rand}.stmt") if isinstance(f.fps, Fingerprints) else None
    if data.get("fingerprint") != fp:
        return f"the {kind}'s statement fingerprint is not this run's ({str(data.get('fingerprint'))[:12]} != {str(fp)[:12]})"
    env = getattr(f.replay, "trusted_env_sha256", None)
    if kind == "card" and data.get("env_digest") != env:
        return f"the card's env is not this run's ({str(data.get('env_digest'))[:12]} != {str(env)[:12]})"
    return None


def _unconditional(f: RungFacts, v, row: str, status: Status, stage: str, detail: str, vo=None, **kw) -> RungVerdict:
    """R2-1a a-1 (p-6): the ONE exit of the statuses that would otherwise say the statement holds unconditionally
    (KERNEL_CHECKED at rows 14 and 14o, and VACUITY_OPEN at 14o). It returns `status` only for a bound kind whose
    declared hypothesis list is empty and found to be the guards only; otherwise row 14h (GATE_ERROR, hypotheses) or
    row 14c (CONDITIONAL), by v0.2 2.5.2's table."""
    def h(why):
        return v("14h", Status.GATE_ERROR, "hypotheses", why[:1500], **kw)

    found = _found_names(f.found)
    if found is None:
        return h(f"the statement's binders were not read ({f.found!r}); not read is not none")
    declared = tuple(f.hypotheses)
    if sorted(declared) != sorted(found):
        return h(f"the declared hypotheses {list(declared)} are not the ones found {list(found)}")
    if f.provenance.kind == "rendered":
        author = STATEMENT_AUTHORS.get(f.provenance.data.get("renderer"))
        if author is None or author.v9 != v9_of(declared):
            return h(f"the author declares V9 {getattr(author, 'v9', None)}, not {v9_of(declared)} of the list")
    if vo is not None and vo.kind == "CONDITIONAL":
        m = _COND_LABEL.fullmatch(vo.label.split(" | ")[0])
        names = tuple(x.strip() for x in m.group("names").split(",")) if m else None
        if not declared or names is None or sorted(names) != sorted(declared):
            return h(f"the vacuity label's names {names} are not the hypothesis list {list(declared)}")
        return v("14c", Status.CONDITIONAL, "conditional", ", ".join(declared), **kw)
    if not declared:
        return v(row, status, stage, detail, **kw)
    if vo is not None and vo.kind == "FULL":
        return h("FULL with hypotheses: nothing witnesses them (C-2)")
    return v("14c", Status.CONDITIONAL, "conditional", ", ".join(declared), **kw)


def judge(f: RungFacts) -> RungVerdict:
    """The rung's verdict: the first row of the module docstring's table that matches."""
    def v(row, status, stage, detail, **kw):
        return RungVerdict(status, row, stage, detail, f.emitter, **kw)

    if f.input_refused is not None:
        return v("1", Status.INPUT_REFUSED, "input", f.input_refused)
    if f.emit_error is not None:
        return v("2", Status.GATE_ERROR, "emit", f.emit_error)
    if f.validate_refused is not None:
        return v("3", Status.GATE_ERROR, "validate", f.validate_refused)
    if f.no_tie_tactic:
        return v("3t", Status.NOT_TIED, "tie_tactic", f"no tie tactic for {f.emitter}")
    if f.setup_error is not None:
        return v("3b", Status.INFRA, "setup", f.setup_error)
    if getattr(f.provenance, "kind", None) not in BOUND:       # R2-1a a-1: row 1u, before any build (h-1)
        why = getattr(f.provenance, "data", {}).get("why") if f.provenance is not None else None
        return v("1u", Status.STATEMENT_UNSIGNED, "statement", why or "no provenance was stated for the statement")
    for stage in BUILD_STAGES:
        b = f.builds.get(stage)
        if b is not None and not isinstance(b, (BuildResult, subprocess.TimeoutExpired, OSError)):
            raise ValueError(f"build {stage}: not a BuildResult, TimeoutExpired or OSError: {b!r}")
        why = _build_infra(b)
        if why:
            return v("3b", Status.INFRA, f"build_{stage}", f"the {stage} build: {why}")
    r = f.replay
    if r is not None and r.status == "ERROR" and any(p.match(r.detail) for p in _REPLAY_INFRA):
        return v("3b", Status.INFRA, "replay", r.detail[:1500])
    for stage in BUILD_STAGES:
        b = f.builds.get(stage)
        if b is not None and not b.ok:
            row, status = _BUILD_FAIL[stage]
            why = f"exit {b.rc}" if b.rc else "exit 0 but no olean"
            return v(row, status, f"build_{stage}", f"the {stage} module did not build ({why})")
    if r is None or any(f.builds.get(s) is None for s in BUILD_STAGES):
        return v("9", Status.GATE_ERROR, "replay", "the builds or the replay did not run")
    if r.status == "FAILED":
        return v("8", Status.KERNEL_REJECTED, "replay", r.detail[:1500])
    if r.status != "OK":
        return v("9", Status.GATE_ERROR, "replay", f"replay {r.status}: {r.detail[:1500]}")
    if f.protocol is not None:
        return v("9", Status.GATE_ERROR, "replay", f"composite PROTOCOL: {f.protocol}")
    if f.section_errors:
        return v("9", Status.GATE_ERROR, "replay", "; ".join(f.section_errors)[:1500])
    if not isinstance(f.tie, TieResult) or f.tie.status != "MATCH":
        return v("10", Status.GATE_ERROR, "tie", f"TIE {getattr(f.tie, 'status', None)}: "
                                                   f"{getattr(f.tie, 'detail', f.tie)}")
    main = f"TpK_{f.rand}.main"
    a = f.audit if isinstance(f.audit, AuditResult) else None
    t = next((x for x in a.targets if x.name == main and x.kind != "missing"), None) if a else None
    if t is not None:
        bad = _bad(t.axioms)
        if bad:
            return v("11", Status.AXIOMS_UNCLEAN, "axioms", f"main's axioms include {bad} (main uses it)",
                     axioms=tuple(bad))
    bad = _bad(r.axioms or [])
    if bad:
        uses = t is not None and bool(set(bad) & set(t.axioms))
        return v("11b", Status.AXIOMS_UNCLEAN, "axioms", f"the replayed closure's axioms include {bad}; "
                 + ("main uses it" if uses else "main does not use it"), axioms=tuple(bad))
    if t is not None and not set(t.axioms) <= set(r.axioms or []):
        return v("11c", Status.GATE_ERROR, "axioms", f"main's axioms {sorted(t.axioms)} are not in the closure's "
                                                     f"{sorted(r.axioms or [])}")
    if a is None or a.verdict != "PASS" or t is None:
        why = f.audit if a is None else f"verdict {a.verdict or 'none'}, main {'present' if t else 'missing'}"
        return v("12", Status.GATE_ERROR, "audit", f"audit: {why}"[:1500])
    if not isinstance(f.fps, Fingerprints) or f"TpK_{f.rand}.stmt" not in f.fps:
        return v("13", Status.GATE_ERROR, "fingerprint", f"no fingerprint for stmt: {f.fps}"[:1500])
    bind = _binding_problem(f)                          # R2-1a a-1: row 13p (p-3)
    if bind is not None:
        return v("13p", Status.GATE_ERROR, "provenance", bind[:1500])
    if f.vacuity_section_errors:                        # p-3: after row 13, so AUDIT, TIE and FP each passed
        return v("13v", Status.GATE_ERROR, "vacuity", "; ".join(f.vacuity_section_errors)[:1500])
    if f.witness_infra is not None:                     # q-1: only once rows 4-13 and 13v have passed
        return v("3w", Status.INFRA, "replay_witness", f.witness_infra[:1500])
    checked = dict(attributed=_attributed(a, f.rand, f.cert_theorem, f.cert_module), axioms=tuple(sorted(t.axioms)))
    vo = f.vacuity
    if vo is None:
        return _unconditional(f, v, "14", Status.KERNEL_CHECKED, "checked", "", **checked)
    if not isinstance(vo, VacuityOutcome) or vo.kind not in VACUITY_KINDS:       # q-2
        why = f"the vacuity stage gave {vo!r}"[:500]
        return v("14e", Status.GATE_ERROR, "vacuity", why, vacuity_label=f"ERROR | {why}")
    lab = dict(vacuity_label=vo.label)
    if vo.kind == "ERROR":
        return v("14e", Status.GATE_ERROR, "vacuity", (vo.detail or vo.label)[:1500], **lab)
    if vo.kind == "REFUTED":
        return v("14f", Status.GATE_ERROR, "refuted", (vo.detail or vo.label)[:1500], **lab)
    if vo.kind == "INCONSISTENT":
        return v("14i", Status.GATE_ERROR, "inconsistent", (vo.detail or vo.label)[:1500], **lab)
    if vo.kind == "VACUOUS":
        return v("14v", Status.VACUOUS, "vacuous", vo.detail[:1500], **checked, **lab)
    if vo.kind == "OPEN":
        if f.strict_vacuity:
            return _unconditional(f, v, "14o", Status.VACUITY_OPEN, "open", vo.detail[:1500], vo, **checked, **lab)
        return _unconditional(f, v, "14o", Status.KERNEL_CHECKED, "open", vo.detail[:1500], vo, **checked,
                              **lab)                    # K3-6 u-2: says open
    return _unconditional(f, v, "14", Status.KERNEL_CHECKED, "checked", "", vo, **checked, **lab)


def composite_facts(sections, replay: ReplayResult) -> dict:
    """The RungFacts fields read from one composite replay of the --kernel plan (kernel/prove_plan)."""
    results = dict(zip([s.key for s in sections], section_results(sections, replay)))
    protocol, errors, vacuity_errors = None, [], []
    if replay.status == "OK":
        slices, protocol = split_sections(replay.output, replay.tag, plan_of(sections), sections)
        for i, sl in sorted((slices or {}).items()):
            into = vacuity_errors if sl.key in ("S3", "TELE") else errors      # K3-5 p-3: split by section
            if sl.raised is not None:
                into.append(f"{sl.key} section RAISED: {sl.raised}")
            elif sl.foreign is not None:
                into.append(f"{sl.key} section holds a foreign protocol line: {sl.foreign}")
    return {"replay": replay, "protocol": protocol, "section_errors": tuple(errors),
            "vacuity_section_errors": tuple(vacuity_errors), "audit": results.get("AUDIT"), "tie": results.get("TIE"),
            "fps": results.get("FP")}


def vacuity_results(sections, replay: ReplayResult):
    """(S3 columns, TELE result) of one composite with the vacuity plan, or (None, None) without it."""
    results = dict(zip([s.key for s in sections], section_results(sections, replay)))
    return results.get("S3"), results.get("TELE")


# ---------------------------------------------------------------- the ledger (n-7, m-2)
LEDGER_STATUSES = (Status.KERNEL_REJECTED, Status.NOT_TIED)


def ledger_path() -> Path | None:
    """$TELPERION_HOME/kernel_ledger.jsonl (default ~/.telperion/...), or None when TELPERION_KERNEL_LEDGER=off."""
    if os.environ.get("TELPERION_KERNEL_LEDGER") == "off":
        return None
    home = os.environ.get("TELPERION_HOME")
    return (Path(home) if home else Path.home() / ".telperion") / "kernel_ledger.jsonl"


def ledger_entry(*, expression: str, symbols, name: str, emitter: str, checked_modules, status: Status) -> dict:
    return {"expression": expression, "symbols": list(symbols), "name": name, "emitter": emitter,
            "checked_modules": list(checked_modules), "status": status.value,
            "utc": datetime.now(timezone.utc).isoformat(timespec="seconds")}


def append_ledger(entry: dict) -> Path | None:
    """Append `entry` (a KERNEL_REJECTED or NOT_TIED attempt) as one JSON line; the path written, or None when off.
    The file is opened append-only, created 0600, and never through a symlink (O_NOFOLLOW)."""
    if entry.get("status") not in {s.value for s in LEDGER_STATUSES}:
        raise ValueError(f"the ledger records only {[s.value for s in LEDGER_STATUSES]}, not {entry.get('status')!r}")
    p = ledger_path()
    if p is None:
        return None
    flags = os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW
    try:
        fd = os.open(p, flags, 0o600)
    except FileNotFoundError:                           # the folder is made only after the path itself was allowed
        p.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        fd = os.open(p, flags, 0o600)
    try:
        os.fchmod(fd, 0o600)
        os.write(fd, (json.dumps(entry, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8"))
    finally:
        os.close(fd)
    return p
