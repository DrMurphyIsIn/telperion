"""`prove(units)`: several `prove --kernel` goals with one composite replay per round (K-4 K4-0; K4_SHEET v0.3
sections 2.2, 2.3, 2.5; K4_0_NOTE v0.2; bb's review ecca937e c-1..c-5). On fakes only so far: the batch composite
below is new Lean-facing text, and its first contact with Lean is the K-4 block.

`prove_batch(units, ...)`:
1. the API's guards, before anything runs: a goal list, distinct names, `round_max` an integer of at least 1;
2. per goal, the input (pipeline._input): a refusal is that goal's INPUT_REFUSED, and it never enters a round;
3. the set-up, once (pipeline._setup): a failure is INFRA for every goal not already final (bb c-2);
4. rounds. Each live goal advances its own lazy rung source to its next rung that needs Lean: a certify refusal is
   recorded, a stage error or a text-stage verdict (rows 3, 3t) is an attempt judged at once. The goals holding such
   a rung are cut, in input order, into rounds of at most `round_max`.
   - A round of ONE goal runs pipeline._prove_prepared: the single-goal path, byte for byte (bb Q-6).
   - A round of two or more: each goal's three builds; a goal whose build fails is judged from its builds and leaves
     the round. Then ONE composite replay of every remaining goal's modules, one group of sections per goal
     (`render_batch`). Before any goal is judged, a fact of the whole replay that cannot be given to one goal (the
     replay not OK, the demux PROTOCOL, or the closure's own axioms holding a refused or unclean name: row 11b) makes
     every goal of the round re-run ALONE through pipeline._prove_rung, the measured path; the round's result is
     discarded and nothing is judged or ledgered from it (sheet 2.3). Otherwise each goal's facts are read from its
     own five sections, with `replay` its own view of the round: its entries of the closure and their digest (F-5,
     bb c-1), the same meaning as alone.
   - K4-1, the witnessed step (W-2; K4_1_NOTE v0.1, bb dbb43ae4): the goals whose facts pre-judge to row 14 and that
     have symbols need R2's witness. Two or more: ONE witnessed replay over their modules, one WitnessedS3Section
     per goal (`render_witnessed`); exactly one: its alone witnessed run (pipeline._alone_witness), bound to its view.
     A whole-replay fact of the W-2 run (not OK, PROTOCOL) re-runs every built goal of the round alone. Each W-2 goal
     reads its own slice: not OK, not tied to it by its nonce, or not bound to its own composite view (c-1) sends that
     goal alone; otherwise its columns go to pipeline._vacuity_outcome. Its timings.replay_witness is the round's
     W-2 time, and its batch object says `witnessed_shared`.
   - Rule B-1 (sheet v0.4 2.3a, bb j-1): each goal is judged, and its result is KEPT only if it is KERNEL_CHECKED
     with vacuity FULL (or no vacuity stage asked for). Any other result of the round is discarded, unjudged as an
     attempt and unledgered, and the goal is re-run alone on the same rung event; only that result is its attempt
     (fell_back true, why = the row the round gave). The order is fixed: builds; the composite; whole-replay facts;
     per goal facts and pre-judge; the witnessed step; outcome and judge; the filter; the single re-runs. Nothing is
     added to a goal's state and no ledger line written before the filter (both happen in prove_batch, after
     _run_round returns). What stays judged directly: everything before the builds, and the goal's own builds.
   Each goal's verdict follows pipeline._GoalState, the rule a goal follows alone.
K4-1b (K4_1b_NOTE v0.1 24438f39; bb 358f741a k-1..k-3): every section a round reads, in its composite and in W-2, is a
TiedSection: the inner section's text unchanged plus a tied run that prints `SLICE <nonce>` first, and a parser that
requires that line first and exactly once. So a goal's slice is tied to it by content, not only by its position in
the plan (sheet v0.4 2.3a, the pass guard). The alone path (one goal, or a round of one) has no tie: its text is
render_composite's, byte for byte.
bb e-3: in a round, row 11c (main's axioms are a subset of the closure's) is read against the round's closure, which is
wider than the goal's own. No trust is lost (row 11b cleared the whole round's closure; row 11 is per goal), but the
check is weaker than alone. Under B-1 that weaker check can only keep a pass, never decide a failure.
The round's composite has the same timeout as one goal (bb c-5). bb n-1: in a round, a goal's S3 and TELE probes run
in an environment that also holds the other goals' modules, so that its PROBE columns equal its alone ones is a
MEASURED property (the block's B2), not one by construction.

`batch_exit(codes)`: 0 if every goal's exit is 0, else the first of 9, 10, 11, 5, 6, 7, 12, 8, 2, 3, 4 present
(sheet Q-3)."""
from __future__ import annotations

import copy
import re
import secrets
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

from ..checks.lean_replay import closure_digest
from ..checks.negation_probe import ProbeSpec
from ..trust.claims import Status
from ..trust.policy import BATCH_MAX, DEFAULT_HEARTBEATS, DEFAULT_MEMORY_MB
from . import pipeline as P
from .composite import WRAPPER, plan_of, split_sections
from .render_ref import r2_witness
from .sections import Section, WitnessedS3Section, view_of
from .verdict import RungFacts, RungVerdict, bad_axioms, judge

EXIT_ORDER = (9, 10, 16, 11, 5, 6, 7, 12, 8, 14, 2, 3, 4)    # R2-1a a-1: 16 and 14 placed; 15 is reserved (raises)


def batch_exit(codes) -> int:
    """The exit code of a batch from its goals' own exit codes (sheet Q-3); ValueError for a code no goal gives."""
    codes = list(codes)
    unknown = sorted({c for c in codes if c != 0 and c not in EXIT_ORDER})
    if unknown:
        raise ValueError(f"not a prove --kernel exit code: {unknown}")
    return next((c for c in EXIT_ORDER if c in codes), 0)


@dataclass(frozen=True)
class BatchInfo:
    """The JSON `batch` object of one goal: the last round it took part in (None if none) and that round's size;
    whether that round fell back to single runs, and why; the round composite's own closure digest (None unless a
    composite of two or more goals judged this goal); and whether its witnessed replay was the round's shared one
    (K4-1 W-2, bb j-3: its timings.replay_witness is then the round's)."""
    round: int | None = None
    size: int | None = None
    fell_back: bool = False
    why: str | None = None
    round_olean_sha256: str | None = None
    witnessed_shared: bool = False
    round_max: int | None = None                  # K4-2 (bb p-3): the effective round size of this batch

    def to_json(self) -> dict:
        return {"round": self.round, "size": self.size, "fell_back": self.fell_back, "why": self.why,
                "round_olean_sha256": self.round_olean_sha256, "witnessed_shared": self.witnessed_shared,
                "round_max": self.round_max}


# ---------------------------------------------------------------- the batch composite (F-9, F-10)
_BASE = {"AUDIT": "Audit", "TIE": "Tie", "FP": "Fingerprint", "PROBE": "Probe", "S3": "S3", "TELE": "Tele"}


def _bns(section, i: int) -> str:
    """F-10: every section's namespace takes its global index, so two goals' AUDIT, TIE and FP never share one."""
    return f"{_BASE[section.key]}_{i}"


def batch_plan(groups) -> tuple[list, list]:
    """(the sections in run order, the plan [(key, index)]) for one group of sections per goal. ValueError for fewer
    than two groups, a group not in composite's own order (F-9: composite's check, per goal), or a (key, subject)
    in two groups."""
    groups = [list(g) for g in groups]
    if len(groups) < 2:
        raise ValueError("a batch composite needs at least two goals")
    flat: list = []
    for g in groups:
        plan_of([s.inner if isinstance(s, TiedSection) else s for s in g])   # K4-1c: composite's check, on the plain
        flat += g                                                             # sections (a composite takes no wrapper)
    seen = [(s.key, s.subject) for s in flat]
    dup = sorted({x for x in seen if seen.count(x) > 1})
    if dup:
        raise ValueError(f"a batch composite holds a (key, subject) section twice: {dup}")
    return flat, [(s.key, i) for i, s in enumerate(flat)]


def render_batch(groups, heartbeats: int = DEFAULT_HEARTBEATS) -> str:
    """The batch composite callback: render_composite's shape, every section in plan order under an indexed
    namespace."""
    flat, _plan = batch_plan(groups)
    parts = [s.render(_bns(s, i)) for i, s in enumerate(flat)]
    calls = [f'  TelperionK.runSection "{s.key}" {i} '
             f'(TelperionK.{_bns(s, i)}.{getattr(s, "run_name", "run")}{" c" if s.takes_closure else ""})'
             for i, s in enumerate(flat)]
    return ("\n".join(parts) + "\n" + WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats))) + "\n"
            + "open Lean Meta Elab Term in\n"
            + "def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit := do\n"
            + "\n".join(calls) + "\n")


# ---------------------------------------------------------------- K4-1b: the content tie (TiedSection)
_SLICE = "SLICE "


class TiedSection(Section):
    """K4-1b: any section a round reads, tied to its goal by content (sheet v0.4 2.3a; bb 358f741a).
    - `render(ns)`: the inner section's text, not changed by one byte, then, in the inner's own namespace, `runTied`,
      which prints `SLICE <nonce>` (a tagged line, so it lands in the slice's `lines`, never in its raw `output`) and
      then calls the inner's `run` (with the closure if the inner takes it).
    - `parse(view)`: for an OK view, the first line must be exactly `SLICE <nonce>` and no other line may begin
      `SLICE `; else ValueError ("the slice is not this goal's"). The line is removed and the rest goes to the inner
      parser. A non-OK view (the replay not OK, PROTOCOL, RAISED, foreign) goes to the inner parser as it is.
    - `foreign(line, tagged)`: its own tie line is not foreign; anything else is as the inner says.
    The tie is only as good as the nonce being unknown to anything built: bb k-3, a TiedSection is constructed only in
    _run_round AFTER the round's builds have ended, and for the round's witnessed replay (W-2) after the round's
    composite; no section object of a round is made before then. The nonce is 32 lowercase hex characters, drawn here
    (secrets.token_hex) unless given."""
    run_name = "runTied"

    def __init__(self, inner: Section, *, nonce: str | None = None):
        self.inner = inner
        self.nonce = secrets.token_hex(16) if nonce is None else nonce
        if not re.fullmatch(r"[0-9a-f]{32}", self.nonce):
            raise ValueError(f"a tie nonce must be 32 lowercase hex characters, not {self.nonce!r}")
        self.key, self.subject, self.takes_closure = inner.key, inner.subject, inner.takes_closure
        self.tie = f"{_SLICE}{self.nonce}"

    def render(self, ns: str) -> str:
        sig = "(c : TelperionReplay.Closure) " if self.takes_closure else ""
        call = "run c" if self.takes_closure else "run"
        return (self.inner.render(ns)
                + f"\nnamespace TelperionK.{ns}\n"
                + "/-- K4-1b: the section's content tie, printed first; then the section's own run. -/\n"
                + f"def runTied {sig}: Lean.Elab.Term.TermElabM Unit := do\n"
                + f'  TelperionReplay.line "{self.tie}"\n'
                + f"  {call}\n"
                + f"end TelperionK.{ns}\n")

    def parse(self, view):
        if view.status == "OK":
            ties = [ln for ln in view.lines if ln.startswith(_SLICE)]
            if not view.lines or view.lines[0] != self.tie or len(ties) != 1:
                raise ValueError(f"the slice is not this goal's: want first line {self.tie!r}, got "
                                 f"{(view.lines[0] if view.lines else None)!r} ({len(ties)} SLICE line(s))")
            view = copy.copy(view)
            view.lines = list(view.lines[1:])
        return self.inner.parse(view)

    def foreign(self, line: str, tagged: bool) -> bool:
        if tagged and line == self.tie:
            return False
        return self.inner.foreign(line, tagged)


def _witnessed_inner(s):
    return s.inner if isinstance(s, TiedSection) else s


# ---------------------------------------------------------------- K4-1: the round's witnessed replay (W-2)
def witness_plan(sections) -> list:
    """The W-2 plan [("S3", i)] in run order. ValueError for fewer than two sections, a section that is not a
    TiedSection around a WitnessedS3Section (K4-1b: W-2 is always tied), or two sections of one subject."""
    sections = list(sections)
    if len(sections) < 2:
        raise ValueError("a round's witnessed replay needs at least two goals (one goal runs its witnessed replay alone)")
    if not all(isinstance(s, TiedSection) and isinstance(s.inner, WitnessedS3Section) for s in sections):
        raise ValueError("a round's witnessed replay holds TiedSection(WitnessedS3Section) sections only")
    subj = [s.subject for s in sections]
    dup = sorted({x for x in subj if subj.count(x) > 1})
    if dup:
        raise ValueError(f"a round's witnessed replay holds a subject twice: {dup}")
    return [(s.key, i) for i, s in enumerate(sections)]


def render_witnessed(sections, heartbeats: int = DEFAULT_HEARTBEATS) -> str:
    """The W-2 callback: each goal's tied witnessed S3 section under `S3W_<i>`, the wrapper, and the callback running
    each section's tied run in order."""
    sections = list(sections)
    witness_plan(sections)
    parts = [s.render(f"S3W_{i}") for i, s in enumerate(sections)]
    calls = [f'  TelperionK.runSection "{s.key}" {i} (TelperionK.S3W_{i}.{s.run_name})' for i, s in enumerate(sections)]
    return ("\n".join(parts) + "\n" + WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats))) + "\n"
            + "open Lean Meta Elab Term in\n"
            + "def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit := do\n"
            + "\n".join(calls) + "\n")


def passes(v, info: dict, vacuity) -> bool:
    """Rule B-1 (sheet v0.4 2.3a): a round's result for a goal is kept only if it is KERNEL_CHECKED with vacuity FULL,
    or KERNEL_CHECKED with no vacuity stage asked for."""
    if v.status is not Status.KERNEL_CHECKED:
        return False
    if vacuity is None:
        return True
    vj = info.get("vacuity")
    return isinstance(vj, dict) and vj.get("outcome") == "FULL"


def _round_fact(r, flat, plan):
    """(why, slices): why the round's replay cannot be judged per goal (sheet 2.3), or None and its slices."""
    if r.status != "OK":
        return f"the round's composite replay ended {r.status}: {r.detail}"[:500], None
    slices, why = split_sections(r.output, r.tag, plan, flat)
    if slices is None:
        return f"the round's composite is PROTOCOL: {why}"[:500], None
    bad = bad_axioms(r.axioms or [])
    if bad:
        return f"the round's replayed closure's axioms include {bad} (row 11b)"[:500], None
    return None, slices


def goal_entries(r, m) -> list:
    """The round closure's entries of one goal's three modules (F-5)."""
    mods = {m.stmt_module, m.cert_module, m.tie_module}
    return [list(e) for e in (r.olean_closure or []) if e[0] in mods]


def goal_view(r, m):
    """The round's replay as one goal sees it (bb c-1): its own closure entries and their digest; all else the
    round's."""
    ents = goal_entries(r, m)
    v = copy.copy(r)
    v.olean_closure = ents
    v.olean_sha256 = closure_digest(ents) if ents else None
    return v


def goal_facts(group, start: int, slices: dict, r, view) -> tuple[dict, object, object]:
    """(the RungFacts fields of one goal, its S3 result, its TELE result), read from its own slices only (the logic of
    verdict.composite_facts on the goal's sections; the round's PROTOCOL is a whole-replay fact)."""
    results, errors, vacuity_errors = {}, [], []
    for k, s in enumerate(group):
        sl = slices[start + k]
        try:
            results[s.key] = s.parse(view_of(r, sl, None))
        except ValueError as exc:
            results[s.key] = exc
        into = vacuity_errors if sl.key in ("S3", "TELE") else errors
        if sl.raised is not None:
            into.append(f"{sl.key} section RAISED: {sl.raised}")
        elif sl.foreign is not None:
            into.append(f"{sl.key} section holds a foreign protocol line: {sl.foreign}")
    facts = {"replay": view, "protocol": None, "section_errors": tuple(errors),
             "vacuity_section_errors": tuple(vacuity_errors), "audit": results.get("AUDIT"), "tie": results.get("TIE"),
             "fps": results.get("FP")}
    return facts, results.get("S3"), results.get("TELE")


# ---------------------------------------------------------------- rounds
@dataclass
class _Goal:
    idx: int
    unit: object
    out: object
    stmt: object = None
    ns: str | None = None
    state: object = None
    it: object = None
    done: bool = False
    info: BatchInfo = field(default_factory=BatchInfo)


def _next_prepared(g: _Goal, cache=None):
    """Advance the goal's rung source to its next rung that needs Lean (a _Prepared), judging on the way what needs
    none; None when the goal is final or its rungs are exhausted."""
    for e in g.it:
        if e.refused is not None:
            g.state.refuse(e)
            continue
        if e.stage_error is not None:
            if g.state.add(e, P._stage_error(e), {}):
                g.done = True
                return None
            continue
        p = P._prepare(e, g.stmt, g.ns, cache, P._stated(g.out))
        if isinstance(p, P._Prepared):
            return p
        v, info = p
        if g.state.add(e, v, info):
            g.done = True
            return None
    g.done = True
    return None


def _run_round(chunk, env: dict) -> dict:
    """One round of two or more goals: {goal index: (verdict, info, fell_back, why, round digest, witnessed_shared)},
    in the fixed order of the module docstring (rule B-1 last)."""
    vacuity, strict = env["vacuity"], env["strict_vacuity"]
    out: dict = {}
    alone: dict = {}                                      # goal index -> why it goes alone (B-1)
    with tempfile.TemporaryDirectory(prefix="telperion_kernel_batch_") as root:
        built = []
        for g, p in chunk:
            groot = Path(root) / p.m.rand
            groot.mkdir()
            builds, dirs, ok = P._build3(p, groot, pinned=env["pinned"], prefix=env["prefix"], timeout=env["timeout"],
                                         memory_mb=env["memory_mb"], cache=env.get("cache"))
            if ok:
                built.append((g, p, builds, dirs))
            else:                                         # the goal's own builds: judged directly (B-1),
                v, info = P._judge_from(p, builds, {}, strict)       # then C-2 and the store as alone (bb f-1)
                out[g.idx] = (*P._cache_after(p, v, info, g.stmt, env), False, None, None, False)
        common_env = dict(trusted_env=env["trusted_env"], manifest=env["manifest"], elan_home=env["elan_home"],
                          wrapper=env["wrapper"], timeout=env["timeout"], memory_mb=env["memory_mb"])
        if len(built) == 1:                               # the single path over its own modules: alone
            g, p, builds, dirs = built[0]
            facts = P._single_replay(p, g.stmt, builds, dirs, vacuity=vacuity, **common_env)
            v, info = P._judge_from(p, builds, facts, strict)
            out[g.idx] = (*P._cache_after(p, v, info, g.stmt, env), False, None, None, False)   # K4-3: as alone
        elif built and len({mod for _g, p, _b, _d in built
                            for mod in (p.m.stmt_module, p.m.cert_module, p.m.tie_module)}) != 3 * len(built):
            for g, *_x in built:                          # bb t-2, n-2: alone, never a traceback
                alone[g.idx] = ("a module name repeats in the round: the same Cert text in two goals, or two cache "
                                "keys sharing their first 16 hex characters (a name clash)")
        elif built:
            # bb k-3: the round's sections, and their tie nonces, are made only now, after the round's builds
            groups = [[TiedSection(s) for s in P.prove_sections(p.m.rand, **P.cert_module_kw(p.m),
                                                               **({} if vacuity is None else {"vacuity": True}))]
                      for _g, p, _b, _d in built]
            flat, plan = batch_plan(groups)
            common = dict(untrusted_paths=[str(d[k]) for *_x, d in built for k in ("stmt", "cert", "tie")],
                          trusted_imports=["Mathlib"], allow_sorry=True, **common_env)
            targets = [mod for _g, p, _b, _d in built for mod in (p.m.stmt_module, p.m.cert_module, p.m.tie_module)]
            t0 = time.monotonic()
            r = P.run_replay(targets, render_batch(groups), heartbeats=DEFAULT_HEARTBEATS * len(flat),
                             callback_takes_closure=True, **common)
            dt = round(time.monotonic() - t0, 3)
            why, slices = _round_fact(r, flat, plan)
            if why is not None:                           # sheet 2.3: every built goal of the round, alone
                for g, *_x in built:
                    alone[g.idx] = why
            else:
                pend = []                                 # (g, p, builds, dirs, facts, s3, tele, view)
                start = 0
                for (g, p, builds, dirs), group in zip(built, groups):
                    p.info["timings"]["replay"] = dt
                    view = goal_view(r, p.m)
                    facts, s3, tele = goal_facts(group, start, slices, r, view)
                    start += len(group)
                    pend.append((g, p, builds, dirs, facts, s3, tele, view))
                shared: set = set()
                if vacuity is not None:
                    _witnessed_step(pend, vacuity, common, alone, shared, built)
                for g, p, builds, _dirs, facts, *_rest in pend:
                    if g.idx in alone:
                        continue
                    v, info = P._judge_from(p, builds, facts, strict)
                    if passes(v, info, vacuity):          # rule B-1: only a pass is kept from a round
                        v, info = P._cache_after(p, v, info, g.stmt, env)   # K4-3: a pass may store; never marks
                        out[g.idx] = (v, info, False, None, r.olean_sha256, g.idx in shared)
                    else:
                        alone[g.idx] = f"the round gave row {v.row} ({v.stage}): {v.status.name}"[:500]
    for g, p, *_x in built:                               # B-1's single re-runs, on the same rung event
        if g.idx in alone:
            v, info = P._prove_rung(p.e, g.stmt, g.ns, stated=p.stated, **env)
            out[g.idx] = (v, info, True, alone[g.idx], None, False)
    return out


def _witnessed_step(pend, vacuity, common: dict, alone: dict, shared: set, built) -> None:
    """K4-1: the witnessed step of a round (module docstring), adding each goal's vacuity field to its facts, or its
    reason to go alone to `alone`."""
    need = []
    for item in pend:
        g, p, builds, dirs, facts, s3, tele, view = item
        pre = judge(RungFacts(emitter=p.e.emitter, rand=p.m.rand, cert_theorem=p.full, builds=builds,
                              cert_module=p.m.cert_module, **facts, **p.stated))
        if pre.row != "14":                               # q-1: only a goal that passed every row through 13 and 13v
            continue
        n = len(g.stmt.symbols)
        if r2_witness(n) is None:
            facts.update(P._vacuity_outcome(vacuity, p.m, g.stmt, s3, tele, None, None))
        else:
            need.append(item)
    if len(need) == 1:                                    # bb Q-2: one witness goal keeps its alone witnessed run
        g, p, builds, dirs, facts, s3, tele, view = need[0]
        gcommon = dict(common, untrusted_paths=[str(dirs[k]) for k in ("stmt", "cert", "tie")])
        facts.update(P._vacuity_stage(vacuity, p.m, g.stmt, s3, tele, view, gcommon, p.info))
        return
    if not need:
        return
    secs = []                                             # bb k-3: tied after the round's composite
    for g, p, *_x in need:
        n = len(g.stmt.symbols)
        secs.append(TiedSection(WitnessedS3Section(ProbeSpec(p.m.tie_module, f"TpK_{p.m.rand}.main", r2_witness(n)),
                                                   n)))
    wplan = witness_plan(secs)
    wcommon = dict(common, untrusted_paths=[str(it[3][k]) for it in need for k in ("stmt", "cert", "tie")])
    targets = [mod for _g, p, *_x in need for mod in (p.m.stmt_module, p.m.cert_module, p.m.tie_module)]
    t0 = time.monotonic()
    wr = P.run_replay(targets, render_witnessed(secs), heartbeats=DEFAULT_HEARTBEATS * len(secs),
                      callback_takes_closure=True, **wcommon)
    wdt = round(time.monotonic() - t0, 3)
    wwhy, wslices = None, None
    if wr.status != "OK":
        wwhy = f"the round's witnessed replay ended {wr.status}: {wr.detail}"[:500]
    else:
        wslices, prot = split_sections(wr.output, wr.tag, wplan, secs)
        if wslices is None:
            wwhy = f"the round's witnessed replay is PROTOCOL: {prot}"[:500]
    if wwhy is not None:                                  # a whole-replay fact: every built goal of the round, alone
        for g, *_x in built:
            alone[g.idx] = wwhy
        return
    for k, ((g, p, builds, dirs, facts, s3, tele, view), sec) in enumerate(zip(need, secs)):
        wv = view_of(wr, wslices[k], None)
        if wv.status != "OK":
            alone[g.idx] = f"the round's witnessed slice: {wv.detail}"[:500]
            continue
        gv = goal_view(wv, p.m)
        if not P._same_binding(gv, view):
            alone[g.idx] = "the round's witnessed slice is not bound to the goal's composite view (c-1)"
            continue
        try:
            cols = sec.parse(gv)
        except ValueError as exc:
            alone[g.idx] = f"the round's witnessed slice: {exc}"[:500]
            continue
        p.info["timings"]["replay_witness"] = wdt
        shared.add(g.idx)
        facts.update(P._vacuity_outcome(vacuity, p.m, g.stmt, s3, tele, cols, None))


def prove_batch(units, *, trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
                timeout: int = 1800, memory_mb: int | None = DEFAULT_MEMORY_MB, vacuity: Callable | None = None,
                strict_vacuity: bool = False, round_max: int = BATCH_MAX, lock=None) -> list:
    """[(ProveOutcome, BatchInfo)] in input order (module docstring)."""
    if isinstance(round_max, bool) or not isinstance(round_max, int) or round_max < 1:
        raise ValueError(f"round_max must be an integer of at least 1, not {round_max!r}")
    units = list(units)
    if not units:
        raise ValueError("prove_batch needs at least one goal")
    names = [u.name for u in units]
    repeated = sorted({n for n in names if names.count(n) > 1})
    if repeated:
        raise ValueError(f"prove_batch: repeated goal name(s) {repeated}")
    goals = [_Goal(i, u, P.ProveOutcome(final=None)) for i, u in enumerate(units)]
    live = []
    for g in goals:
        g.stmt = P._input(g.unit, g.out)
        if g.stmt is not None:
            live.append(g)
    if live:
        prefix, bad = P._wrapper_prefix(wrapper)                  # r-1, z-4: a bad wrapper setting is INFRA, first
        if bad is not None:
            for g in live:
                g.out.final = bad
            live = []
    if live:
        setup = P._setup(trusted_env, manifest, elan_home, memory_mb, round_max)
        if isinstance(setup, RungVerdict):                        # bb c-2: INFRA for every goal not already final
            for g in live:
                g.out.final = setup
            live = []
        else:
            pinned, memory_mb, round_max, cache = setup           # K4-2: the effective bounds; K4-3: the cache
            held, refused = P._take_lock(lock)                    # K4-4: once, for the whole batch (sheet 4)
            if refused is not None:
                for g in live:
                    g.out.final = refused
                live = []
            try:
                env = dict(pinned=pinned, prefix=prefix,
                           trusted_env=trusted_env, manifest=manifest, elan_home=elan_home, wrapper=wrapper,
                           timeout=timeout, memory_mb=memory_mb, vacuity=vacuity, strict_vacuity=strict_vacuity,
                           cache=cache)
                for g in live:
                    g.out.toolchain, g.out.memory_mb = pinned.toolchain, memory_mb
                    g.out.cache_state, g.out.cache_why = cache.state, cache.why
                    g.ns = f"TelperionK.{g.unit.name}"
                    g.state = P._GoalState(g.unit, g.out)
                    g.it = iter(g.unit.rungs((g.ns,)))
                round_no = 0
                while True:
                    ready = []
                    for g in live:
                        if not g.done:
                            p = _next_prepared(g, cache)
                            if p is not None:
                                ready.append((g, p))
                    if not ready:
                        break
                    for k in range(0, len(ready), round_max):
                        chunk = ready[k:k + round_max]
                        round_no += 1
                        if len(chunk) == 1:                           # bb Q-6: the single-goal path
                            g, p = chunk[0]
                            res = {g.idx: (*P._prove_prepared(p, g.stmt, **env), False, None, None, False)}
                        else:
                            res = _run_round(chunk, env)
                        for g, p in chunk:
                            v, info, fell_back, why, digest, wshared = res[g.idx]
                            g.info = BatchInfo(round_no, len(chunk), fell_back, why, digest, wshared, round_max)
                            if g.state.add(p.e, v, info):
                                g.done = True
                for g in live:
                    g.state.finish()
            finally:
                if held is not None:                           # K4-4: after every round and single re-run
                    held.release()
    return [(g.out, g.info) for g in goals]


P.KernelPipeline.prove_batch = staticmethod(prove_batch)
