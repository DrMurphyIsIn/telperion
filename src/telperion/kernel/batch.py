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
     discarded and nothing is judged or ledgered from it (sheet 2.3). Otherwise each goal is judged from its own
     five sections, with `replay` its own view of the round: its entries of the closure and their digest (F-5, bb
     c-1), the same meaning as alone. Its witnessed replay runs alone, over its own three modules, and binds to that
     view (bb Q-4).
   Each goal's verdict follows pipeline._GoalState, the rule a goal follows alone.
The round's composite has the same timeout as one goal (bb c-5). bb n-1: in a round, a goal's S3 and TELE probes run
in an environment that also holds the other goals' modules, so that its PROBE columns equal its alone ones is a
MEASURED property (the block's B2), not one by construction.

`batch_exit(codes)`: 0 if every goal's exit is 0, else the first of 9, 10, 11, 5, 6, 7, 12, 8, 2, 3, 4 present
(sheet Q-3)."""
from __future__ import annotations

import copy
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

from ..checks.lean_replay import closure_digest, default_wrapper
from ..trust.policy import DEFAULT_HEARTBEATS, DEFAULT_MEMORY_MB
from . import pipeline as P
from .composite import _WRAPPER, plan_of, split_sections
from .sections import view_of
from .verdict import RungVerdict, _bad

EXIT_ORDER = (9, 10, 11, 5, 6, 7, 12, 8, 2, 3, 4)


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
    whether that round fell back to single runs, and why; and the round composite's own closure digest (None unless a
    composite of two or more goals judged this goal)."""
    round: int | None = None
    size: int | None = None
    fell_back: bool = False
    why: str | None = None
    round_olean_sha256: str | None = None

    def to_json(self) -> dict:
        return {"round": self.round, "size": self.size, "fell_back": self.fell_back, "why": self.why,
                "round_olean_sha256": self.round_olean_sha256}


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
        plan_of(g)
        flat += g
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
    calls = [f'  TelperionK.runSection "{s.key}" {i} (TelperionK.{_bns(s, i)}.run{" c" if s.takes_closure else ""})'
             for i, s in enumerate(flat)]
    return ("\n".join(parts) + "\n" + _WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats))) + "\n"
            + "open Lean Meta Elab Term in\n"
            + "def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit := do\n"
            + "\n".join(calls) + "\n")


def _round_fact(r, flat, plan):
    """(why, slices): why the round's replay cannot be judged per goal (sheet 2.3), or None and its slices."""
    if r.status != "OK":
        return f"the round's composite replay ended {r.status}: {r.detail}"[:500], None
    slices, why = split_sections(r.output, r.tag, plan, flat)
    if slices is None:
        return f"the round's composite is PROTOCOL: {why}"[:500], None
    bad = _bad(r.axioms or [])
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


def _next_prepared(g: _Goal):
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
        p = P._prepare(e, g.stmt, g.ns)
        if isinstance(p, P._Prepared):
            return p
        v, info = p
        if g.state.add(e, v, info):
            g.done = True
            return None
    g.done = True
    return None


def _run_round(chunk, env: dict) -> dict:
    """One round of two or more goals: {goal index: (verdict, info, fell_back, why, round digest)}."""
    vacuity, strict = env["vacuity"], env["strict_vacuity"]
    out: dict = {}
    with tempfile.TemporaryDirectory(prefix="telperion_kernel_batch_") as root:
        built = []
        for g, p in chunk:
            groot = Path(root) / p.m.rand
            groot.mkdir()
            builds, dirs, ok = P._build3(p, groot, pinned=env["pinned"], prefix=env["prefix"], timeout=env["timeout"],
                                         memory_mb=env["memory_mb"])
            if ok:
                built.append((g, p, builds, dirs))
            else:
                out[g.idx] = (*P._judge_from(p, builds, {}, strict), False, None, None)
        common_env = dict(trusted_env=env["trusted_env"], manifest=env["manifest"], elan_home=env["elan_home"],
                          wrapper=env["wrapper"], timeout=env["timeout"], memory_mb=env["memory_mb"])
        if len(built) == 1:
            g, p, builds, dirs = built[0]
            facts = P._single_replay(p, g.stmt, builds, dirs, vacuity=vacuity, **common_env)
            out[g.idx] = (*P._judge_from(p, builds, facts, strict), False, None, None)
        elif built:
            groups = [P.prove_sections(p.m.rand) if vacuity is None else P.prove_sections(p.m.rand, vacuity=True)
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
            if why is not None:                                   # sheet 2.3: every goal of the round, alone
                for g, p, _b, _d in built:
                    v, info = P._prove_rung(p.e, g.stmt, g.ns, **env)
                    out[g.idx] = (v, info, True, why, None)
            else:
                start = 0
                for (g, p, builds, dirs), group in zip(built, groups):
                    p.info["timings"]["replay"] = dt
                    view = goal_view(r, p.m)
                    facts, s3, tele = goal_facts(group, start, slices, r, view)
                    start += len(group)
                    if vacuity is not None:
                        gcommon = dict(common, untrusted_paths=[str(dirs[k]) for k in ("stmt", "cert", "tie")])
                        facts.update(P._vacuity_after(p, builds, facts, vacuity, g.stmt, s3, tele, view, gcommon))
                    out[g.idx] = (*P._judge_from(p, builds, facts, strict), False, None, r.olean_sha256)
    return out


def prove_batch(units, *, trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
                timeout: int = 1800, memory_mb: int | None = DEFAULT_MEMORY_MB, vacuity: Callable | None = None,
                strict_vacuity: bool = False, round_max: int = 4) -> list:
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
        pinned = P._setup(trusted_env, manifest, elan_home)
        if isinstance(pinned, RungVerdict):                       # bb c-2: INFRA for every goal not already final
            for g in live:
                g.out.final = pinned
            live = []
        else:
            env = dict(pinned=pinned, prefix=default_wrapper() if wrapper is None else list(wrapper),
                       trusted_env=trusted_env, manifest=manifest, elan_home=elan_home, wrapper=wrapper,
                       timeout=timeout, memory_mb=memory_mb, vacuity=vacuity, strict_vacuity=strict_vacuity)
            for g in live:
                g.out.toolchain = pinned.toolchain
                g.ns = f"TelperionK.{g.unit.name}"
                g.state = P._GoalState(g.unit, g.out)
                g.it = iter(g.unit.rungs((g.ns,)))
            round_no = 0
            while True:
                ready = []
                for g in live:
                    if not g.done:
                        p = _next_prepared(g)
                        if p is not None:
                            ready.append((g, p))
                if not ready:
                    break
                for k in range(0, len(ready), round_max):
                    chunk = ready[k:k + round_max]
                    round_no += 1
                    if len(chunk) == 1:                           # bb Q-6: the single-goal path
                        g, p = chunk[0]
                        res = {g.idx: (*P._prove_prepared(p, g.stmt, **env), False, None, None)}
                    else:
                        res = _run_round(chunk, env)
                    for g, p in chunk:
                        v, info, fell_back, why, digest = res[g.idx]
                        g.info = BatchInfo(round_no, len(chunk), fell_back, why, digest)
                        if g.state.add(p.e, v, info):
                            g.done = True
            for g in live:
                g.state.finish()
    return [(g.out, g.info) for g in goals]


P.KernelPipeline.prove_batch = staticmethod(prove_batch)
