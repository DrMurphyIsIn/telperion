"""One composite replay callback, and its fail-closed demux (K-1, sheet v0.3 §1, Q-1, Q-5, Q-8, Q-9;
KERNEL_BRIDGE_ARCH v0.3 L2).

`render_composite(sections)` returns the callback source for ONE `lean_replay.run_replay(...,
callback_takes_closure=True)`: every section's text (K1-3), the wrapper `TelperionK.runSection`, and
`TelperionReplay.callback (c)` running the sections in order. The order is fixed: AUDIT, TIE (K-2, `prove --kernel`
only), FP, then the witness-free probes (PROBE or S3, one per theorem). A later section can only add lines after an earlier section's END, which the
wrapper flushes before the next BEGIN, so a section's result cannot be changed by anything a later section runs; at
worst it is spoiled (PROTOCOL, every section ERROR).

The wrapper (Q-5): it prints `SEC key i BEGIN`; it saves Core, Meta and Term state; it runs the body under a fresh
heartbeat budget (`withCurrHeartbeats`, `maxHeartbeats := DEFAULT_HEARTBEATS * 1000`) inside `tryCatchRuntimeEx`, so
a runtime exception (maxHeartbeats, maxRecDepth) gives `SEC key i RAISED <message, 500 chars>` for that section only;
it restores the saved state in a `finally`, also after RAISED (the environment, so a section's declarations are gone;
the message log; the name generator; trace and info state; the metavariable context); it prints `SEC key i END`; and
it flushes stdout. IO-level state (bytes written, IO.Ref cells, the process environment) is not and cannot be reset.
Whether the wrapper elaborates as written is shown only by the Lean block (sheet N-d).

`split_sections(output, tag, plan)` reads the raw replay output between the tagged `REPLAY OK` and `DONE` lines.
Tagged lines are the run's (`<tag>-...`). It returns ({index: Slice}, None), or (None, why) for PROTOCOL: a
malformed or unknown marker, an index out of plan or out of order, an unpaired, nested or duplicated section, a
second RAISED or a RAISED outside its section, a tagged non-marker line outside a section, or a planned section
missing. An untagged line is never a marker (a forged SEC line without the tag is ordinary output). `section_results`
gives each section's parsed result (or the ValueError its parser raised), from `sections.view_of`."""
from __future__ import annotations

import re
from dataclasses import replace
from typing import Sequence

from ..checks.lean_replay import ReplayResult
from ..trust.policy import DEFAULT_HEARTBEATS
from .sections import KEYS, Section, Slice, WitnessedS3Section, view_of

_ORDER = {"AUDIT": 0, "TIE": 1, "FP": 2, "PROBE": 3, "S3": 3, "TELE": 3}
_MARK = re.compile(r"SEC (\S+) (\S+) (BEGIN|END|RAISED)(?: (.*))?")

_WRAPPER = """namespace TelperionK
open Lean Meta Elab Term

/-- Run one section: BEGIN; a fresh heartbeat budget; any exception, a runtime one included, is RAISED for this
section only; Core, Meta and Term state restored in a `finally` (also after RAISED); END; stdout flushed. -/
def runSection (key : String) (i : Nat) (body : TermElabM Unit) : TermElabM Unit := do
  TelperionReplay.line s!"SEC {key} {i} BEGIN"
  let sCore ← getThe Core.State
  let sMeta ← getThe Meta.State
  let sTerm ← getThe Term.State
  try
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := __HEARTBEATS__ * 1000 }) do
      withCurrHeartbeats do
        tryCatchRuntimeEx body fun ex => do
          TelperionReplay.line s!"SEC {key} {i} RAISED {(← ex.toMessageData.toString).take 500}"
  finally
    modifyThe Core.State fun _ => sCore
    modifyThe Meta.State fun _ => sMeta
    modifyThe Term.State fun _ => sTerm
  TelperionReplay.line s!"SEC {key} {i} END"
  (← IO.getStdout).flush

end TelperionK
"""
WRAPPER = _WRAPPER                                     # K4-1 (bb e-5): the public name kernel/batch.py imports


def _ns(section: Section, i: int) -> str:
    return {"AUDIT": "Audit", "TIE": "Tie", "FP": "Fingerprint", "PROBE": f"Probe{i}", "S3": f"S3_{i}",
            "TELE": f"Tele_{i}"}[section.key]


def _check(sections: Sequence[Section]) -> None:
    if not sections:
        raise ValueError("a composite needs at least one section")
    if any(isinstance(s, WitnessedS3Section) or hasattr(s, "inner") for s in sections):   # K4-1, K4-1c: Q-1 d; plain
                                                                                        # sections only, none wrapped
        raise ValueError("a witnessed section belongs to the round's witnessed replay only (K4-1 W-2), never to a "
                         "composite (sheet v0.3 Q-1 d)")
    keys = [s.key for s in sections]
    if any(k not in KEYS for k in keys):
        raise ValueError(f"unknown section key in {keys}")
    if [_ORDER[k] for k in keys] != sorted(_ORDER[k] for k in keys) or any(keys.count(k) > 1 for k in ("AUDIT", "TIE",
                                                                                                     "FP")):
        raise ValueError(f"section order must be AUDIT, TIE, FP, then probes (each of the first three at most once): "
                         f"{keys}")
    seen = [(s.key, s.subject) for s in sections]
    dup = sorted({x for x in seen if seen.count(x) > 1})
    if dup:
        raise ValueError(f"duplicate (key, subject) sections: {dup}")
    s3 = {s.subject for s in sections if s.key == "S3"}
    lone = sorted(s.subject for s in sections if s.key == "TELE" and s.subject not in s3)
    if lone:                                            # K-3 K3-0 (bb Q-1): the tie partner is S3 only
        raise ValueError(f"a TELE section needs an S3 section of the same subject in the plan: {lone}")


def plan_of(sections: Sequence[Section]) -> list[tuple[str, int]]:
    """[(key, index)] in run order."""
    _check(sections)
    return [(s.key, i) for i, s in enumerate(sections)]


def render_composite(sections: Sequence[Section], heartbeats: int = DEFAULT_HEARTBEATS) -> str:
    """The composite callback source (module docstring). ValueError for an empty, out-of-order or duplicated plan, or
    any section's own refusal."""
    _check(sections)
    parts = [s.render(_ns(s, i)) for i, s in enumerate(sections)]
    calls = [f'  TelperionK.runSection "{s.key}" {i} (TelperionK.{_ns(s, i)}.run{" c" if s.takes_closure else ""})'
             for i, s in enumerate(sections)]
    return ("\n".join(parts) + "\n" + _WRAPPER.replace("__HEARTBEATS__", str(int(heartbeats))) + "\n"
            + "open Lean Meta Elab Term in\n"
            + "def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit := do\n"
            + "\n".join(calls) + "\n")


def split_sections(output: str, tag: str, plan: Sequence[tuple[str, int]], sections: Sequence[Section] | None = None):
    """({index: Slice}, None) or (None, why): see the module docstring. With `sections`, each slice is also checked
    for a line of another section's protocol (Q-9), which sets its `foreign`."""
    prefix = f"{tag}-"
    rows = output.splitlines()
    tagged_idx = [k for k, ln in enumerate(rows) if ln.startswith(prefix)]
    ok = [k for k in tagged_idx if rows[k][len(prefix):].startswith("REPLAY OK")]
    done = [k for k in tagged_idx if rows[k][len(prefix):] == "DONE"]
    if len(ok) != 1 or len(done) != 1 or done[0] < ok[0]:
        return None, "no single REPLAY OK ... DONE frame"
    slices: dict[int, Slice] = {}
    cur = None                                          # (key, index, lines, raw, raised)
    nxt = 0
    for ln in rows[ok[0] + 1:done[0]]:
        if not ln.startswith(prefix):
            if cur is not None:
                cur[3].append(ln)
            continue
        body = ln[len(prefix):]
        m = _MARK.fullmatch(body)
        if body.startswith("SEC ") and not m:
            return None, f"malformed marker {body[:120]!r}"
        if not m:
            if cur is None:
                return None, f"a tagged line outside any section: {body[:120]!r}"
            cur[2].append(body)
            continue
        key, idx, what, msg = m.group(1), m.group(2), m.group(3), m.group(4)
        if what in ("BEGIN", "END") and msg is not None:            # bb P-3: only RAISED carries a message
            return None, f"malformed marker {body[:120]!r}"
        if key not in KEYS or not idx.isdigit():
            return None, f"unknown key or index in {body[:120]!r}"
        i = int(idx)
        if what == "BEGIN":
            if cur is not None:
                return None, f"BEGIN of {key} {i} inside {cur[0]} {cur[1]}"
            if nxt >= len(plan) or plan[nxt] != (key, i):
                return None, f"BEGIN of {key} {i} out of plan (expected {plan[nxt] if nxt < len(plan) else 'none'})"
            cur = (key, i, [], [], [])
        elif what == "RAISED":
            if cur is None or (cur[0], cur[1]) != (key, i) or cur[4]:
                return None, f"RAISED of {key} {i} outside its section, or twice"
            cur[4].append(msg or "")
        else:
            if cur is None or (cur[0], cur[1]) != (key, i):
                return None, f"END of {key} {i} without its BEGIN"
            raw = "\n".join(cur[3]) + ("\n" if cur[3] else "")
            slices[i] = Slice(key, i, tuple(cur[2]), raw, cur[4][0] if cur[4] else None)
            cur, nxt = None, nxt + 1
    if cur is not None:
        return None, f"section {cur[0]} {cur[1]} has no END"
    if nxt != len(plan):
        return None, f"{len(plan) - nxt} planned section(s) missing"
    if sections is not None:
        slices = {i: _with_foreign(sections[i], sl) for i, sl in slices.items()}
    return slices, None


def _with_foreign(section: Section, sl: Slice) -> Slice:
    for ln in sl.lines:
        if section.foreign(ln, True):
            return replace(sl, foreign=ln[:120])
    for ln in sl.raw.splitlines():
        if section.foreign(ln, False):
            return replace(sl, foreign=ln[:120])
    return sl


def section_results(sections: Sequence[Section], r: ReplayResult) -> list:
    """Each section's result (its parser's value, or the ValueError it raised), from one composite replay result."""
    plan = plan_of(sections)
    slices, why = (None, None)
    if r.status == "OK":
        slices, why = split_sections(r.output, r.tag, plan, sections)
    out = []
    for i, s in enumerate(sections):
        sl = slices[i] if slices is not None else None
        view = view_of(r, sl, why if r.status == "OK" else None)
        try:
            out.append(s.parse(view))
        except ValueError as exc:
            out.append(exc)
    return out
