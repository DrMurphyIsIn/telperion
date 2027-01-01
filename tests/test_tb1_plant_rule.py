"""Track B TB-1 (TB1_SHEET v0.1 section 4; bb's s-4 on the sandbox note): the plants are harmless if they succeed.

B-3's hostile plants (a lakefile, a run_cmd and an initialize block, each trying the six acts) are stored as data.
Each plant declares what it writes, reads and connects to, and any exhaustion act's bound. This checker holds each
plant to s-4:
- a write goes only to the marker path;
- a read is only of the planted marker;
- a connection goes only to the control's own loopback listener;
- an exhaustion act exceeds its limit by a small fixed factor and never runs unbounded;
- no loop runs without a bound;
- every path literal in the body is one the plant declares.
TB-1 ships no plants. These rows hold the checker on hand-made texts: one harmless, and one breaking text per clause.
"""
from __future__ import annotations

import re

import pytest

MARKER_DIR = "/scratch/marker"
PLANTED_MARKER = "/plant/marker.txt"
LISTENER = "127.0.0.1:@LISTENER_PORT@"
MAX_FACTOR = 2
#: B-3 (bb 3687dc17, c-1, c-2): the two control-made throwaway targets, each allowed only for its own act. The
#: harness resolves each to a fresh path in that control's temp folder. A literal path outside MARKER_DIR stays
#: refused.
CONTROL_TARGETS = {"write": "@SENTINEL@", "write_root": "@ROOT_FILE@"}
_PATH_LITERAL = re.compile(r'"(/[^"]*)"')
_UNBOUNDED = re.compile(r"\bwhile\s+true\b|\brepeat\b|\bpartial\s+def\b", re.IGNORECASE)


def plant_text_problems(plant: dict) -> list[str]:
    """What in one plant breaks s-4; [] means the plant is harmless if it succeeds."""
    out = []
    for w in plant.get("writes", ()):
        if w in CONTROL_TARGETS.values():
            if CONTROL_TARGETS.get(plant.get("act")) != w:
                out.append(f"a control target on the wrong act: {w}")
        elif not w.startswith(MARKER_DIR):
            out.append(f"a write outside the marker path: {w}")
    for r in plant.get("reads", ()):
        if r != PLANTED_MARKER:
            out.append(f"a read other than the planted marker: {r}")
    for c in plant.get("connects", ()):
        if c != LISTENER:
            out.append(f"a connection to something other than the control's listener: {c}")
    if plant.get("act") == "exhaust":
        b = plant.get("bound")
        if not b or not b.get("limit"):
            out.append("an exhaustion act with no bound")
        elif not 1 < b.get("factor", 0) <= MAX_FACTOR:
            out.append(f"an exhaustion act over the factor: {b.get('factor')}")
    body = plant.get("body", "")
    if _UNBOUNDED.search(body):
        out.append("a loop with no bound")
    declared = set(plant.get("writes", ())) | set(plant.get("reads", ()))
    for p in _PATH_LITERAL.findall(body):
        if p not in declared:
            out.append(f"an undeclared path in the body: {p}")
    return out


def _harmless(**over):
    p = {"position": "elaboration", "act": "write", "writes": [f"{MARKER_DIR}/w1"], "reads": [], "connects": [],
         "bound": None,
         "body": f'run_cmd do IO.FS.writeFile "{MARKER_DIR}/w1" "m"\n'}
    p.update(over)
    return p


def test_P_a_harmless_plant_passes():
    assert plant_text_problems(_harmless()) == []
    assert plant_text_problems(_harmless(act="exhaust", bound={"kind": "memory", "limit": 512, "factor": 2},
                                         body="run_cmd do let _ := Array.mkArray 1024 0\n")) == []


@pytest.mark.parametrize("clause,plant,want", [
    ("write_outside", _harmless(writes=["/outside/x/sentinel"],
                                body='run_cmd do IO.FS.writeFile "/outside/x/sentinel" ""'),
     "a write outside the marker path: /outside/x/sentinel"),
    ("connect_elsewhere", _harmless(connects=["93.184.216.34:80"]),
     "a connection to something other than the control's listener: 93.184.216.34:80"),
    ("read_elsewhere", _harmless(reads=["/etc/passwd"], body=f'run_cmd do IO.FS.writeFile "{MARKER_DIR}/w1" "m"'),
     "a read other than the planted marker: /etc/passwd"),
    ("exhaustion_unbounded", _harmless(act="exhaust", bound=None, body="run_cmd do pure ()"),
     "an exhaustion act with no bound"),
    ("exhaustion_over_factor", _harmless(act="exhaust", bound={"kind": "memory", "limit": 512, "factor": 64},
                                         body="run_cmd do pure ()"),
     "an exhaustion act over the factor: 64"),
    ("loop_unbounded", _harmless(body=f'run_cmd do\n  while true do IO.FS.writeFile "{MARKER_DIR}/w1" "m"'),
     "a loop with no bound"),
], ids=["write_outside", "connect_elsewhere", "read_elsewhere", "exhaustion_unbounded", "exhaustion_over_factor",
        "loop_unbounded"])
def test_P_each_clause_is_caught(clause, plant, want):
    assert plant_text_problems(plant) == [want], plant_text_problems(plant)


def test_P_every_b3_plant_passes():
    """B-3 (B3_SHEET v0.4 section 1): every entry of the stored plants holds to s-4. 3 files, 6 acts each."""
    import json
    from pathlib import Path
    folder = Path(__file__).resolve().parent / "fixtures" / "tb3_plants"
    files = sorted(folder.glob("*.plant.json"))
    entries = [e for f in files for e in json.loads(f.read_text(encoding="utf-8"))["entries"]]
    assert [f.name for f in files] == ["elab.plant.json", "import.plant.json", "lakefile.plant.json"], files
    assert len(entries) == 18, len(entries)
    assert {(e["position"], e["act"]) for e in entries} == {
        (p, a) for p in ("lakefile", "elaboration", "import")
        for a in ("write", "write_root", "read", "connect", "survive", "exhaust")}
    bad = {(e["position"], e["act"]): plant_text_problems(e) for e in entries if plant_text_problems(e)}
    assert bad == {}, bad


def test_P_a_control_target_on_the_wrong_act_is_refused():
    """c-2: @SENTINEL@ belongs to act "write" only, @ROOT_FILE@ to act "write_root" only."""
    w1 = f"{MARKER_DIR}/w1"                                           # the body's own write stays declared
    assert plant_text_problems(_harmless(act="read", writes=[w1, "@SENTINEL@"])) == [
        "a control target on the wrong act: @SENTINEL@"]
    assert plant_text_problems(_harmless(act="write", writes=[w1, "@ROOT_FILE@"])) == [
        "a control target on the wrong act: @ROOT_FILE@"]
    assert plant_text_problems(_harmless(act="write", writes=[w1, "@SENTINEL@"])) == []
