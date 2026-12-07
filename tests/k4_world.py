"""K-4 K4-0: BatchWorld, the fakes for `prove --kernel` with several goals (K4_0_NOTE v0.2 section 3; bb's review
ecca937e c-1..c-5). Not a test file: nothing here is collected.

It is VacuityWorld (tests/k3_world.py, itself the K2-8 World) with per-goal knobs. A goal is known by its name: the
pipeline validates each rung's Cert with `namespace="TelperionK.<name>"` and `rand=<rand>` before any build, and this
world records rand -> goal there. Then:
- a build's rc comes from the goal's knobs, by (that goal's rung index, module kind);
- a composite over ONE goal's three modules is that goal's composite (K-2's AUDIT, TIE, FP, then S3 and TELE), as
  k3_world's composite_output_k3 builds it, with the goal's tie line, closure axioms, a RAISED S3 or a replay status;
- a composite over SEVERAL goals is their composites one after another, the SEC indices offset by 5 per goal, in one
  REPLAY OK ... DONE frame, its closure the union, its axioms the union; any goal's replay status (FAILED, ERROR,
  PROTOCOL) spoils the whole replay;
- a witnessed replay is k3_world's witnessed_output for its goal;
- K4-1: a round's witnessed replay (W-2; its callback holds `S3W_`) is, per goal in order, `SEC S3 i BEGIN`, the tie line
  `S3W <nonce>` read from the callback, S3_LINES with the goal's witness lines, `SEC S3 i END`, in one frame whose
  closure is the union of each goal's `witness_entries`. Knobs: per goal `witness_line`, `witness_entries`,
  `w2_raised` (a RAISED in its section) and `w2_foreign_nonce` (its slice carries the previous goal's nonce); per round,
  on any goal, `w2_replay` (status, detail) and `w2_protocol`.
- K4-1b (bb 358f741a k-1): every goal has its OWN AUDIT and FP nonce (from its rand), as production draws one per
  section, and its own rand; a composite or W-2 whose callback holds tied runs prints `SLICE <nonce>` first in each
  section, the nonces read from the callback in order. Knobs: `main_axioms` (AUDIT), `fp_missing` (no fingerprint
  printed for its stmt), `s3_head` (the composite S3's HEAD only), `tele_false`, `tie`; and `swap: <KEY>`, which hands
  the goal the PREVIOUS goal's whole slice of that kind (its content under its tie line), renumbered to this goal's
  index.
- K4-2: each build's `memory_mb` is recorded in `build_memory` (replays already keep theirs in `replays`).
- K4-3b: a Tie build fails (rc 1) when the Cert olean on its search path holds "BADIMPORT", as a cached olean that
  does not import would; every validated (kind, text) is recorded in `validated`.
- K4-3: a build writes its module's SOURCE TEXT as its olean bytes, so a served olean can be told apart; a goal is
  known by its Stmt module (its Cert may carry the cache's chash name), and closure entries follow the run's own
  targets; the key's run-level parts are fixed (`_env_parts`); a Cert olean holding "REJECT" makes the composite
  FAILED (row 8) and one holding "sorryAx" makes the closure unclean (11b); with `fp_from_olean`, a goal's FP line
  shows the `def stmt` read from the Stmt olean the replay was given.
Every olean digest is real: each module's part has a made-up sha256, and olean_sha256 is closure_digest of the
entries, so a goal's digest is the same alone and in a batch (bb c-1). These are hand-written fakes in the registered
shape: they show the Python path, not Lean's output."""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

from telperion.checks.lean_replay import ReplayResult, closure_digest
from telperion.kernel import pipeline as P
from telperion.kernel import prove_plan
from telperion.kernel.pipeline import RungEvent

from k3_world import S3_LINES, TAG, WITNESS_LINES, VacuityWorld, tele_lines
from test_k2_pipeline_prove import ANONCE, CERT, FNONCE, composite_output

KINDS = ("Stmt", "Cert", "Tie")


def cert_for(name: str) -> str:
    """test_k2_pipeline_prove's CERT for the goal `name` (its namespace and theorem renamed)."""
    return CERT.replace("TelperionK.goal", f"TelperionK.{name}").replace("theorem goal ", f"theorem {name} ")


def gev(name: str, emitter: str = "DirectPolyaEmitter", **kw) -> RungEvent:
    return RungEvent(emitter=emitter, lean=cert_for(name), theorem=name, **kw)


def tentries(triple) -> list[list[str]]:
    """K4-3: one goal's closure entries for its three target modules (equal to entries(rand) when the Cert is
    TpK_<rand>_Cert)."""
    out = []
    for t in triple:
        x, k = re.fullmatch(r"TpK_([0-9a-f]{16})_(Stmt|Cert|Tie)", t).groups()
        out.append([t, "olean", hashlib.sha256(f"{x}{k}".encode()).hexdigest()])
    return out


def entries(rand: str) -> list[list[str]]:
    """One goal's olean_closure entries: its three modules' oleans, each with a made-up sha256."""
    return [[f"TpK_{rand}_{k}", "olean", hashlib.sha256(f"{rand}{k}".encode()).hexdigest()] for k in KINDS]


def nonces(rand: str) -> tuple[str, str]:
    """K4-1b: the goal's own AUDIT and FP nonces, from its rand (32 hex each)."""
    return hashlib.md5(f"A{rand}".encode()).hexdigest(), hashlib.md5(f"F{rand}".encode()).hexdigest()


def _rows(rand: str, name: str, knobs: dict, off: int, fp: str | None = None, cert: str | None = None) -> list[str]:
    """The goal's five sections' output lines (tagged and untagged), SEC indices offset by `off`."""
    base = composite_output(rand, tie=knobs.get("tie", "TIE MATCH"),
                            closure_axioms=knobs.get("closure_axioms", "propext"),
                            main_axioms=knobs.get("main_axioms", "propext"))
    rows = base.output.rstrip("\n").split("\n")[1:-1]                  # inside REPLAY OK ... DONE
    raised = [f"{TAG}-SEC S3 3 RAISED {knobs['s3_raised']}"] if knobs.get("s3_raised") else []
    rows += [f"{TAG}-SEC S3 3 BEGIN", *[f"{TAG}-{ln}" for ln in S3_LINES], *raised, f"{TAG}-SEC S3 3 END",
             f"{TAG}-SEC TELE 4 BEGIN", *[f"{TAG}-{ln}" for ln in tele_lines(rand, knobs.get("tele_false", "FAILED"))],
             f"{TAG}-SEC TELE 4 END"]
    rows = [r.replace("TelperionK.goal.goal", f"TelperionK.{name}.{name}") for r in rows]
    an, fn = nonces(rand)
    rows = [r.replace("@@" + ANONCE, "@@" + an).replace(f" {FNONCE}", f" {fn}") for r in rows]
    if knobs.get("fp_missing"):
        rows = [r for r in rows if not (r.startswith("FP-BEGIN") or r.startswith("FP-END") or r == "(stmt)")]
    if cert is not None:                                                 # K4-3: the Cert module's own name
        rows = [r.replace(f"TpK_{rand}_Cert", cert) for r in rows]
    if fp is not None:                                                   # K4-3: the FP from the Stmt olean
        rows = [f"({fp})" if r == "(stmt)" else r for r in rows]
    if knobs.get("s3_head"):
        rows = [r.replace(f"{TAG}-HEAD OK LE.le", f"{TAG}-HEAD OK {knobs['s3_head']}") for r in rows]
    return [re.sub(rf"^({TAG}-SEC \S+ )(\d+)( )", lambda m: f"{m.group(1)}{int(m.group(2)) + off}{m.group(3)}", r)
            for r in rows]


def _frame(rows: list[str], axioms: list[str], ents: list) -> ReplayResult:
    ok = f"{TAG}-REPLAY OK modules=[] constants=9 declared=[] axioms=[{','.join(axioms)}]"
    output = "\n".join([ok, *rows, f"{TAG}-DONE"]) + "\n"
    tagged = [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", output)][1:-1]
    r = ReplayResult("OK", "x", tagged, output, list(axioms), [], closure_digest(ents), [list(e) for e in ents],
                     "e" * 64)
    r.tag = TAG
    return r


class BatchWorld(VacuityWorld):
    def __init__(self, monkeypatch, tmp_path, knobs: dict | None = None):
        super().__init__(monkeypatch, tmp_path)
        self.knobs: dict = dict(knobs or {})          # goal name -> {build_rc, tie, closure_axioms, s3_raised, ...}
        self.goal_of: dict = {}                       # rand -> goal name
        self.rung_of: dict = {}                       # goal name -> its current rung index
        self.composites: list = []                    # [goal names] per composite replay, in order
        self.w2: list = []                            # [goal names] per round witnessed replay (K4-1), in order
        self.build_memory: list = []                  # K4-2: each build's memory_mb, in order
        inner = P.validate_module

        self.validated: list = []                     # K4-3b: every (kind, text) the pipeline validated

        def validate(text, kind, **kw):
            self.validated.append((kind, text))
            if kind == "cert" and "rand" in kw and str(kw.get("namespace", "")).startswith("TelperionK."):
                self.goal_of[kw["rand"]] = kw["namespace"].split(".", 1)[1]
            return inner(text, kind, **kw)
        monkeypatch.setattr(P, "validate_module", validate)
        monkeypatch.setattr(P, "prove_sections", lambda rand, vacuity=False, cert_module=None: (
            prove_plan.prove_sections(rand, audit_nonce=nonces(rand)[0], fp_nonce=nonces(rand)[1], vacuity=vacuity,
                                      **({} if cert_module is None else {"cert_module": cert_module}))))
        monkeypatch.setattr(P, "_env_parts", lambda pinned, manifest: ("e" * 64, "1" * 64),   # K4-3: fixed parts
                            raising=False)
        self.fp_from_olean = False

    def k(self, goal: str) -> dict:
        return self.knobs.get(goal, {})

    def source(self, name, events=None):
        """A lazy rung source for the goal `name` (World.source's shape, per goal)."""
        if events is None:                            # World.source(events): one goal named "goal"
            name, events = "goal", name

        def rungs(namespace):
            self.log.append(("namespace", namespace))
            for i, e in enumerate(events):
                self.rung_of[name] = i
                self.rung = i
                self.log.append(("emitted", name, i))
                yield e
        return rungs

    def build(self, text, module, *, workdir, search, prefix, lean, timeout, memory_mb=None, runner=None):
        rand, kind = module.split("_")[1], module.rsplit("_", 1)[1].lower()
        self.build_memory.append(memory_mb)
        goal = self.goal_of.get(rand)
        if goal is None and kind == "cert":                                   # K4-3: a chash-named Cert
            m = re.search(r"namespace TelperionK\.(\w+)", text)
            goal = m.group(1) if m else None
        rc = self.k(goal).get("build_rc", {}).get((self.rung_of.get(goal, 0), kind), 0)
        if kind == "tie" and any(b"BADIMPORT" in f.read_bytes() for d in search
                                 for f in Path(d).glob("*_Cert.olean")):   # K4-3b: the Cert does not import
            rc = 1
        self.build_rc[(self.rung, kind)] = rc
        b = super().build(text, module, workdir=workdir, search=search, prefix=prefix, lean=lean,
                          timeout=timeout, memory_mb=memory_mb, runner=runner)
        if b.ok:
            b.olean.write_bytes(text.encode("utf-8"))                         # K4-3: the olean is the source text
            if kind == "cert" and self.k(goal).get("extra_build_file"):
                (b.olean.parent / "extra.ilean").write_bytes(b"x")
        return b

    def _olean(self, kw, module) -> bytes:
        for d in kw.get("untrusted_paths", ()):
            f = Path(d) / f"{module}.olean"
            if f.parent.parent.name == module and f.is_file():
                return f.read_bytes()
        return b""

    def replay(self, targets, callback_src, **kw):
        self.log.append("replay")
        self.replays.append({"targets": list(targets), "src": callback_src, **kw})
        triples = [list(targets[i:i + 3]) for i in range(0, len(targets), 3)]       # K4-3: stmt, cert, tie
        rands = [re.fullmatch(r"TpK_([0-9a-f]{16})_Stmt", t[0]).group(1) for t in triples]
        goals = [self.goal_of[r] for r in rands]
        if "S3W_" in callback_src:                                            # K4-1: a round's witnessed replay
            return self._w2(rands, goals, callback_src, triples)
        if "TelperionK.runSection" not in callback_src:                       # a witnessed replay: one goal
            rand, goal = rands[0], goals[0]
            line = self.k(goal).get("witness_line", WITNESS_LINES[0])
            rows = [f"{TAG}-{ln}" for ln in (*S3_LINES, line, *WITNESS_LINES[1:])]
            ents = self.k(goal).get("witness_entries", tentries(triples[0]))
            return _frame(rows, ["propext"], ents)
        self.composites.append(goals)
        for g in goals:                                                       # a goal's status spoils the replay
            st = self.k(g).get("replay")
            if st is not None:
                return ReplayResult(st[0], st[1])
        certs = [self._olean(kw, t[1]) for t in triples]                     # K4-3: what the Cert olean holds
        if any(b"REJECT" in c for c in certs):
            return ReplayResult("FAILED", "the kernel rejected a declaration")
        if any(self.k(g).get("protocol") for g in goals):
            r = _frame([f"{TAG}-SEC AUDIT 0 BEGIN"], ["propext"], [e for r_ in rands for e in entries(r_)])
            return r
        ties = re.findall(r'TelperionReplay\.line "SLICE ([0-9a-f]+)"', callback_src)
        chunks, axioms, ents = [], [], []
        for j, (rand, goal) in enumerate(zip(rands, goals)):
            fp = None
            if self.fp_from_olean:
                m = re.search(r"def stmt : Prop := (.*)", self._olean(kw, triples[j][0]).decode("utf-8", "replace"))
                fp = m.group(1) if m else "<no stmt>"
            chunks.append(_chunks(_rows(rand, goal, self.k(goal), 5 * j, fp, triples[j][1])))
            ax = self.k(goal).get("closure_axioms", "propext").split(",")
            ax += ["sorryAx"] if b"sorryAx" in certs[j] else []
            for a in ax:
                if a not in axioms:
                    axioms.append(a)
            ents += tentries(triples[j])
        if ties:                                                              # K4-1b: a tied round composite
            flat = [c for cs in chunks for c in cs]
            for i, c in enumerate(flat):
                c.insert(1, f"{TAG}-SLICE {ties[i]}")
        for j, goal in enumerate(goals):                                      # K4-1b k-1: the previous goal's slice
            kind = self.k(goal).get("swap")
            if kind and j:
                k = [_key(c) for c in chunks[j]].index(kind)
                chunks[j][k] = _renumber(chunks[j - 1][k], _index(chunks[j][k]))
        return _frame([r for cs in chunks for c in cs for r in c], axioms, ents)

    def _w2(self, rands, goals, src, triples):
        self.w2.append(goals)
        ties = re.findall(r'TelperionReplay\.line "((?:SLICE|S3W) [0-9a-f]+)"', src)     # the tie the callback prints
        for g in goals:
            st = self.k(g).get("w2_replay")
            if st is not None:
                return ReplayResult(st[0], st[1])
        ents = [e for t, g in zip(triples, goals) for e in self.k(g).get("witness_entries", tentries(t))]
        if any(self.k(g).get("w2_protocol") for g in goals):
            return _frame([f"{TAG}-SEC S3 0 BEGIN"], ["propext"], ents)
        rows = []
        for j, (rand, goal) in enumerate(zip(rands, goals)):
            kn = self.k(goal)
            tie = ties[j - 1] if kn.get("w2_foreign_nonce") else ties[j]
            raised = [f"{TAG}-SEC S3 {j} RAISED {kn['w2_raised']}"] if kn.get("w2_raised") else []
            line = kn.get("witness_line", WITNESS_LINES[0])
            rows += [f"{TAG}-SEC S3 {j} BEGIN", f"{TAG}-{tie}",
                     *[f"{TAG}-{ln}" for ln in (*S3_LINES, line, *WITNESS_LINES[1:])], *raised, f"{TAG}-SEC S3 {j} END"]
        return _frame(rows, ["propext"], ents)


_SEC = re.compile(rf"^{TAG}-SEC (\S+) (\d+) (BEGIN|END|RAISED)")


def _chunks(rows: list[str]) -> list[list[str]]:
    """A goal's rows cut into its sections, each from its BEGIN to its END."""
    out, cur = [], None
    for r in rows:
        m = _SEC.match(r)
        if m and m.group(3) == "BEGIN":
            cur = [r]
        elif m and m.group(3) == "END":
            cur.append(r)
            out.append(cur)
            cur = None
        elif cur is not None:
            cur.append(r)
    return out


def _key(chunk: list[str]) -> str:
    return _SEC.match(chunk[0]).group(1)


def _index(chunk: list[str]) -> int:
    return int(_SEC.match(chunk[0]).group(2))


def _renumber(chunk: list[str], i: int) -> list[str]:
    return [re.sub(rf"^({TAG}-SEC \S+ )\d+( )", lambda m: f"{m.group(1)}{i}{m.group(2)}", r) for r in chunk]
