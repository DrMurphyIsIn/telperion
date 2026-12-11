"""K-5 (bb m-4): the one helper that builds a `telperion.check/1` object for the missions tests, and records it through
`mission checks-record --check-json`. Moved here from tests/test_k5_3a_check_record.py in K5-3b, so that
tests/test_missions_checks.py, tests/test_process_e2e.py and the K5-3a tests share it.

The object is COMPLETE and strictly valid (every key, the vacuity keys included); its default is the CLI campaign's
node `lemma_ck`, WITNESSED, row 5 of the pass table, so a moved test fails for its own rule and not for a missing key
(tests/test_k5_3a_check_record.py test_the_default_object_reads_strictly_and_is_row_5). The vacuity keys are
door_b_vacuity's real output on a corpus row's recorded S3 and TELE results (tests/k3_corpus_v3.py).

The fixtures' digests live here (test_missions_checks imports them from this module)."""
from __future__ import annotations

import hashlib
import json
from dataclasses import replace
from pathlib import Path

import k3_corpus_v3 as kc
from telperion.cli import main
from telperion.door_b_vacuity import door_b_vacuity
from telperion.kernel.check_json import CHECK_SCHEMA

OLEAN = "d" * 64
FPRINT = "e" * 64
#: The trusted env digest the fixtures' fingerprints were "computed under" (FREEZE.toml `fingerprints_env`; Task 6
#: fix round 1, M2).
FP_ENV = "9" * 64

REAL = "(x : Nat) (h : 0 < x) : 0 < x := h"
REFL = "(x : Nat) : x = x := rfl"
BERN = "BernoulliInequality.bernoulli_k2"
HANDELMAN = "G1.Handelman.handelman_1_minus_x2"          # examined UNEXAMINED(0 of 2), examined_full 2/2
PADIC = "G1.Padic.v23_root_num"                          # examined_full N/A(no hypotheses)
SOSREF = "G1.SOSRef.sos_ref_x2_plus_1"                   # a refutation shape: OPEN, open_columns null
SIGNOFF = ("--note", "signoff: bb read the hypotheses")


def facts(corpus_theorem: str = BERN, *, decl: str | None = REAL, witnessed: bool = True) -> dict:
    """door_b_vacuity's six facts for a corpus theorem, its declaration in the text as `decl` (None: no text, so
    V1 stays open), with a tied witnessed run unless `witnessed` is False."""
    ns, short = corpus_theorem.rsplit(".", 1)
    text = f"namespace {ns}\ntheorem {short} {decl}\nend {ns}\n" if decl is not None else None
    s3 = kc.s3_of(corpus_theorem)
    return door_b_vacuity(theorem=corpus_theorem, s3=s3, tele=kc.tele_of(corpus_theorem),
                          witness=replace(s3, V4="WITNESSED") if witnessed else None, text=text)


def art_path(mroot: Path) -> Path:
    return mroot / "demo" / "proof" / "Demo_ck.lean"


def entry(*, vac: dict | None = None, **over) -> dict:
    """One theorem's entry: WITNESSED, audited, FPRINT, row 5's vacuity facts by default."""
    e = dict(verdict="WITNESSED", passing=True, detail="synthetic", audit_kind="theorem", audit_axioms=["propext"],
             fingerprint=FPRINT, probe_verdict="WITNESSED", probe_detail="synthetic", audit_verdict="PASS",
             **(vac if vac is not None else facts()))                     # G7-S: audit_verdict
    e.update(over)
    return e


def check_doc(mroot: Path, *, top: dict | None = None, vac: dict | None = None, theorems: dict | None = None,
              **entry_over) -> dict:
    """The object for the CLI campaign's node: its target lemma_ck by default (`entry_over` changes that entry);
    `theorems` replaces the whole theorems object; `top` changes top-level keys."""
    doc = dict(schema=CHECK_SCHEMA, module="Demo.Proof",
               source_sha256=hashlib.sha256(art_path(mroot).read_bytes()).hexdigest(), replay_status="OK",
               replay_detail="", axioms=["propext"], olean_sha256=OLEAN,
               olean_closure=[["Demo.Proof", "olean", "f" * 64]], trusted_env_sha256=FP_ENV, isolated=True,
               theorems=theorems if theorems is not None else {"lemma_ck": entry(vac=vac, **entry_over)},
               mode="full")                                                 # G7-S
    doc.update(top or {})
    return doc


def write_doc(tmp_path: Path, doc) -> Path:
    p = tmp_path / "check.json"
    p.write_text(json.dumps(doc) + "\n")
    return p


def check_record(mroot: Path, tmp_path: Path, doc, *extra: str) -> int:
    """`mission checks-record Demo_ck --campaign demo --check-json <doc>`."""
    return main(["mission", "--missions-root", str(mroot), "checks-record", "Demo_ck", "--campaign", "demo",
                 "--check-json", str(write_doc(tmp_path, doc)), *extra])


# ---------------------------------------------------------------- K5-4b (bb m-4): the island check JSON, one helper
def island_entry(*, vac: dict | None = None, **over) -> dict:
    """One island theorem's entry: PROBE_ONLY (an island has no witness), its declaration keyed (V1 PASS), open
    V4=PROBE_ONLY and V9=UNDECLARED: the island table's passing row (D-K5-4). `over` changes any key."""
    kw = dict(verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY",
              audit_verdict="NOT_JUDGED",                                   # G7-S: the statements-only object
              inner="0/0/0/0/NONE")                     # G7-I: measured, nothing inside; G7-8f: no unread pass
    kw.update(over)
    return entry(vac=vac if vac is not None else facts(witnessed=False), **kw)


def island_doc(theorems, *, module: str, source_sha256: str, top: dict | None = None,
               per: dict | None = None, **over) -> dict:
    """A COMPLETE, strictly valid `telperion.check/1` object for an island: one island_entry(**over) per theorem,
    `per[theorem]` (a dict of overrides, or a whole entry under key "entry") changing one theorem; `top` changes
    top-level keys."""
    ents = {}
    for t in theorems:
        p = dict((per or {}).get(t, {}))
        ents[t] = p.pop("entry") if "entry" in p else island_entry(**{**over, **p})
    doc = dict(schema=CHECK_SCHEMA, module=module, source_sha256=source_sha256, replay_status="OK", replay_detail="",
               axioms=["propext"], olean_sha256=OLEAN, olean_closure=[[module, "olean", "f" * 64]],
               trusted_env_sha256=FP_ENV, isolated=True, theorems=ents, mode="statements_only")   # G7-S
    doc.update(top or {})
    return doc


def register_readings(root: Path, readings: dict, *, reader: str, name: str) -> None:
    """G7-8f (bb p-1): register each theorem's INNER reading in `readings` on island `name`, through `island
    read-inner` (the only writer of a reading), from ONE statements-only object of the island's registered challenge
    holding exactly those readings. Nothing here has a default: every call names the readings, the reader (a test
    name, never a person's) and the island, so a flow says in its own text that it registered readings, and by whom."""
    from telperion import islands
    isl = islands.load_island(root, name)
    per = {}
    for t, v in readings.items():
        _g, q, u, _r, _st = v.split("/")
        ex = "UNREACHED(1 heads not opened)" if int(u) else f"{1 + int(q)}/{1 + int(q)}"
        per[t] = dict(inner=v, examined_full=ex)
    doc = island_doc(list(isl.theorems), module=isl.challenge_module, source_sha256=isl.challenge_sha256, per=per,
                     inner=islands.INNER_NOTHING)
    raw = (json.dumps(doc) + "\n").encode("utf-8")
    for t in readings:
        islands.read_inner(root, name, check_json=raw, theorem=t, reader=reader,
                           line=f"a test registration by {reader}", date="2026-12-10")
