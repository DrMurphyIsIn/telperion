"""K-4 K4-1b: a content tie on every section a round reads (K4_1b_NOTE v0.1 24438f39; bb's review 358f741a, k-1..k-3;
K4_SHEET v0.4 2.3a, the pass guard), on fakes, with no Lean.

kernel/batch.TiedSection wraps every section of a round's composite (AUDIT, TIE, FP, S3, TELE) and of its witnessed
replay (W-2): the inner text unchanged plus a tied run printing `SLICE <nonce>` first; a parser that requires that line
first and exactly once and hands the rest to the inner parser. composite.py and the five section classes are not
edited, so the alone composite's text is byte-equal (pinned below). The tied run is new Lean-facing text: its first
contact is the K-4 block (B2, B3). The fakes give every goal its own AUDIT and FP nonce and its own rand (bb k-1)."""
from __future__ import annotations

import hashlib
import importlib
from dataclasses import replace

import pytest
import sympy as sp

from telperion.kernel import pipeline as P
from telperion.kernel.composite import plan_of, render_composite, split_sections
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel.prove_plan import prove_sections
from telperion.kernel.sections import TieSection, view_of
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import Status

from k4_world import BatchWorld, _frame, _rows, entries, gev, nonces
from test_k2_pipeline_prove import ANONCE, FNONCE

U = sp.Symbol("u", nonnegative=True)
N = "0123abcd" * 4
RAND = "a" * 16
KINDS = ("AUDIT", "TIE", "FP", "S3", "TELE")
ALONE_MD5 = "fd0e59e2167a0b141558a3c7d9bef8f1"   # the plan below; G7-8d; G7-8c c860d9f5; G7-7d a8b95b76; G7-7c 368d853e


def _kb():
    return importlib.import_module("telperion.kernel.batch")


def unit(world, name, events):
    return ProveUnit(name=name, expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                     rungs=world.source(name, events))


def batch(world, units, **kw):
    return _kb().prove_batch(units, trusted_env="/env", vacuity=vacuity_outcome, **kw)


def alone(world, u):
    return KernelPipeline.prove(u, trusted_env="/env", vacuity=vacuity_outcome)


def passes(o):
    return o.final.status is Status.KERNEL_CHECKED and (o.vacuity or {}).get("outcome") == "FULL"


def verdict_of(o):
    return (o.final.status, o.final.row, (o.vacuity or {}).get("outcome"))


def _goal_sections(rand=RAND):
    an, fn = nonces(rand)
    return prove_sections(rand, audit_nonce=an, fp_nonce=fn, vacuity=True)


@pytest.fixture(autouse=True)
def _no_ledger(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")


# ---------------------------------------------------------------- the alone text, untouched (note section 3)
def test_alone_composite_text_is_byte_equal():
    text = render_composite(prove_sections(RAND, audit_nonce=ANONCE, fp_nonce=FNONCE, vacuity=True))
    assert hashlib.md5(text.encode()).hexdigest() == ALONE_MD5 and "runTied" not in text and "SLICE" not in text


# ---------------------------------------------------------------- the proxy (note section 2)
@pytest.mark.parametrize("k", range(5), ids=KINDS)
def test_tied_renders_inner_then_its_run(k):
    inner = _goal_sections()[k]
    t = _kb().TiedSection(inner, nonce=N)
    src = t.render("X_3")
    assert src.startswith(inner.render("X_3")) and t.key == inner.key and t.subject == inner.subject
    sig = "def runTied (c : TelperionReplay.Closure) :" if inner.takes_closure else "def runTied :"
    assert sig in src and f'TelperionReplay.line "SLICE {N}"' in src
    assert ("  run c\n" in src) == inner.takes_closure and src.rstrip().endswith("end TelperionK.X_3")


def _ok_view(lines):
    from telperion.checks.lean_replay import ReplayResult
    return ReplayResult("OK", "x", list(lines), "", ["propext"], [], "d" * 64, [["m", "olean", "e" * 64]], "e" * 64)


@pytest.mark.parametrize("case", ["another_nonce", "missing", "not_first", "twice"])
def test_tied_parse_requires_its_line_once_and_first(case):
    t = _kb().TiedSection(TieSection(RAND), nonce=N)
    lines = {"another_nonce": [f"SLICE {'f' * 32}", "TIE MATCH"], "missing": ["TIE MATCH"],
             "not_first": ["TIE MATCH", f"SLICE {N}"], "twice": [f"SLICE {N}", f"SLICE {N}", "TIE MATCH"]}[case]
    with pytest.raises(ValueError):
        t.parse(_ok_view(lines))
    assert t.parse(_ok_view([f"SLICE {N}", "TIE MATCH"])).status == "MATCH"


@pytest.mark.parametrize("k", range(5), ids=KINDS)
def test_tied_parse_hands_the_rest_to_the_inner(k):
    """On one goal's real fake rows: the tied parse of a slice with its tie line equals the inner parse without it."""
    secs = _goal_sections()
    r = _frame(_rows(RAND, "goal", {}, 0), ["propext"], entries(RAND))
    slices, why = split_sections(r.output, r.tag, plan_of(secs), secs)
    assert why is None
    untied = view_of(r, slices[k], None)
    tied = replace(untied, lines=[f"SLICE {N}", *untied.lines])
    assert repr(_kb().TiedSection(secs[k], nonce=N).parse(tied)) == repr(secs[k].parse(untied))


def test_tied_foreign_lets_only_its_own_line_through():
    t = _kb().TiedSection(_goal_sections()[0], nonce=N)                  # AUDIT: any tagged non-@@ line is foreign
    assert not t.foreign(f"SLICE {N}", True)
    assert t.foreign(f"SLICE {'f' * 32}", True) and t.foreign("TIE MATCH", True)
    assert t.foreign("FP-BEGIN x", False) == t.inner.foreign("FP-BEGIN x", False)


def test_tied_view_output_holds_no_tie_line(monkeypatch, tmp_path):
    """For B3 (note section 5): the tie line is tagged, so each section's view holds it in `lines` (first) and never
    in `output`; the inner parser then sees neither."""
    kb = _kb()
    seen = []
    real = kb.TiedSection.parse

    def spy(self, view):
        if view.status == "OK":
            seen.append((view.lines[0] == self.tie, "SLICE" in (view.output or "")))
        return real(self, view)
    monkeypatch.setattr(kb.TiedSection, "parse", spy)
    w = BatchWorld(monkeypatch, tmp_path)
    batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert len(seen) == 12 and all(first and not in_output for first, in_output in seen)    # 2 x 5 + W-2's 2


def test_round_sections_are_all_tied(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb", "gc")])
    comp, w2 = w.replays[0]["src"], w.replays[1]["src"]
    import re
    ties = re.findall(r'TelperionReplay\.line "SLICE ([0-9a-f]{32})"', comp)
    assert comp.count("def runTied") == 15 and len(set(ties)) == 15
    assert w2.count("def runTied") == 3 and len(set(re.findall(r'"SLICE ([0-9a-f]{32})"', w2))) == 3
    assert all(passes(o) and not i.fell_back for o, i in res)


# ---------------------------------------------------------------- bb k-1: the five swaps, permanent
BAD = {"AUDIT": {"main_axioms": "propext,sorryAx"}, "TIE": {"tie": "TIE MISMATCH main is not a theorem"},
       "FP": {"fp_missing": True}, "S3": {"s3_head": "GE.ge"}, "TELE": {"tele_false": "PROVED"}}


@pytest.mark.parametrize("kind", KINDS)
def test_round_swap_of_one_kind_does_not_pass(kind, monkeypatch, tmp_path):
    """gb is handed ga's WHOLE slice of one kind (ga's good content under ga's tie line), and gb's own content of that
    kind is bad. gb does not pass in the round and gets its alone verdict; ga passes in the round."""
    w = BatchWorld(monkeypatch, tmp_path, {"gb": {"swap": kind, **BAD[kind]}})
    (oa, ia), (ob, ib) = batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    assert passes(oa) and not ia.fell_back
    assert ib.fell_back and not passes(ob)
    w2 = BatchWorld(monkeypatch, tmp_path, {"gb": dict(BAD[kind])})
    solo = alone(w2, unit(w2, "gb", [gev("gb")]))
    assert not passes(solo) and verdict_of(ob) == verdict_of(solo)


def test_w2_sections_are_tied_by_the_same_proxy(monkeypatch, tmp_path):
    kb = _kb()
    got = []
    real = kb.render_witnessed

    def spy(sections, *a, **kw):
        got.extend(sections)
        return real(sections, *a, **kw)
    monkeypatch.setattr(kb, "render_witnessed", spy)
    w = BatchWorld(monkeypatch, tmp_path)
    batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    from telperion.kernel.sections import WitnessedS3Section
    assert len(got) == 2 and all(isinstance(s, kb.TiedSection) and isinstance(s.inner, WitnessedS3Section) for s in got)


def test_alone_and_round_of_one_have_no_tie(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    alone(w, unit(w, "ga", [gev("ga")]))
    batch(w, [unit(w, "gb", [gev("gb")])])
    assert len(w.replays) == 4 and not any("runTied" in r["src"] or "SLICE" in r["src"] for r in w.replays)


def test_tied_nonce_drawn_after_builds(monkeypatch, tmp_path):
    """bb k-3: a round's TiedSections (and so their nonces) are made only after all its builds, and W-2's only after
    the round's composite ran."""
    kb = _kb()
    w = BatchWorld(monkeypatch, tmp_path)
    made = []
    real = kb.TiedSection.__init__

    def spy(self, inner, **kw):
        made.append((type(inner).__name__, len(w.builds), len(w.replays)))
        real(self, inner, **kw)
    monkeypatch.setattr(kb.TiedSection, "__init__", spy)
    batch(w, [unit(w, n, [gev(n)]) for n in ("ga", "gb")])
    comp = [m for m in made if m[0] != "WitnessedS3Section"]
    w2 = [m for m in made if m[0] == "WitnessedS3Section"]
    assert len(comp) == 10 and all(b == 6 and r == 0 for _n, b, r in comp)
    assert len(w2) == 2 and all(b == 6 and r == 1 for _n, b, r in w2)
