"""K-5 K5-2: label v3 for Door B (K5_NOTE v0.4 section 3.2; bb 19ca77b1 G-a, G-b, G-c with c-1; ea9b655d; n-1 of
4bb25616). No Lean: the S3 and TELE results are the 35 corpus rows' recorded values (tests/k3_corpus_v3.py) or the
stand-in replays of tests/test_k1_pipeline and tests/test_k5_1_check_built."""
from __future__ import annotations

import importlib
from dataclasses import replace

import pytest

import k3_corpus_v3 as kc
import telperion.kernel_lock as KL
import test_k1_pipeline as T
import test_k5_1_check_built as K1
from telperion import vacuity_battery as vb
from telperion.kernel import telescope as T_

NAMES = sorted(kc.ROWS)
BERN = "BernoulliInequality.bernoulli_k2"


def DV():
    """door_b_vacuity, imported per test (so each test, not the collection, fails while it is absent)."""
    return importlib.import_module("telperion.door_b_vacuity").door_b_vacuity


def _x(q):
    tele, s3 = kc.tele_of(q), kc.s3_of(q)
    return vb.LabelV3Input(row=kc.row_of(q), examined=T_.examined_of(tele, s3), full=T_.full_columns(tele, s3),
                           same=T_.same_telescope(tele, s3), head=s3.HEAD, author=None)


# ---------------------------------------------------------------- c-1: label_v3's open columns, the string unchanged
@pytest.mark.parametrize("q", NAMES)
def test_label_v3_parts_leaves_the_printed_label_byte_equal(q):
    text, open_cols = vb.label_v3_parts(_x(q))
    assert text == vb.label_v3(_x(q)) == kc.ROWS[q]["label_v3"]
    assert open_cols is None or all(type(c) is str for c in open_cols)


def test_label_v3_parts_gives_the_open_columns_as_data():
    text, open_cols = vb.label_v3_parts(_x(BERN))
    assert open_cols == ["V4=PROBE_ONLY", "V9=UNDECLARED"] and text.startswith("kernel-checked; open: V4=PROBE_ONLY")


# ---------------------------------------------------------------- G-a: the control on the 35 corpus rows
@pytest.mark.parametrize("q", NAMES)
def test_door_b_facts_equal_s3c_record_on_the_corpus(q):
    """examined, V3FULL, V5FULL, V6FULL and the label KIND equal S3c's record (not the label text: S3c's labels were
    made with emitters). The 35 expected kinds are all OPEN."""
    rec = kc.ROWS[q]
    f = DV()(theorem=q, s3=kc.s3_of(q), tele=kc.tele_of(q), text=None)
    full = T_.full_columns(kc.tele_of(q), kc.s3_of(q))
    assert (f["label_kind"], f["examined"], f["V3FULL"], full.V5FULL, full.V6FULL) == \
        ("OPEN", rec["examined"], rec["full"]["V3FULL"], rec["full"]["V5FULL"], rec["full"]["V6FULL"])
    assert f["examined_full"] == rec["full"]["examined_full"]


# ---------------------------------------------------------------- a-1: the text of the checked declaration only
TEXT2 = ("namespace A\ntheorem bernoulli_k2 (x : Nat) : x = x := rfl\nend A\n"
         "namespace B\ntheorem bernoulli_k2 (x : Nat) (h : 0 < x) : 0 < x := h\nend B\n")


def test_the_text_columns_read_the_checked_declaration():
    """A.bernoulli_k2 is reflexive in the file (V1 VACUOUS[text], so its label is VACUOUS); B.bernoulli_k2 is not
    (V1 PASS[text], not an open column). Each reads its own declaration."""
    fa = DV()(theorem="A.bernoulli_k2", s3=kc.s3_of(BERN), tele=kc.tele_of(BERN), text=TEXT2)
    fb = DV()(theorem="B.bernoulli_k2", s3=kc.s3_of(BERN), tele=kc.tele_of(BERN), text=TEXT2)
    assert fa["label_kind"] == "VACUOUS" and "V1" in fa["label_v3"]
    assert fb["label_kind"] == "OPEN" and not [c for c in fb["open_columns"] if c.startswith("V1=")]


def test_no_key_leaves_the_text_columns_open():
    f = DV()(theorem="bernoulli_k2", s3=kc.s3_of(BERN), tele=kc.tele_of(BERN), text=TEXT2)
    assert "V1=NOT_RUN" in f["open_columns"]


# ---------------------------------------------------------------- G-b: the witnessed columns
def test_a_tied_witness_reaches_row_5s_shape():
    """With the checked declaration's text and a tied witnessed run, the only open column is V9=UNDECLARED and every
    hypothesis was examined: the shape of the pass table's row 5."""
    text = "theorem bernoulli_k2 (x : Nat) (h : 0 < x) : 0 < x := h\n"
    s3 = kc.s3_of(BERN)
    f = DV()(theorem="bernoulli_k2", s3=s3, tele=kc.tele_of(BERN), witness=replace(s3, V4="WITNESSED"), text=text)
    assert (f["label_kind"], f["open_columns"], f["examined_full"]) == ("OPEN", ["V9=UNDECLARED"], "1/1")


def test_a_witness_not_tied_is_error_never_a_fallback():
    s3 = kc.s3_of(BERN)
    f = DV()(theorem="bernoulli_k2", s3=s3, tele=kc.tele_of(BERN), witness=replace(s3, V4="WITNESSED", HEAD="Eq"))
    assert f["label_kind"] == "ERROR" and "not tied" in f["label_v3"] and f["open_columns"] is None


def test_a_witnessed_run_not_bound_is_error():
    f = DV()(theorem="bernoulli_k2", s3=kc.s3_of(BERN), tele=kc.tele_of(BERN), witness_problem="its digests differ")
    assert f["label_kind"] == "ERROR" and "digests differ" in f["label_v3"]


def test_a_missing_s3_or_tele_is_error():
    f = DV()(theorem="bernoulli_k2", s3=ValueError("raised"), tele=kc.tele_of(BERN))
    assert f["label_kind"] == "ERROR" and f["open_columns"] is None


# ---------------------------------------------------------------- check_built with the vacuity sections
def test_every_theorem_gets_s3_and_tele_sections(monkeypatch):
    lock = K1.Lock()
    monkeypatch.setattr(KL, "cli_lock", lock)
    fake = T.Fake(T._good())
    rc, doc, _ = K1._doc(monkeypatch, fake)
    src = next(c[1] for c in fake.calls if "TelperionK.runSection" in c[1])
    assert "SEC S3" in src or "S3" in src
    t = doc["theorems"]["TpK.t"]
    assert t["label_kind"] == "OPEN" and t["examined_full"] and type(t["open_columns"]) is list and rc == 13


def test_row_9b_a_raised_s3_section_is_error(monkeypatch):
    monkeypatch.setattr(KL, "cli_lock", K1.Lock())

    class Raised(K1.Vac):
        def __call__(self, target, callback, **kw):
            r = super().__call__(target, callback, **kw)
            if r is not None and r.status == "OK" and "SEC S3" in r.output:
                out = r.output.replace(f"{T.TAG}-SEC S3 3 END", f"{T.TAG}-SEC S3 3 RAISED boom\n{T.TAG}-SEC S3 3 END")
                lines = [ln[len(T.TAG) + 1:] for ln in out.rstrip("\n").split("\n") if ln.startswith(T.TAG + "-")]
                r2 = type(r)(r.status, r.detail, lines[1:-1], out, list(r.axioms or []), [], r.olean_sha256,
                             r.olean_closure, r.trusted_env_sha256)
                r2.tag = T.TAG
                return r2
            return r
    monkeypatch.setattr(K1, "Vac", Raised)
    rc, doc, _ = K1._doc(monkeypatch, T.Fake(T._good()))
    assert rc == 11 and doc["theorems"]["TpK.t"]["verdict"] == "ERROR"


def test_row_9b_a_vacuity_function_that_raises_is_error(monkeypatch):
    monkeypatch.setattr(KL, "cli_lock", K1.Lock())
    mod = importlib.import_module("telperion.door_b_vacuity")

    def boom(**kw):
        raise RuntimeError("planted")
    monkeypatch.setattr(mod, "door_b_vacuity", boom)
    rc, doc, _ = K1._doc(monkeypatch, T.Fake(T._good()))
    t = doc["theorems"]["TpK.t"]
    assert rc == 11 and t["verdict"] == "ERROR" and t["label_kind"] == "ERROR"


def test_row_9b_a_witnessed_s3_run_not_bound_is_error(monkeypatch):
    monkeypatch.setattr(KL, "cli_lock", K1.Lock())
    K1._witnessed_classify(monkeypatch)

    class Unbound(K1.Vac):
        def __call__(self, target, callback, **kw):
            r = super().__call__(target, callback, **kw)
            if "TelperionK.runSection" not in callback and "namespace TelperionS3" in callback:
                r.olean_sha256 = "0" * 64
            return r
    monkeypatch.setattr(K1, "Vac", Unbound)
    rc, doc, _ = K1._doc(monkeypatch, T.Fake(T._witness_plan, witnessed=T._witnessed()),
                         "--witness", "TpK.t=⟨4, rfl⟩")
    t = doc["theorems"]["TpK.t"]
    assert rc == 11 and t["verdict"] == "ERROR" and "differs" in t["label_v3"]


# ---------------------------------------------------------------- the command
def test_file_is_required(monkeypatch):
    """--file is required (G-a, a-2): argparse refuses (2) before anything; no Lean is reachable from this test."""
    from telperion import cli
    from telperion.checks import lean_replay

    def no_lean(*a, **kw):
        raise AssertionError("a replay was reached")
    monkeypatch.setattr(lean_replay, "run_replay", no_lean)
    monkeypatch.setattr(KL, "cli_lock", K1.Lock())
    rc, out, err = None, "", ""
    try:
        rc = cli.main(["check-built", "--project", "/p", "--import", "TpK", "--theorem", "TpK.t"])
    except SystemExit as e:
        rc = e.code
    except AssertionError as e:
        rc = f"reached: {e}"
    assert rc == 2


def test_more_than_12_theorems_is_refused(monkeypatch):
    """K5-4a (K5_4_NOTE v0.2 z-3, FIT): the K5-2 deviation (more than 12 refused) is lifted; a run splits into
    composites of at most 12 and refuses more than 48 (exit 10, before the lock). The test keeps its name."""
    lock = K1.Lock()
    monkeypatch.setattr(KL, "cli_lock", lock)
    fake = T.Fake(T._good())
    rc, out, err = K1.run(monkeypatch, fake, theorems=[f"TpK.t{i}" for i in range(33)])    # G7-5b: 32 now
    assert rc == 10 and "at most 32" in err and fake.calls == [] and lock.taken == 0


def test_a_theorem_name_check_name_refuses_is_refused(monkeypatch):
    lock = K1.Lock()
    monkeypatch.setattr(KL, "cli_lock", lock)
    fake = T.Fake(T._good())
    rc, out, err = K1.run(monkeypatch, fake, theorems=("TpK.fun",))
    assert rc == 10 and fake.calls == [] and lock.taken == 0, err


def test_n1_a_value_error_inside_the_replay_path_is_gate_error_11(monkeypatch):
    """bb n-1: the input was refused before the lock, so a ValueError from inside the replay path is Telperion's, 11."""
    monkeypatch.setattr(KL, "cli_lock", K1.Lock())
    from telperion.kernel import pipeline as P

    def planted(*a, **kw):
        raise ValueError("planted inside the replay path")
    monkeypatch.setattr(P, "render_composite", planted)
    rc, out, err = K1.run(monkeypatch, T.Fake(T._good()))
    assert (rc, out) == (11, "") and "GATE_ERROR" in err and "planted" in err


def test_the_json_needs_the_vacuity_keys(monkeypatch):
    doc = K1._good_doc(monkeypatch)
    cj = K1.CJ()
    for k in ("label_v3", "label_kind", "examined", "examined_full", "V3FULL", "open_columns"):
        d = {**doc, "theorems": {"TpK.t": {kk: v for kk, v in doc["theorems"]["TpK.t"].items() if kk != k}}}
        with pytest.raises(cj.CheckJsonRefused):
            cj.read_check_json(d)
    d = {**doc, "theorems": {"TpK.t": {**doc["theorems"]["TpK.t"], "open_columns": "V9=UNDECLARED"}}}
    with pytest.raises(cj.CheckJsonRefused):
        cj.read_check_json(d)


def test_the_help_says_the_text_columns_are_about_the_file():
    text = " ".join(K1.cli_help("check-built").split())
    for phrase in ("are about THIS FILE", "bound to the checked olean only by its sha and its age",
                   "the [elab] columns are about the checked constant itself"):
        assert phrase in text, phrase
