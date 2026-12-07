"""K-4 K4-3b: two fixes to the build cache (bb REVIEW_K4_3_4e1fead 88b0e10f, f-1, f-2, n-1), on fakes, with no Lean.

- f-1: a round's goal whose own build failed is judged directly, as alone, and so goes through C-2: a Cert from a hit
  followed by a failed Tie build is discarded, the entry marked bad, and the goal re-run cold.
- f-2: no error from the cache's own file work leaves the cache: a failed store is "not stored", a failed read (an
  entry that is a directory, a hit whose files cannot be written into the build folder) is a miss and a cold build.
- n-1: a platform without O_NOFOLLOW refuses the cache.
The fake fails a Tie build when the Cert olean it imports holds "BADIMPORT", as an olean that does not import would."""
from __future__ import annotations

import hashlib
import importlib
import json
import os

import pytest
import sympy as sp

from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import Status

from k4_world import BatchWorld, cert_for, gev

U = sp.Symbol("u", nonnegative=True)
VAR = "TELPERION_KERNEL_CACHE"
ENV, LEAN = "e" * 64, "1" * 64


def _c():
    return importlib.import_module("telperion.kernel.cache")


def unit(w, name):
    return ProveUnit(name=name, expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                     rungs=w.source(name, [gev(name)]))


def alone(w, name="ga"):
    return KernelPipeline.prove(unit(w, name), trusted_env="/env", vacuity=vacuity_outcome)


def batch(w, names):
    return importlib.import_module("telperion.kernel.batch").prove_batch(
        [unit(w, n) for n in names], trusted_env="/env", vacuity=vacuity_outcome)


def key_of(w, name):
    return _c().key(cert_for(name), w.pinned.toolchain, ENV, LEAN)


def parts_of(w, name):
    return {"toolchain": w.pinned.toolchain, "env_digest": ENV, "lean_sha256": LEAN,
            "cert_sha256": hashlib.sha256(cert_for(name).encode()).hexdigest()}


def bad_marked(d, k):
    return [p for p in d.iterdir() if p.name.startswith(f"{k}.entry.bad-")]


@pytest.fixture(autouse=True)
def _env(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")
    monkeypatch.delenv(VAR, raising=False)


@pytest.fixture
def cdir(monkeypatch, tmp_path):
    d = tmp_path / "cache"
    d.mkdir()
    os.chmod(d, 0o700)
    monkeypatch.setenv(VAR, str(d))
    return d


@pytest.fixture
def ledger(monkeypatch, tmp_path):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "on")
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    return tmp_path / "home" / "kernel_ledger.jsonl"


def _badimport(w, d, name):
    assert _c().Cache(str(d)).put(key_of(w, name), parts_of(w, name),
                                  {".olean": b"BADIMPORT" + cert_for(name).encode()})


# ---------------------------------------------------------------- f-1
def test_f1_alone_hit_then_failed_tie_build(monkeypatch, tmp_path, cdir, ledger):
    w = BatchWorld(monkeypatch, tmp_path)
    assert alone(w).cache == "stored"
    _badimport(w, cdir, "ga")
    o = alone(w)
    assert o.final.status is Status.KERNEL_CHECKED and len(o.attempts) == 1
    assert o.cache.startswith("discarded hit (row 6)") and bad_marked(cdir, key_of(w, "ga"))
    assert not ledger.exists() or ledger.read_text() == ""


def test_f1_round_hit_then_failed_tie_build(monkeypatch, tmp_path, cdir, ledger):
    w = BatchWorld(monkeypatch, tmp_path)
    assert [o.cache for o, _ in batch(w, ["ga", "gb"])] == ["stored", "stored"]
    _badimport(w, cdir, "gb")
    (oa, ia), (ob, ib) = batch(w, ["ga", "gb"])
    assert ob.final.status is Status.KERNEL_CHECKED and len(ob.attempts) == 1
    assert ob.cache.startswith("discarded hit (row 6)") and bad_marked(cdir, key_of(w, "gb"))
    assert not ledger.exists() or ledger.read_text() == ""
    assert oa.final.status is Status.KERNEL_CHECKED and oa.cache == "hit" and not ia.fell_back
    assert not bad_marked(cdir, key_of(w, "ga"))


# ---------------------------------------------------------------- f-2
def test_f2_store_oserror_at_mkstemp(monkeypatch, tmp_path, cdir):
    def full(*a, **kw):
        raise OSError(28, "No space left on device")
    monkeypatch.setattr(_c().tempfile, "mkstemp", full)
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w)
    assert o.final.status is Status.KERNEL_CHECKED and o.cache == "miss"
    assert not [p for p in cdir.iterdir() if p.name.endswith(".entry")]


def test_f2_entry_that_is_a_directory(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    k = key_of(w, "ga")
    (cdir / f"{k}.entry").mkdir()
    n = len(w.builds)
    o = alone(w)
    assert o.final.status is Status.KERNEL_CHECKED and o.cache == "stored"
    assert [b for b in w.builds[n:] if b["module"].endswith("_Cert")] and bad_marked(cdir, k)


def test_f2_hit_files_cannot_be_written(monkeypatch, tmp_path, cdir):
    """The hit path's own file work fails (the first mkdir of a Cert build folder): a miss, then a cold build."""
    w = BatchWorld(monkeypatch, tmp_path)
    assert alone(w).cache == "stored"
    real = os.mkdir
    state = {"armed": True}

    def once(path, *a, **kw):
        p = str(path)
        if state["armed"] and p.endswith("/build") and os.path.basename(os.path.dirname(p)).endswith("_Cert"):
            state["armed"] = False
            raise OSError(28, "No space left on device")
        return real(path, *a, **kw)
    monkeypatch.setattr(os, "mkdir", once)
    n = len(w.builds)
    o = alone(w)
    assert not state["armed"] and o.final.status is Status.KERNEL_CHECKED and o.cache == "stored"
    assert [b for b in w.builds[n:] if b["module"].endswith("_Cert")] and not bad_marked(cdir, key_of(w, "ga"))


# ---------------------------------------------------------------- n-1
def test_n1_no_nofollow_refuses_the_cache(monkeypatch, tmp_path, cdir):
    monkeypatch.delattr(os, "O_NOFOLLOW")
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w)
    assert o.cache_state == "refused" and "O_NOFOLLOW" in o.cache_why and o.final.status is Status.KERNEL_CHECKED
    assert json.loads(json.dumps(o.cache)) is None
