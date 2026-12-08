"""K-4 K4-3: the build cache (kernel/cache.py) under C-1 and C-2, on fakes, with no Lean (K4_3_NOTE v0.1 8d1ecc6f;
bb's review 085bb49a, r-1..r-4, t-1..t-3; K4_SHEET v0.4 section 3; D-K4-1: no verdict cache).

- C-1: only the Cert's build is ever served from the cache; Stmt and Tie are built from the run's own text, every run.
- C-2: a run whose Cert came from a hit and that is not KERNEL_CHECKED is discarded (no attempt, no ledger line), the
  entry is marked bad, and the rung runs again cold. So a hit can only give KERNEL_CHECKED or be thrown away.
- With the cache on, the Cert is `TpK_<chash>_Cert` (chash = the key's first 16 hex), so a later run can import it.
- The key: the Cert text, the toolchain, the trusted env's digest, the lean binary's sha256, CACHE_VERSION.
- An entry is read only from a directory that is yours alone (checked at every read), only if it is a regular file
  you own opened without following a symlink, and only if every recorded sha256 matches; anything else is a miss and
  marked bad (r-1). Lean LOADS a cached olean, so the cache directory must be yours alone.
- No KERNEL_CHECKED without a replay of this process. The fake builds write each module's source text as its olean."""
from __future__ import annotations

import ast
import hashlib
import importlib
import json
import os
from pathlib import Path

import pytest
import sympy as sp

from telperion import cli
from telperion import prove as prove_mod
from telperion.checks.build import build_module
from telperion.kernel import assemble as A
from telperion.kernel import pipeline as P
from telperion.kernel.pipeline import KernelPipeline, ProveUnit
from telperion.kernel_vacuity import vacuity_outcome
from telperion.trust.claims import Status

from k4_world import BatchWorld, cert_for, gev

U = sp.Symbol("u", nonnegative=True)
VAR = "TELPERION_KERNEL_CACHE"
ENV, LEAN = "e" * 64, "1" * 64


def _c():
    return importlib.import_module("telperion.kernel.cache")


def unit(world, name, events=None):
    return ProveUnit(name=name, expression="1 + u", expr=1 + U, symbols=(U,), namespace=None,
                     rungs=world.source(name, events if events is not None else [gev(name)]))


def alone(w, name="ga"):
    return KernelPipeline.prove(unit(w, name), trusted_env="/env", vacuity=vacuity_outcome)


def batch(w, names):
    return importlib.import_module("telperion.kernel.batch").prove_batch(
        [unit(w, n) for n in names], trusted_env="/env", vacuity=vacuity_outcome)


def verdict(o):
    return (o.final.status, o.final.row, (o.vacuity or {}).get("outcome"))


def key_of(w, name):
    return _c().key(cert_for(name), w.pinned.toolchain, ENV, LEAN)


def parts_of(w, name):
    return {"toolchain": w.pinned.toolchain, "env_digest": ENV, "lean_sha256": LEAN,
            "cert_sha256": hashlib.sha256(cert_for(name).encode()).hexdigest()}


def cert_builds(w):
    return [b["module"] for b in w.builds if b["module"].endswith("_Cert")]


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


def _rewrite(w, d, name, data: bytes):
    """Put a valid entry for `name`'s key holding `data` as its olean (a well-formed, sha-correct entry)."""
    assert _c().Cache(str(d)).put(key_of(w, name), parts_of(w, name), {".olean": data})


# ---------------------------------------------------------------- off, refused, the key
def test_cache_off_by_default(monkeypatch, tmp_path):
    def never(*a, **kw):
        raise AssertionError("the cache was read with the variable unset")
    monkeypatch.setattr(_c().Cache, "get", never)
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w)
    assert o.final.status is Status.KERNEL_CHECKED and o.cache_state is None and o.cache is None
    assert cert_builds(w) == [f"TpK_{o.rand}_Cert"]


@pytest.mark.parametrize("case", ["missing", "a_file", "a_symlink", "mode_0755", "mode_0750"])
def test_cache_dir_refused(case, monkeypatch, tmp_path):
    real = tmp_path / "real"
    real.mkdir()
    os.chmod(real, 0o700)
    target = tmp_path / "c"
    if case == "a_file":
        target.write_text("x")
    elif case == "a_symlink":
        target.symlink_to(real)
    elif case.startswith("mode_"):
        target.mkdir()
        os.chmod(target, int(case[-4:], 8))
    monkeypatch.setenv(VAR, str(target))
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w)
    assert o.cache_state == "refused" and o.cache_why and o.final.status is Status.KERNEL_CHECKED
    assert list(real.iterdir()) == [] and o.cache is None


@pytest.mark.parametrize("part", ["cert_text", "toolchain", "env_digest", "lean_sha256", "cache_version",
                                  "memory_not_in_key"])
def test_key_inputs(part, monkeypatch, tmp_path, cdir):
    c = _c()
    base = dict(cert_text="T", toolchain="tc", env_digest="E", lean_sha256="L")
    if part == "memory_not_in_key":
        monkeypatch.setenv("TELPERION_LEAN_MEMORY_MB", "4096")
        w = BatchWorld(monkeypatch, tmp_path)
        assert alone(w).cache == "stored"
        monkeypatch.delenv("TELPERION_LEAN_MEMORY_MB")
        assert alone(w).cache == "hit"
        return
    if part == "cache_version":
        assert c.key(**base) != c.key(**base, version=c.CACHE_VERSION + 1)
        return
    assert c.key(**base) != c.key(**dict(base, **{part: base[part] + "x"}))


def test_key_is_length_prefixed():
    c = _c()
    assert c.key("ab", "c", "E", "L") != c.key("a", "bc", "E", "L")


def test_build_options_pinned_with_cache_version(tmp_path):
    seen = []

    def runner(argv, cwd, timeout, env=None):
        seen.append(list(argv))
        return 0, ""
    (tmp_path / "w").mkdir()
    build_module("x", "M", workdir=tmp_path / "w", search=["/s"], prefix=[], lean="/lean", timeout=1, memory_mb=8192,
                 runner=runner)
    w = tmp_path / "w"
    assert seen == [["env", "LEAN_PATH=/s", "/lean", "--memory=8192", "-R", str(w / "src"), "-o",
                     str(w / "build" / "M.olean"), str(w / "src" / "M.lean")]]
    assert _c().CACHE_VERSION == 1 and len(_c().BUILD_ARGV) == len(seen[0])


# ---------------------------------------------------------------- the content-derived name (F-4, T-7)
def test_cert_name_content_derived_when_on(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    o = alone(w)
    chash = key_of(w, "ga")[:16]
    assert chash != o.rand and cert_builds(w) == [f"TpK_{chash}_Cert"]
    tie = next(b["text"] for b in w.builds if b["module"].endswith("_Tie"))
    assert f"import TpK_{chash}_Cert\n" in tie and o.final.status is Status.KERNEL_CHECKED
    seen = [t for kind, t in w.validated if kind == "tie"]                 # bb n-3: built == validated but one line
    assert seen == [tie.replace(f"import TpK_{chash}_Cert\n", f"import TpK_{o.rand}_Cert\n", 1)] and seen[0] != tie


def test_assemble_refuses_text_naming_its_chash():
    for chash, text in (("0123456789abcdef", "-- TpK_0123456789abcdef\n"), ("XYZ", "x")):
        with pytest.raises(ValueError):
            A.assemble("0 ≤ u", text, "exact x", chash=chash)


# ---------------------------------------------------------------- store, hit, C-1, C-2
def test_first_run_stores_second_run_hits(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    o1 = alone(w)
    n_builds, n_replays = len(w.builds), len(w.replays)
    o2 = alone(w)
    second = w.replays[n_replays:]
    assert o1.cache == "stored" and o2.cache == "hit" and verdict(o1) == verdict(o2)
    assert not [b for b in w.builds[n_builds:] if b["module"].endswith("_Cert")]
    assert sum("TelperionK.runSection" in r["src"] for r in second) == 1
    assert sum("TelperionK.runSection" not in r["src"] for r in second) == 1        # both replays still ran


def test_c1_stmt_and_tie_always_built_fresh(monkeypatch, tmp_path, cdir):
    """A cache that answers EVERY lookup: the right bytes for this goal's Cert, `stmt := True` for anything else. The
    Stmt and the Tie are still built in every run, and the run's record equals a cold run's (the FP reads the Stmt
    olean the replay was given)."""
    true_stmt = b"import Mathlib\nnamespace TpK_x\ndef stmt : Prop := True\nend TpK_x\n"
    want_cert = hashlib.sha256(cert_for("ga").encode()).hexdigest()

    def answers_everything(self, k, parts):
        return {".olean": cert_for("ga").encode() if parts.get("cert_sha256") == want_cert else true_stmt}
    monkeypatch.setattr(_c().Cache, "get", answers_everything)
    w = BatchWorld(monkeypatch, tmp_path)
    w.fp_from_olean = True
    o = alone(w)
    mods = [b["module"].rsplit("_", 1)[1] for b in w.builds]
    assert mods == ["Stmt", "Tie"] and o.cache == "hit"
    monkeypatch.delenv(VAR)
    w2 = BatchWorld(monkeypatch, tmp_path)
    w2.fp_from_olean = True
    cold = alone(w2)
    assert (verdict(o), o.statement_fingerprint) == (verdict(cold), cold.statement_fingerprint)
    assert "True" not in str(o.statement_fingerprint)


@pytest.mark.parametrize("bad", ["reject", "sorryax"])
def test_c2_hit_not_checked_is_rerun_cold(bad, monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    assert alone(w).cache == "stored"
    _rewrite(w, cdir, "ga", {"reject": b"REJECT", "sorryax": b"sorryAx"}[bad] + cert_for("ga").encode())
    o = alone(w)
    assert o.final.status is Status.KERNEL_CHECKED and len(o.attempts) == 1
    assert o.cache.startswith("discarded hit (row ") and o.cache.endswith("re-run cold")
    k = key_of(w, "ga")
    assert not (cdir / f"{k}.entry").exists() and [p for p in cdir.iterdir() if p.name.startswith(f"{k}.entry.bad-")]
    assert alone(w).cache != "hit"


def test_c2_no_ledger_from_a_discarded_hit(monkeypatch, tmp_path, cdir):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "on")
    monkeypatch.setenv("TELPERION_HOME", str(tmp_path / "home"))
    w = BatchWorld(monkeypatch, tmp_path)
    alone(w)
    _rewrite(w, cdir, "ga", b"REJECT" + cert_for("ga").encode())
    o = alone(w)
    led = tmp_path / "home" / "kernel_ledger.jsonl"
    assert o.final.status is Status.KERNEL_CHECKED and (not led.exists() or led.read_text() == "")


@pytest.mark.parametrize("case", ["flipped_byte", "truncated_header", "other_keys_entry"])
def test_corrupted_entry_is_a_miss(case, monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    alone(w)
    k = key_of(w, "ga")
    f = cdir / f"{k}.entry"
    data = f.read_bytes()
    if case == "flipped_byte":
        f.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
    elif case == "truncated_header":
        f.write_bytes(data[:10])
    else:
        _c().Cache(str(cdir)).put("f" * 64, parts_of(w, "ga"), {".olean": cert_for("ga").encode()})
        os.replace(cdir / f"{'f' * 64}.entry", f)
    n = len(w.builds)
    o = alone(w)
    assert o.cache == "stored" and o.final.status is Status.KERNEL_CHECKED
    assert [b for b in w.builds[n:] if b["module"].endswith("_Cert")]                 # built cold
    assert [p for p in cdir.iterdir() if p.name.startswith(f"{k}.entry.bad-")]


@pytest.mark.parametrize("case", ["symlink_entry", "foreign_owner"])
def test_entry_not_a_regular_file_of_yours(case, monkeypatch, tmp_path, cdir):
    """r-1: an entry is read only if it is a regular file owned by you, opened without following a symlink."""
    w = BatchWorld(monkeypatch, tmp_path)
    alone(w)
    k = key_of(w, "ga")
    f = cdir / f"{k}.entry"
    if case == "symlink_entry":
        elsewhere = tmp_path / "elsewhere.entry"
        os.replace(f, elsewhere)
        f.symlink_to(elsewhere)
    else:
        real = os.fstat

        def foreign(fd):
            st = real(fd)
            return os.stat_result((st.st_mode, st.st_ino, st.st_dev, st.st_nlink, st.st_uid + 1, *st[5:10]))
        monkeypatch.setattr(_c(), "_fstat", foreign)
    n = len(w.builds)
    o = alone(w)
    assert o.cache != "hit" and [b for b in w.builds[n:] if b["module"].endswith("_Cert")]
    assert [p for p in cdir.iterdir() if p.name.startswith(f"{k}.entry.bad-")]


def test_directory_checked_at_every_read(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    alone(w)
    k = key_of(w, "ga")
    c = _c().Cache(str(cdir))
    os.chmod(cdir, 0o755)
    try:
        assert c.get(k, parts_of(w, "ga")) is None and (cdir / f"{k}.entry").exists()      # not read, not marked
    finally:
        os.chmod(cdir, 0o700)
    assert c.get(k, parts_of(w, "ga")) is not None


def test_entry_written_atomically(monkeypatch, tmp_path, cdir):
    c = _c().Cache(str(cdir))

    def fail(*a, **kw):
        raise OSError("planted")
    monkeypatch.setattr(_c().os, "replace", fail)
    assert c.put("a" * 64, {"p": 1}, {".olean": b"x"}) is False
    monkeypatch.undo()
    names = [p.name for p in cdir.iterdir()]
    assert f"{'a' * 64}.entry" not in names and any(n.startswith(".tmp-") for n in names)


def test_entry_stored_only_after_kernel_checked(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path, {"ga": {"tie": "TIE MISMATCH main is not a theorem"}})
    o = alone(w)
    assert o.final.row == "10" and not [p for p in cdir.iterdir() if p.name.endswith(".entry")]


def test_store_needs_exactly_the_expected_files(monkeypatch, tmp_path, cdir):
    """r-3: a Cert build folder holding anything but `<module>.olean` is not stored."""
    w = BatchWorld(monkeypatch, tmp_path, {"ga": {"extra_build_file": True}})
    o = alone(w)
    assert o.final.status is Status.KERNEL_CHECKED and o.cache.startswith("miss (not storable")
    assert not [p for p in cdir.iterdir() if p.name.endswith(".entry")]


def test_no_kernel_checked_without_a_replay(monkeypatch, tmp_path, cdir):
    """D-K4-1: fake verdict files in the cache directory and every cache variable set change nothing; a hit whose
    replay cannot run is never KERNEL_CHECKED; a normal hit's KERNEL_CHECKED has its replays in this process."""
    for name in ("verdict.json", "KERNEL_CHECKED", f"{'0' * 64}.verdict"):
        (cdir / name).write_text('{"status": "KERNEL_CHECKED"}')
    monkeypatch.setenv("TELPERION_VERDICT_CACHE", str(cdir))
    w = BatchWorld(monkeypatch, tmp_path)
    n = len(w.replays)
    first = alone(w)
    assert first.final.status is Status.KERNEL_CHECKED and len(w.replays) - n == 2
    w.knobs["ga"] = {"replay": ("ERROR", "lean exited 1: boom")}
    o = alone(w)
    assert o.final.status is not Status.KERNEL_CHECKED


def test_batch_uses_the_cache(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    assert [o.cache for o, _ in batch(w, ["ga", "gb"])] == ["stored", "stored"]
    n_b, n_c, n_w = len(w.builds), len(w.composites), len(w.w2)
    res = batch(w, ["ga", "gb"])
    assert [o.cache for o, _ in res] == ["hit", "hit"] and all(not i.fell_back for _, i in res)
    assert not [b for b in w.builds[n_b:] if b["module"].endswith("_Cert")]
    assert len(w.composites) - n_c == 1 and len(w.w2) - n_w == 1
    assert [verdict(o) for o, _ in res] == [(Status.KERNEL_CHECKED, "14", "FULL")] * 2


def test_b1_single_after_a_hit_is_c2(monkeypatch, tmp_path, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    batch(w, ["ga", "gb"])
    _rewrite(w, cdir, "gb", b"REJECT" + cert_for("gb").encode())
    (oa, ia), (ob, ib) = batch(w, ["ga", "gb"])
    assert ia.fell_back and ib.fell_back                          # the round's replay FAILED: both alone
    assert oa.cache == "hit" and ob.cache.startswith("discarded hit (row 8)")
    assert verdict(ob) == (Status.KERNEL_CHECKED, "14", "FULL")
    assert [p for p in cdir.iterdir() if p.name.startswith(f"{key_of(w, 'gb')}.entry.bad-")]


def test_name_clash_sends_goals_alone(monkeypatch, tmp_path, cdir):
    """bb t-2: two keys sharing their first 16 hex characters in one round: alone, never a traceback."""
    real = _c().key
    monkeypatch.setattr(_c(), "key", lambda *a, **kw: "0123456789abcdef" + real(*a, **kw)[16:])
    w = BatchWorld(monkeypatch, tmp_path)
    res = batch(w, ["ga", "gb"])
    assert all(i.fell_back and "name clash" in i.why for _, i in res)
    assert [o.final.status for o, _ in res] == [Status.KERNEL_CHECKED] * 2


# ---------------------------------------------------------------- the record, the help, the layer
@pytest.mark.parametrize("which", ["one_goal", "goals_refused"])
def test_cache_json_records_the_state(which, monkeypatch, tmp_path, capsys, cdir):
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    if which == "one_goal":
        cli.main(["prove", "1 + u", "--symbols", "u", "--name", "ga", "--kernel", "--json"])
        j = json.loads(capsys.readouterr().out)
        assert j["kernel"]["cache"] == {"state": "on", "why": None, "cert": "stored"}
    else:
        os.chmod(cdir, 0o755)
        f = tmp_path / "g.jsonl"
        f.write_text("".join(json.dumps({"expression": "1 + u", "symbols": "u", "name": n}) + "\n"
                             for n in ("ga", "gb")), encoding="utf-8")
        cli.main(["prove", "--kernel", "--goals", str(f), "--json"])
        o = capsys.readouterr()
        lines = [json.loads(x) for x in o.out.splitlines()]
        assert [j["kernel"]["cache"]["state"] for j in lines] == ["refused", "refused"]
        assert o.err.count("kernel build cache is refused") == 1 and [j["verdict"] for j in lines] == \
            ["KERNEL_CHECKED", "KERNEL_CHECKED"]
        os.chmod(cdir, 0o700)


def test_help_states_the_cache(capsys):
    with pytest.raises(SystemExit):
        cli.main(["prove", "--help"])
    out = " ".join(capsys.readouterr().out.split())
    for phrase in ("TELPERION_KERNEL_CACHE", "caches the Cert module's build only", "off by default",
                   "must be yours alone, because Lean loads what is in it", "There is no verdict cache",
                   "every KERNEL_CHECKED comes from a replay in the same run", "not INFRA"):
        assert phrase in out, phrase


def test_cache_module_imports_stdlib_only():
    tree = ast.parse(Path(_c().__file__).read_text(encoding="utf-8"))
    mods = {a.name.split(".")[0] for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names}
    mods |= {n.module.split(".")[0] for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.module}
    rel = [n for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.level]
    assert mods <= {"__future__", "hashlib", "json", "os", "stat", "tempfile", "time"} and rel == []
