"""Track B, B-2c1 (sheet v0.4a; RED expectation v0.2): the evolve kernel check and the mined repository's comparator.

- P15 evolve/kernel.kernel_check_family: its emitted text is OWN (Q-2, as restated by bb s-2). It goes through the
  real lean_lint.gated_text, then verify_lean(..., input_kind=InputKind.OWN) with env_dir=lean_project; nothing is
  written into lean_project, and it starts nothing itself. A gate refusal propagates (fail closed, K-5).
- P3 source_mining_challenges.run_comparator_check: a required input_kind; FOREIGN is refused with F-CLOSED
  ("the mined repository's comparator") before the two "skipped" checks, returning {"status": "refused", ...}.

On fakes: certify, emit and verify_lean are faked in evolve.kernel's namespace; gated_text runs real. Nothing starts
Lean or lake (a spawn seam fails the row).
"""
from __future__ import annotations

import subprocess
import types
from pathlib import Path

import pytest

from telperion import confine as C
from telperion import lean_lint
from telperion.verify import VerifyResult

K = C.InputKind
TEXT = "theorem tb2c1_k : (1 : Nat) + 1 = 2 := by norm_num\n"


class SpawnReached(BaseException):
    """BaseException, so no `except Exception` in src can swallow it."""


def _boom(*a, **k):
    raise SpawnReached(f"a spawn seam was reached: {a[:1]!r}")


@pytest.fixture
def no_spawn(monkeypatch):
    monkeypatch.setattr(subprocess, "run", _boom)
    monkeypatch.setattr(subprocess, "Popen", _boom)


def _kernel(monkeypatch, tmp_path, text=TEXT, result=None):
    """evolve.kernel with certify and emit faked (one emitted text), gated_text real but recorded, and verify_lean
    faked. Returns (module, the recorded order, the verify_lean calls, lean_project)."""
    from telperion.evolve import kernel as M
    order, calls = [], []
    monkeypatch.setattr(M, "certify", lambda family: (order.append("certify"), object())[1])
    monkeypatch.setattr(M, "emit", lambda *a, **k: (order.append("emit"),
                                                    types.SimpleNamespace(files={"ProbeEvolve.lean": text}))[1])
    real_gate = lean_lint.gated_text

    def gate(t, *a, **k):
        order.append("gated_text")
        return real_gate(t, *a, **k)
    monkeypatch.setattr(lean_lint, "gated_text", gate)
    if hasattr(M, "gated_text"):
        monkeypatch.setattr(M, "gated_text", gate)
    res = result or VerifyResult(okay=True, axioms_clean=False, raw="lean said this\n" * 50)

    def verify(content, **kw):
        order.append("verify_lean")
        calls.append((content, kw))
        return res
    monkeypatch.setattr(M, "verify_lean", verify, raising=False)
    proj = tmp_path / "lean_project"
    proj.mkdir()
    (proj / "lakefile.toml").write_text('name = "P"\n', encoding="utf-8")
    return M, order, calls, proj


def _listing(d: Path):
    return sorted((p.relative_to(d).as_posix(), p.stat().st_size, p.stat().st_mtime_ns) for p in d.rglob("*"))


# -------------------------------------------------------------------------------------------------- P15, the K rows
def test_K1_the_text_goes_through_gated_text_before_verify_lean(tmp_path, monkeypatch, no_spawn):
    M, order, _calls, proj = _kernel(monkeypatch, tmp_path)
    M.kernel_check_family(object(), str(proj))
    assert "gated_text" in order and "verify_lean" in order, order
    assert order.index("gated_text") < order.index("verify_lean"), order


def test_K2_verify_lean_is_called_once_with_own_and_the_project(tmp_path, monkeypatch, no_spawn):
    M, _order, calls, proj = _kernel(monkeypatch, tmp_path)
    M.kernel_check_family(object(), str(proj))
    assert len(calls) == 1, calls
    content, kw = calls[0]
    assert kw["input_kind"] is K.OWN
    assert Path(kw["env_dir"]) == proj
    assert content.rstrip() == TEXT.rstrip()


def test_K3_nothing_is_written_into_lean_project(tmp_path, monkeypatch, no_spawn):
    M, _order, _calls, proj = _kernel(monkeypatch, tmp_path)
    before = _listing(proj)
    M.kernel_check_family(object(), str(proj))
    assert _listing(proj) == before


def test_K4_kernel_check_family_starts_nothing_itself(tmp_path, monkeypatch, no_spawn):
    M, _order, _calls, proj = _kernel(monkeypatch, tmp_path)
    M.kernel_check_family(object(), str(proj))                 # the seam fails the row if reached


def test_K5_a_gate_refusal_propagates_and_verify_lean_is_not_called(tmp_path, monkeypatch, no_spawn):
    bad = "theorem tb2c1_bad : (1 : Nat) + 1 = 2 := by native_decide\n"
    M, _order, calls, proj = _kernel(monkeypatch, tmp_path, text=bad)
    with pytest.raises(lean_lint.LeanLintError):
        M.kernel_check_family(object(), str(proj))
    assert calls == []


def test_K6_the_return_keeps_its_shape_from_the_verify_result(tmp_path, monkeypatch, no_spawn):
    res = VerifyResult(okay=False, axioms_clean=False, returncode=0, raw="x" * 1000, errors=["e"])
    M, _order, _calls, proj = _kernel(monkeypatch, tmp_path, result=res)
    green, art = M.kernel_check_family(object(), str(proj))
    assert green is False                                       # okay, not returncode == 0 ([BC], named)
    assert art == {"lean": TEXT, "stderr": "x" * 400}


# --------------------------------------------------------------------------------------------------- P3, the S rows
def _repo(tmp_path: Path, lakefile=True) -> Path:
    r = tmp_path / "repo"
    (r / "ComparatorChallenges").mkdir(parents=True)
    (r / "ComparatorChallenges" / "X.json").write_text("{}", encoding="utf-8")
    if lakefile:
        (r / "lakefile.toml").write_text('name = "R"\n', encoding="utf-8")
    return r


def test_S1_input_kind_is_required_and_a_str_is_refused(tmp_path, monkeypatch, no_spawn):
    from telperion import source_mining_challenges as M
    from telperion.source_mining_challenges import run_comparator_check
    # bb's RED ruling on S-1: no lake on any host, so today's first call is "skipped" and the row fails at DID NOT
    # RAISE everywhere; at green kind_of raises before which is consulted
    monkeypatch.setattr(M.shutil, "which", lambda name: None)
    r = _repo(tmp_path)
    with pytest.raises(TypeError, match="input_kind"):
        run_comparator_check(r, r / "ComparatorChallenges" / "X.json")
    with pytest.raises(TypeError, match="InputKind"):
        run_comparator_check(r, r / "ComparatorChallenges" / "X.json", input_kind="foreign")


def test_S2_foreign_is_refused_with_the_fixed_sentence(tmp_path, monkeypatch, no_spawn):
    from telperion import source_mining_challenges as M
    from telperion.source_mining_challenges import run_comparator_check
    # bb's D ruling on S-2: lake "found" on any host, so the row does not depend on this host's PATH
    monkeypatch.setattr(M.shutil, "which", lambda name: "/fake/lake")
    r = _repo(tmp_path)
    got = run_comparator_check(r, r / "ComparatorChallenges" / "X.json", input_kind=K.FOREIGN)
    want = C.REFUSAL["F-CLOSED"].format(place="the mined repository's comparator")
    assert got == {"status": "refused", "reason": want}


def test_S3_foreign_is_refused_before_the_skipped_checks(tmp_path, monkeypatch, no_spawn):
    from telperion import source_mining_challenges as M
    monkeypatch.setattr(M.shutil, "which", lambda name: None)             # lake not on PATH
    r = _repo(tmp_path, lakefile=False)                                    # and no lakefile
    got = M.run_comparator_check(r, r / "ComparatorChallenges" / "X.json", input_kind=K.FOREIGN)
    assert got["status"] == "refused", got


def test_S4_foreign_starts_nothing_and_looks_for_no_lake(tmp_path, monkeypatch, no_spawn):
    from telperion import source_mining_challenges as M
    monkeypatch.setattr(M.shutil, "which", _boom)
    r = _repo(tmp_path)
    M.run_comparator_check(r, r / "ComparatorChallenges" / "X.json", input_kind=K.FOREIGN)


def test_S5_own_keeps_todays_path(tmp_path, monkeypatch):
    from telperion import source_mining_challenges as M
    seen = []

    def run(argv, **kw):
        seen.append((list(argv), kw))
        return subprocess.CompletedProcess(argv, 0, "out", "err")
    monkeypatch.setattr(M.shutil, "which", lambda name: "/fake/lake")
    monkeypatch.setattr(M.subprocess, "run", run)
    r = _repo(tmp_path)
    cfg = r / "ComparatorChallenges" / "X.json"
    got = M.run_comparator_check(r, cfg, timeout=77, input_kind=K.OWN)
    (argv, kw), = seen
    assert argv == ["lake", "exe", "comparator", str(cfg)] and Path(kw["cwd"]) == r and kw["timeout"] == 77
    assert got["returncode"] == 0 and got["stdout_tail"] == "out" and got["stderr_tail"] == "err"


def test_S6_the_docstring_names_the_refused_status():
    from telperion.source_mining_challenges import run_comparator_check
    assert "refused" in (run_comparator_check.__doc__ or "")
