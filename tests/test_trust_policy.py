"""K-0b C1 (O1): one TrustPolicy. Every existing axiom-set, floor and library-root definition is an ALIAS of
telperion.trust.policy (no behaviour change: K0B_COUNTS M-D found them all equal). scripts/guard_anchors.py keeps its
own literal (it is stdlib-only and runs outside the package), pinned here by a parity test. A new literal axiom set
anywhere else fails the grep test."""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

from telperion.trust import policy as P

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def test_values_are_the_existing_ones():
    assert P.CLEAN_AXIOMS_ORDERED == ("propext", "Quot.sound", "Classical.choice")
    assert P.CLEAN_AXIOMS == frozenset(AXIOMS)
    assert P.TOOLCHAIN_FLOOR == "leanprover/lean4:v4.34.1"
    assert P.LIBRARY_ROOTS == ("Init", "Lean", "Std", "Batteries", "Mathlib", "Aesop", "Qq", "ProofWidgets",
                               "Plausible", "LeanSearchClient", "ImportGraph", "Lake", "Cli")
    assert set(P.REFUSED_AXIOMS) == {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
    assert all(isinstance(r, str) and r for r in P.REFUSED_AXIOMS.values())


def test_every_existing_definition_is_an_alias():
    from telperion import closure_audit, comparator, islands, verify
    from telperion.checks import fingerprint, kernel_policy
    from telperion.missions import compose, judge, nanoda_direct
    assert comparator.CLEAN_AXIOMS is P.CLEAN_AXIOMS_ORDERED            # the tuple keeps its order
    assert judge.CLEAN_AXIOMS is P.CLEAN_AXIOMS_ORDERED
    assert compose.CLEAN_AXIOMS is P.CLEAN_AXIOMS                       # a frozenset, as before
    assert nanoda_direct.PERMITTED_AXIOMS is P.CLEAN_AXIOMS_ORDERED
    assert islands._CLEAN is P.CLEAN_AXIOMS_ORDERED
    assert verify._MATHLIB_AXIOMS is P.CLEAN_AXIOMS                     # a frozenset, as before
    assert kernel_policy.FLOOR is P.TOOLCHAIN_FLOOR
    assert closure_audit.DEFAULT_LIBRARY_ROOTS is P.LIBRARY_ROOTS
    assert fingerprint.LIBRARY_ROOTS is P.LIBRARY_ROOTS


def test_guard_anchors_parity():
    spec = importlib.util.spec_from_file_location("_ga_parity", ROOT / "scripts" / "guard_anchors.py")
    ga = importlib.util.module_from_spec(spec)
    sys.modules["_ga_parity"] = ga
    try:
        spec.loader.exec_module(ga)
    finally:
        sys.modules.pop("_ga_parity", None)
    assert ga.STANDARD_AXIOMS == P.CLEAN_AXIOMS


def test_default_policy_and_digest():
    d = P.DEFAULT_POLICY
    assert (d.clean_axioms, d.refused_axioms, d.toolchain_floor, d.library_roots) == \
        (P.CLEAN_AXIOMS, frozenset(P.REFUSED_AXIOMS), P.TOOLCHAIN_FLOOR, P.LIBRARY_ROOTS)
    assert P.policy_digest(d) == P.policy_digest(P.TrustPolicy(**{f: getattr(d, f) for f in d.__dataclass_fields__}))
    assert len(P.policy_digest(d)) == 64
    other = P.TrustPolicy(**{**{f: getattr(d, f) for f in d.__dataclass_fields__}, "toolchain_floor": "x"})
    assert P.policy_digest(other) != P.policy_digest(d)


@pytest.mark.parametrize("axs,want", [
    (["propext", "Quot.sound"], ((("propext", "Quot.sound")), (), ())),
    (["sorryAx", "propext"], (("propext",), ("sorryAx",), ())),
    (["Lean.ofReduceBool", "Foo.ax"], ((), ("Lean.ofReduceBool",), ("Foo.ax",))),
    ([], ((), (), ())),
])
def test_classify_axioms(axs, want):
    assert P.classify_axioms(axs) == want


# ---------------------------------------------------------------- the grep test: no new literal axiom set
EXEMPT = {"src/telperion/trust/policy.py", "scripts/guard_anchors.py"}


def literal_axiom_sets(path: Path) -> list[int]:
    """Line numbers of tuple/list/set literals with two or more of the clean axiom names as string constants."""
    out = []
    for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
            names = {e.value for e in node.elts if isinstance(e, ast.Constant) and isinstance(e.value, str)}
            if len(names & AXIOMS) >= 2:
                out.append(node.lineno)
    return out


def test_no_new_literal_axiom_set_outside_trust():
    hits = []
    for base in ("src", "scripts"):
        for f in sorted((ROOT / base).rglob("*.py")):
            rel = f.relative_to(ROOT).as_posix()
            if rel not in EXEMPT:
                hits += [f"{rel}:{n}" for n in literal_axiom_sets(f)]
    assert hits == [], hits


def test_the_grep_finds_a_planted_literal(tmp_path):
    f = tmp_path / "planted.py"
    f.write_text('OK = ("propext", "Quot.sound", "Classical.choice")\nNOT = ("propext",)\n', encoding="utf-8")
    assert literal_axiom_sets(f) == [1]


def test_memory_and_heartbeats_have_one_definition():
    """K-0b C11 (bb N-2): the policy's memory bound and heartbeat budget are THE values; the checks alias them."""
    import inspect
    from telperion import closure_audit
    from telperion.checks import lean_replay, negation_probe
    assert (P.DEFAULT_MEMORY_MB, P.DEFAULT_HEARTBEATS) == (8192, 200000)
    assert (P.DEFAULT_POLICY.memory_mb, P.DEFAULT_POLICY.heartbeats) == (P.DEFAULT_MEMORY_MB, P.DEFAULT_HEARTBEATS)
    assert lean_replay.DEFAULT_MEMORY_MB is P.DEFAULT_MEMORY_MB
    assert negation_probe.HEARTBEATS is P.DEFAULT_HEARTBEATS
    for fn in (lean_replay.run_replay, lean_replay.render_replay_script, closure_audit.run_closure_audit_replayed):
        assert inspect.signature(fn).parameters["heartbeats"].default is P.DEFAULT_HEARTBEATS, fn.__name__
