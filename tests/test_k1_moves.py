"""K-1 K1-2 (sheet v0.3 Q-2): the audit's and the S3 probe's Lean sides move DOWN into checks/, verbatim.

- checks/audit.py takes, from closure_audit.py, the spec, the replay callback and its renderer, the result classes and
  both output parsers (13 top-level names, located by an ast dependency closure); closure_audit keeps the legacy
  `lake env lean` path and the orchestrator, and re-exports every moved name.
- checks/vacuity_sections.py takes, from vacuity_probes.py, everything from TRIV_BATTERY through run_s3 (43 names);
  vacuity_probes keeps the battery glue (it needs vacuity_battery) and re-exports every moved name.
Pinned here: identity of every re-export; each moved definition is the pre-move one (ast, with relative imports
resolved to absolute module names, since a function-level `from .checks.x import` must become `from .x import`
one package down); the pre-move references are the files at b512765 (tests/fixtures/k1_premove, md5-pinned). The
layer rules that keep them down are in tests/test_layers.py."""
from __future__ import annotations

import ast
import hashlib
from pathlib import Path

import pytest

from telperion import closure_audit, vacuity_probes
from telperion.checks import audit, vacuity_sections

ROOT = Path(__file__).resolve().parents[1]
PRE = ROOT / "tests" / "fixtures" / "k1_premove"
PRE_MD5 = {"closure_audit_at_b512765.py": "e8c36a1977246a298da62e2c67eae7a7",
           "vacuity_probes_at_b512765.py": "035cffddb5294ac185431fa849875f52"}
AUDIT_NAMES = ("DEFAULT_ABSENT_CONSTANTS", "PROTOCOL_PREFIX", "PROTOCOL_VERSION", "ClosureAuditError", "AuditSpec",
               "PLACEHOLDER_NONCE", "_CALLBACK", "lean_name_data", "render_audit_callback", "TargetInfo", "AuditResult",
               "parse_audit_output", "replayed_audit_result")
VACUITY_NAMES = ("TRIV_BATTERY", "FPLUS_TACTIC", "RUNTIME_KINDS", "STATUSES", "_PROBE_FOLD", "F_NOT_REFUTED",
                 "F_UNSEARCHED", "GAVEUP_REASON", "V1_ELAB_VALUES", "V6_NA", "V8_ELAB_VALUES", "V8_LIMIT",
                 "INCONSISTENT_ALERT", "EXEMPT_UNCLEAN_FALSE", "EXEMPT_INCONCLUSIVE", "S3Discrepancy", "S3Columns",
                 "_HELPERS", "_LINE", "_SECTIONS", "_RUNTIME_LIST", "PATCHES", "render_callback", "probe_lines", "_one",
                 "_protocol_error", "_all_error", "_V5_DONE", "_names", "_v5", "_head", "_unclean", "_v3", "_fplus",
                 "_f", "_v4", "_v6", "columns", "expected_verdict", "cross_check", "require_agreement",
                 "columns_from_replay", "run_s3")


def test_premove_references_are_pinned():
    for name, md5 in PRE_MD5.items():
        assert hashlib.md5((PRE / name).read_bytes()).hexdigest() == md5, name


@pytest.mark.parametrize("name", AUDIT_NAMES)
def test_closure_audit_re_exports_the_moved_audit_names(name):
    assert getattr(closure_audit, name) is getattr(audit, name)


@pytest.mark.parametrize("name", VACUITY_NAMES)
def test_vacuity_probes_re_exports_the_moved_names(name):
    assert getattr(vacuity_probes, name) is getattr(vacuity_sections, name)


class _Absolute(ast.NodeTransformer):
    """Rewrite relative ImportFrom nodes to absolute module names, as resolved from `package`."""

    def __init__(self, package: str):
        self.package = package

    def visit_ImportFrom(self, node):
        if node.level:
            base = self.package.split(".")[: len(self.package.split(".")) - (node.level - 1)]
            node = ast.ImportFrom(module=".".join(base + ([node.module] if node.module else [])), names=node.names,
                                  level=0)
        return node


def _defs(text: str, package: str) -> dict[str, str]:
    out = {}
    for n in _Absolute(package).visit(ast.parse(text)).body:
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)):
            out[n.name] = ast.dump(n)
        elif isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name):
            out[n.targets[0].id] = ast.dump(n)
        elif isinstance(n, ast.AnnAssign) and isinstance(n.target, ast.Name):
            out[n.target.id] = ast.dump(n)
    return out


#: Definitions a LATER K-1 commit added to a moved-to module, by name (anything else unlisted still fails below).
ADDED_LATER = {"src/telperion/checks/audit.py": {"render_audit_section"},                          # K1-3
               "src/telperion/checks/vacuity_sections.py": {"render_s3_section"}}                  # K1-3


@pytest.mark.parametrize("pre,new,new_pkg,names", [
    ("closure_audit_at_b512765.py", "src/telperion/checks/audit.py", "telperion.checks", AUDIT_NAMES),
    ("vacuity_probes_at_b512765.py", "src/telperion/checks/vacuity_sections.py", "telperion.checks", VACUITY_NAMES),
])
def test_each_moved_definition_is_the_pre_move_one(pre, new, new_pkg, names):
    old = _defs((PRE / pre).read_text(encoding="utf-8"), "telperion")
    got = _defs((ROOT / new).read_text(encoding="utf-8"), new_pkg)
    assert set(names) <= set(old) and set(names) <= set(got)
    assert [n for n in names if got[n] != old[n]] == []
    extra = set(got) - set(names) - ADDED_LATER[new]
    assert extra == set(), extra                    # the new module defines nothing else


@pytest.mark.parametrize("pre,src,names", [
    ("closure_audit_at_b512765.py", "src/telperion/closure_audit.py", AUDIT_NAMES),
    ("vacuity_probes_at_b512765.py", "src/telperion/vacuity_probes.py", VACUITY_NAMES),
])
def test_what_stays_is_unchanged_and_nothing_is_left_behind(pre, src, names):
    old = _defs((PRE / pre).read_text(encoding="utf-8"), "telperion")
    now = _defs((ROOT / src).read_text(encoding="utf-8"), "telperion")
    assert not set(names) & set(now)                # no copy left behind
    assert set(now) == set(old) - set(names)
    assert [n for n in now if now[n] != old[n] and not _changed_later_as_pinned(src, n, now[n])] == []


#: A definition that stayed and that a LATER item changed on purpose, by (src, name), each pinned to the md5 of its
#: exact source text (ast.get_source_segment) as that item leaves it, so any further edit is red again (bb y-1). The
#: pin is of the source, not of `_defs`' ast.dump, whose text differs between Python versions (branch run
#: 53180439751).
CHANGED_LATER = {
    ("src/telperion/closure_audit.py", "run_closure_audit"): "72ed4d8e17fc0bb48b31138128d13318",   # B-2a k-3
}


def _source_segment(src: str, name: str) -> str:
    text = (ROOT / src).read_text(encoding="utf-8")
    node = next(n for n in ast.parse(text).body
                if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == name)
    return ast.get_source_segment(text, node)


def _changed_later_as_pinned(src: str, name: str, _text: str) -> bool:
    pin = CHANGED_LATER.get((src, name))
    return pin is not None and hashlib.md5(_source_segment(src, name).encode()).hexdigest() == pin


def test_changed_later_entries_differ_from_the_fixture_and_equal_their_pin():
    """bb y-1: each CHANGED_LATER entry stands for a real change (it differs from the pre-move fixture) and is held
    to its pinned text (its md5 equals the pin), so no entry hides an unchanged definition or an unpinned edit."""
    fixtures = {"src/telperion/closure_audit.py": "closure_audit_at_b512765.py",
                "src/telperion/vacuity_probes.py": "vacuity_probes_at_b512765.py"}
    for (src, name), pin in CHANGED_LATER.items():
        old = _defs((PRE / fixtures[src]).read_text(encoding="utf-8"), "telperion")
        now = _defs((ROOT / src).read_text(encoding="utf-8"), "telperion")
        assert name in old and name in now, (src, name)
        assert now[name] != old[name], (src, name, "does not differ from the fixture")
        got = hashlib.md5(_source_segment(src, name).encode()).hexdigest()
        assert got == pin, (src, name, "differs from its pin")


def test_the_moved_modules_import_only_stdlib_trust_and_checks():
    for f in ("checks/audit.py", "checks/vacuity_sections.py"):
        tree = ast.parse((ROOT / "src" / "telperion" / f).read_text(encoding="utf-8"))
        for n in ast.walk(tree):
            if isinstance(n, ast.ImportFrom) and n.level:
                full = _Absolute("telperion.checks").visit_ImportFrom(n).module
                assert full.startswith(("telperion.checks", "telperion.trust")), (f, full)
            elif isinstance(n, ast.ImportFrom):
                assert not (n.module or "").startswith("telperion"), (f, n.module)
