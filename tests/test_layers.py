"""K-0b C4 (O3-c): the layer test. An ast import graph over src/telperion (every import, lazy function-level ones
included) against the layer table of KERNEL_BRIDGE_ARCH v0.3:

    L4 clients (cli, mcp_server, tactic, missions, islands, scripts)
    L3 doors (prove, ...)          L2 kernel (telperion.kernel, from K-0b C8)
    L1 lean I/O (telperion.checks)  L0 trust (telperion.trust, stdlib only)
    side: certify / emit_* / routing

Imports point downward only. At K-0b C4 it enforces the edges C1-C3 made true:
- L0: telperion.trust imports nothing from telperion outside trust;
- L1: telperion.checks imports neither missions, islands nor closure_audit.
K-0b C11 (bb P-1) adds the L1/L2 boundary that C8 crossed with a lazy import inside a function (the walk already
saw it; no rule was looking for it):
- L1: telperion.checks imports nothing from L2 or above: kernel, the doors (prove, tactic) or the clients (cli,
  mcp_server);
- L2: telperion.kernel imports nothing from L3 or above: prove, tactic, cli, mcp_server, missions, islands,
  closure_audit.
K-1 K1-2 (sheet v0.3 Q-2) moves the audit's and the S3 probe's Lean sides down into checks/ (checks/audit.py,
checks/vacuity_sections.py); closure_audit and vacuity_probes re-export them. vacuity_probes (the battery glue) and
vacuity_battery sit beside closure_audit in L4-side analysis, so neither checks nor kernel may import them.
A remaining violation is listed in ALLOWLIST with the item that removes it; the list may only shrink (its length is
pinned), and a stale entry fails too."""
from __future__ import annotations

import ast
from pathlib import Path

import pytest

SRC = Path(__file__).resolve().parents[1] / "src" / "telperion"

#: (importing module, imported module, the item that removes the edge). bb N-3: the length is pinned below.
ALLOWLIST = (
    ("telperion.checks.kernel_policy", "telperion.missions",
     "K-0b C3's thin aliases for one release (O3-b); removed with the aliases"),
    ("telperion.checks.negation_probe", "telperion.missions",
     "negation_probe.qualify gets guard_anchors through missions.judge for the namespace resolver (_namespace_at), "
     "which is not part of the lexer K-0b C5 moved; removed when the resolver moves to trust (O2)"),
)
ALLOWLIST_LEN = 2


def module_name(f: Path, root: Path) -> str:
    parts = list(f.relative_to(root.parent).with_suffix("").parts)
    return ".".join(parts[:-1] if parts[-1] == "__init__" else parts)


def imports(f: Path, root: Path):
    """(imported telperion module, line) for every import in `f`, relative ones resolved."""
    mod = module_name(f, root)
    pkg = mod if f.name == "__init__.py" else mod.rsplit(".", 1)[0]
    for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
        if isinstance(node, ast.ImportFrom):
            if node.level:
                base = pkg.split(".")[: len(pkg.split(".")) - (node.level - 1)]
                full = ".".join(base + ([node.module] if node.module else []))
            else:
                full = node.module or ""
            if full.split(".")[0] == root.name:
                if node.module is None:
                    for a in node.names:
                        yield f"{full}.{a.name}", node.lineno
                else:
                    yield full, node.lineno
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] == root.name:
                    yield a.name, node.lineno


def _under(name: str, prefix: str) -> bool:
    return name == prefix or name.startswith(prefix + ".")


def violations(root: Path = SRC) -> set[tuple[str, str]]:
    """{(importing module, imported top target)} that break the enforced edges."""
    pkg = root.name
    out = set()
    for f in sorted(root.rglob("*.py")):
        mod = module_name(f, root)
        for target, _line in imports(f, root):
            if _under(mod, f"{pkg}.trust") and not _under(target, f"{pkg}.trust"):
                out.add((mod, target))
            for layer, banned in _BANNED.items():
                if _under(mod, f"{pkg}.{layer}"):
                    for b in banned:
                        if _under(target, f"{pkg}.{b}"):
                            out.add((mod, f"{pkg}.{b}"))
    return out


#: layer -> what it may not import (besides L0's rule above), at any depth, lazy imports included
_ABOVE_L2 = ("prove", "tactic", "cli", "mcp_server", "missions", "islands", "closure_audit", "vacuity_probes",
             "vacuity_battery")
#: Round One C-10 (bb Q-6): the dev loop, which the kernel layer may not import: verify, the modules that import it
#: directly (gap_fill, repair, simplify, negative_control, negative_control_harness), and cert_meta (its own copy).
_DEV_LOOP = ("verify", "gap_fill", "repair", "simplify", "negative_control", "negative_control_harness", "cert_meta")
_BANNED = {
    "checks": ("missions", "islands", "closure_audit", "kernel", "prove", "tactic", "cli", "mcp_server",
               "vacuity_probes", "vacuity_battery"),
    "kernel": _ABOVE_L2 + _DEV_LOOP,
    # R1C C-2c (bb's c2c-3): certificates.py, the certificate types and polya_certify, sits below certify and every
    # emit module, so it may import none of them, nor routing, the checks, the kernel or anything above L2.
    "certificates": _ABOVE_L2 + ("checks", "kernel", "certify", "routing"),
}


def test_layers_hold_except_the_allowlist():
    allowed = {(a, b) for a, b, _ in ALLOWLIST}
    got = violations()
    assert got - allowed == set(), f"new upward imports: {sorted(got - allowed)}"
    assert allowed - got == set(), f"stale allowlist entries (remove them): {sorted(allowed - got)}"


def test_allowlist_only_shrinks():
    assert len(ALLOWLIST) == ALLOWLIST_LEN
    assert all(owner for _, _, owner in ALLOWLIST)


def test_an_upward_import_is_caught(tmp_path):
    pkg = tmp_path / "telperion"
    (pkg / "trust").mkdir(parents=True)
    (pkg / "checks").mkdir()
    for d in (pkg, pkg / "trust", pkg / "checks"):
        (d / "__init__.py").write_text("")
    (pkg / "trust" / "bad.py").write_text("from ..checks import lean_text\n")
    (pkg / "checks" / "bad.py").write_text("def f():\n    from telperion.missions import judge\n")
    assert violations(pkg) == {("telperion.trust.bad", "telperion.checks"),
                               ("telperion.checks.bad", "telperion.missions")}


def test_a_lazy_upward_import_into_the_kernel_layer_is_caught(tmp_path):
    """bb P-1: the C8 shape, an L1 module importing L2 inside a function body, nested two levels deep."""
    pkg = tmp_path / "telperion"
    for d in (pkg, pkg / "checks", pkg / "kernel"):
        d.mkdir(parents=True, exist_ok=True)
        (d / "__init__.py").write_text("")
    (pkg / "checks" / "lazy.py").write_text("def f():\n    if True:\n        from ..kernel.build import x\n")
    (pkg / "kernel" / "up.py").write_text("class C:\n    def m(self):\n        import telperion.prove\n")
    (pkg / "kernel" / "down.py").write_text("def g():\n    from ..checks import lean_run\n")
    assert violations(pkg) == {("telperion.checks.lazy", "telperion.kernel"),
                               ("telperion.kernel.up", "telperion.prove")}


def test_the_vacuity_glue_stays_above_checks_and_kernel(tmp_path):
    """K-1 K1-2: a lazy import of vacuity_probes / vacuity_battery from checks or kernel is caught."""
    pkg = tmp_path / "telperion"
    for d in (pkg, pkg / "checks", pkg / "kernel"):
        d.mkdir(parents=True, exist_ok=True)
        (d / "__init__.py").write_text("")
    (pkg / "kernel" / "k.py").write_text("def f():\n    from ..vacuity_probes import s3_row\n")
    (pkg / "checks" / "c.py").write_text("def g():\n    import telperion.vacuity_battery\n")
    assert violations(pkg) == {("telperion.kernel.k", "telperion.vacuity_probes"),
                               ("telperion.checks.c", "telperion.vacuity_battery")}


def test_a_lazy_import_of_the_dev_loop_into_the_kernel_layer_is_caught(tmp_path):
    """Round One C-10 (bb Q-6): a lazy import of verify (relative), or of cert_meta (absolute), in a kernel module is
    caught; the same import in a module outside the kernel layer is not."""
    pkg = tmp_path / "telperion"
    for d in (pkg, pkg / "kernel"):
        d.mkdir(parents=True, exist_ok=True)
        (d / "__init__.py").write_text("")
    (pkg / "kernel" / "a.py").write_text("def f():\n    from ..verify import verify_lean\n")
    (pkg / "kernel" / "b.py").write_text("class C:\n    def m(self):\n        import telperion.cert_meta\n")
    (pkg / "door.py").write_text("def g():\n    from .verify import verify_lean\n")
    assert violations(pkg) == {("telperion.kernel.a", "telperion.verify"),
                               ("telperion.kernel.b", "telperion.cert_meta")}


# ---------------------------------------------------------------- K-2 K2-2: R2's import allowlist (K2_SHEET v0.3 §3)
#: kernel.render_ref may import ONLY these (the whole list), so R2 shares nothing with the emitters but the parser's
#: sympy object. The forbidden names are also checked by name, so a widened allowlist cannot let one in silently.
RENDER_REF_ALLOWED = {"sympy.core", "telperion.trust.names"}
RENDER_REF_FORBIDDEN = ("telperion.expr", "telperion.emit", "telperion.certify", "telperion.lean", "telperion.family",
                        "telperion.prove", "telperion.routing", "telperion.parsing")


def all_imports(f: Path, root: Path) -> set[str]:
    """Every module `f` imports, stdlib and third-party included, relative imports resolved to absolute names."""
    mod = module_name(f, root)
    pkg = mod if f.name == "__init__.py" else mod.rsplit(".", 1)[0]
    out = set()
    for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
        if isinstance(node, ast.ImportFrom):
            if node.level:
                base = pkg.split(".")[: len(pkg.split(".")) - (node.level - 1)]
                out.add(".".join(base + ([node.module] if node.module else [])))
            else:
                out.add(node.module or "")
        elif isinstance(node, ast.Import):
            out.update(a.name for a in node.names)
    return out


def render_ref_problems(root: Path = SRC) -> list[str]:
    got = all_imports(root / "kernel" / "render_ref.py", root)
    bad = sorted(m for m in got if m not in RENDER_REF_ALLOWED)
    bad += sorted(m for m in got for p in RENDER_REF_FORBIDDEN if m == p or m.startswith(p))
    return bad


def test_render_ref_imports_only_its_allowlist():
    assert render_ref_problems() == []
    assert all_imports(SRC / "kernel" / "render_ref.py", SRC) == RENDER_REF_ALLOWED


@pytest.mark.parametrize("line", ["from ..expr import x\n", "from ..emit_sos import SOSEmitter\n",
                                  "import sympy\n", "from sympy import Symbol\n", "import json\n",
                                  "def f():\n    from telperion.lean import LeanProfile\n",
                                  "from ..parsing import safe_parse_expr\n"])
def test_a_forbidden_render_ref_import_is_caught(tmp_path, line):
    pkg = tmp_path / "telperion"
    (pkg / "kernel").mkdir(parents=True)
    for d in (pkg, pkg / "kernel"):
        (d / "__init__.py").write_text("")
    (pkg / "kernel" / "render_ref.py").write_text("from sympy.core import Add\nfrom ..trust.names import check_name\n"
                                                  + line)
    assert render_ref_problems(pkg) != []
