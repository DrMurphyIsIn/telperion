"""K-0b C4 (O3-c): the layer test. An ast import graph over src/telperion (every import, lazy function-level ones
included) against the layer table of KERNEL_BRIDGE_ARCH v0.3:

    L4 clients (cli, mcp_server, tactic, missions, islands, scripts)
    L3 doors (prove, ...)          L2 kernel (telperion.kernel, from K-0b C8)
    L1 lean I/O (telperion.checks)  L0 trust (telperion.trust, stdlib only)
    side: certify / emit_* / routing

Imports point downward only. At K-0b C4 it enforces the edges C1-C3 made true:
- L0: telperion.trust imports nothing from telperion outside trust;
- L1: telperion.checks imports neither missions, islands nor closure_audit.
A remaining violation is listed in ALLOWLIST with the item that removes it; the list may only shrink (its length is
pinned), and a stale entry fails too."""
from __future__ import annotations

import ast
from pathlib import Path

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
            if _under(mod, f"{pkg}.checks"):
                for banned in (f"{pkg}.missions", f"{pkg}.islands", f"{pkg}.closure_audit"):
                    if _under(target, banned):
                        out.add((mod, banned))
    return out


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
