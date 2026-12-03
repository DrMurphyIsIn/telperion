"""K-0b C3 (O3-b): parse_toolchain and below_floor live in trust/policy; the repo scan and judge_config_problems live in
missions/kernel_policy_scan.py; checks/kernel_policy.py keeps thin aliases for one release (no behaviour change; the CLI
`kernel-policy check` is unchanged and tested in tests/test_kernel_policy.py)."""
from __future__ import annotations

import ast
from pathlib import Path

import pytest

from telperion.checks import kernel_policy as kp
from telperion.missions import kernel_policy_scan as scan
from telperion.trust import policy as P

SCAN_NAMES = ("find_projects", "load_exceptions", "shrink_problems", "policy_problems", "judge_config_problems",
              "_projects", "_island_projects", "_tracked_paths", "_tracked_toolchain_paths", "_parse_exceptions_text")


def test_toolchain_functions_live_in_trust_policy():
    assert kp.parse_toolchain is P.parse_toolchain and kp.below_floor is P.below_floor
    assert kp.FLOOR is P.TOOLCHAIN_FLOOR
    assert P.parse_toolchain("leanprover/lean4:v4.34.0-rc2") < P.parse_toolchain(P.TOOLCHAIN_FLOOR)
    assert P.below_floor("leanprover/lean4:v4.32.0") and not P.below_floor("leanprover/lean4:v4.35.0")
    with pytest.raises(ValueError, match="cannot parse"):
        P.parse_toolchain("nightly")


@pytest.mark.parametrize("name", SCAN_NAMES)
def test_scan_names_are_aliases(name):
    assert getattr(kp, name) is getattr(scan, name)


def test_checks_kernel_policy_is_thin():
    src = Path(kp.__file__).read_text(encoding="utf-8")
    funcs = [n.name for n in ast.walk(ast.parse(src)) if isinstance(n, ast.FunctionDef)]
    assert funcs == ["__getattr__"], funcs


def test_unknown_alias_is_an_attribute_error():
    with pytest.raises(AttributeError):
        kp.no_such_name  # noqa: B018
