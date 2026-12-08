"""T-8 (PRIVACY_CLEANUP_NOTE v0.4, rule (b); bb q-7): no tracked text file names a private home path.

Every home-relative or home-absolute path in the tracked tree must name one of a few public, generic places: the Lean
toolchain's (.elan), Telperion's own state (.telperion) and tools directories, the prove2me workspace, a comparator
clone an example tells the reader to make, and the placeholders the tests use. Anything else (an account name, a
local folder, a lock script's place) fails. The rule lists only what is allowed, so it names nothing private, and it
runs in every CI job. A failure prints file:line only, never the text.

Its limit: it reads home paths written out in TEXT. A path built in code (`Path.home() / "x"`, `os.path.expanduser("~")`
joined with a name, pieces put together at run time) is not seen by it; review and the pre-push scan cover those.
"""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
HOME_ALLOW = {".elan", ".telperion", "telperion-tools", "prove2me_workspace", "comparator", "w.py", ""}
USERS_ALLOW = {"", "..."}
SCRATCH_ALLOW = {"user-proj"}
RULES = (
    (re.compile(r"(?:~|\$HOME|\$\{HOME\})/([A-Za-z0-9._-]*)"), HOME_ALLOW),
    (re.compile(r"/(?:Users|home)/([A-Za-z0-9._-]*)"), USERS_ALLOW),
    (re.compile(r"/claude-\d+/-(?:Users|home)-([A-Za-z0-9._-]*)"), SCRATCH_ALLOW),
)


def _tracked() -> list[str]:
    r = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z"], capture_output=True)
    if r.returncode != 0:
        pytest.skip("not a git checkout")
    return [p for p in r.stdout.decode("utf-8", "surrogateescape").split("\0") if p]


def private_home_paths(text: str) -> list[int]:
    """1-based line numbers holding a home path whose name is not allowed."""
    out = []
    for n, line in enumerate(text.split("\n"), 1):
        if any(m.group(1) not in allow for rx, allow in RULES for m in rx.finditer(line)):
            out.append(n)
    return out


def test_T8_rule_catches_a_private_folder_and_allows_the_public_ones():
    t = "~" + "/"                          # built at run time, so this file holds no example of what it refuses
    assert private_home_paths(f"see {t}somefolder/x") == [1]
    assert private_home_paths("cd /" + "home/someone/repo") == [1]
    assert private_home_paths("/tmp/claude-0/-" + "Users-someone-repo/abc/scratchpad") == [1]
    assert private_home_paths("~/.elan/bin, ~/telperion-tools/x, $HOME/.telperion, /Users/.../.elan, ~/") == []


def test_T8_no_private_home_paths_in_tracked_files():
    bad = []
    for rel in _tracked():
        f = ROOT / rel
        if not f.is_file():
            continue
        data = f.read_bytes()
        if b"\0" in data[:8000]:
            continue
        bad += [f"{rel}:{n}" for n in private_home_paths(data.decode("utf-8", "replace"))]
    assert bad == [], f"{len(bad)} line(s) with a private home path: {bad[:60]}"
