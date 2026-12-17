"""The development repository's name stays only where it is kept on purpose (PUBTEXT note v0.3; bb's reviews of v0.2
and v0.3, t-1 to t-5; the user's words v0.44 entries 74 to 76 and v0.45 entry 77).

The user chose "prose only": neutral wording in comments, docstrings, docs and test names; the README's provenance
sections, the licence grant, past changelog entries and the links in docs/ stay. This row holds the cleaned tree
WITHOUT the word and without the private terms file:
- it holds WORD_SHA256, the sha256 of the four lowercase letters, never the letters;
- for every tracked text file it counts each word start (a run of ASCII letters with no ASCII letter before it)
  whose first four letters, lowercased, hash to WORD_SHA256: the same rule as
  `git grep -i -P '(?<![A-Za-z])<the four letters>'`;
- the count is EXACT both ways: every file in ALLOWED holds exactly its number (a kept mention that disappears fails
  as stale), and every other file holds none (a new mention fails, by path and line; the line is never printed).

It checks itself: the kept files' non-zero counts pass only if the hash is right; a wrong constant reads 0 everywhere.

Its limits: the word at a word start, ASCII case-insensitive; a spelling with a letter before it, or split by markup,
is not seen; a binary file (a NUL in its first 8000 bytes) is not read, except .xz and .gz files, which are
decompressed and read; a real English word that starts with the same four letters would be counted and then named.

It NEEDS A GIT CHECKOUT: the tracked files come from one git child, `git ls-files -z`, whose environment is the
parent's (tests/child_env.py, C-5b). Outside a checkout the row FAILS with that sentence; it never skips.

ALLOWED is the table at this train's COMMIT 1. Two later changes edit it, each named in its own message:
- commit 2 of this train (the five test names, their line-mates and the step rename) takes test_missions_layout.py and
  test_paths.py off it;
- the fallback item (branch telperion/r1c-ghrepo, 93b6aed0) removes cli.py's last mention: whichever of the two
  trains lands second removes the cli.py entry.
"""
from __future__ import annotations

import gzip
import hashlib
import lzma
import re
import subprocess
from pathlib import Path

import pytest

from child_env import child_env  # noqa: E402  (tests/child_env.py, Round One C-5b)

ROOT = Path(__file__).resolve().parents[1]
WORD_SHA256 = "5696d539b4ffc960aacbcc0c6982392085d0a1411bc7b8eabc956d393a27c62e"
NEEDS_CHECKOUT = "this row needs a git checkout: it reads the tracked files with `git ls-files`"
WORD_START = re.compile(r"(?<![A-Za-z])[A-Za-z]{4}")

#: path -> (occurrences, the reason it is kept). The table at this train's commit 1 (see the module docstring).
ALLOWED = {
    "CHANGELOG.md": (22, "past changelog entries stay as written (user, entry 74; bb Q-2)"),
    "README.md": (8, "the three provenance sections stay (user, entry 74; bb Q-1)"),
    "LICENSING.md": (3, "the licence grant stays (user, entry 75)"),
    "docs/NEW_EMITTERS_SUMMARY.md": (15, "the design-doc links stay; only the prose around them changes (entry 77)"),
    "docs/COMPARATOR.md": (2, "two links stay unchanged (entry 77)"),
    "islands/riemann-jensen/island.toml": (1, "a registered island's data is not edited (bb Q-5)"),
    "islands/riemann-jensen/REPLAY.md": (1, "that island's generated record (bb Q-5)"),
    "missions/judge/README.md": (2, "two Lean module names, identifiers in another repository (bb Q-4)"),
    "scripts/judge_materialize.sh": (1, "the same module name (bb Q-4)"),
    "src/telperion/missions/judge.py": (1, "an emitted header: committed judge bundles are compared with it byte "
                                           "for byte (bb, review of v0.3)"),
    "src/telperion/cli.py": (1, "the fixed fallback, removed by its own item (telperion/r1c-ghrepo 93b6aed0)"),
    "tests/test_missions_layout.py": (22, "the five test names and their line-mates: commit 2 of this train"),
    "tests/test_paths.py": (13, "the five test names and their line-mates: commit 2 of this train"),
}

_HIT_CACHE: dict[str, bool] = {}


def _is_word(four: str, word_sha: str) -> bool:
    key = f"{word_sha}:{four.lower()}"
    if key not in _HIT_CACHE:
        _HIT_CACHE[key] = hashlib.sha256(four.lower().encode()).hexdigest() == word_sha
    return _HIT_CACHE[key]


def mentions(text: str, word_sha: str = WORD_SHA256) -> list[int]:
    """1-based line numbers of every word-start mention (one entry per mention)."""
    out = []
    for m in WORD_START.finditer(text):
        if _is_word(m.group(0), word_sha):
            out.append(text.count("\n", 0, m.start()) + 1)
    return out


def text_of(rel: str, data: bytes) -> str | None:
    """The text a file is read as: .xz/.gz decompressed; None for any other binary."""
    if rel.endswith(".xz"):
        data = lzma.decompress(data)
    elif rel.endswith(".gz"):
        data = gzip.decompress(data)
    elif b"\0" in data[:8000]:
        return None
    return data.decode("utf-8", errors="replace")


def tracked_files(root: Path = ROOT) -> list[str]:
    """The tracked paths, from one git child that inherits the parent's environment (C-5b)."""
    try:
        r = subprocess.run(["git", "ls-files", "-z"], cwd=root, env=child_env(), capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise AssertionError(f"{NEEDS_CHECKOUT} ({type(exc).__name__})") from None
    if r.returncode != 0:
        raise AssertionError(NEEDS_CHECKOUT)
    return [p for p in r.stdout.decode("utf-8", errors="replace").split("\0") if p]


def count_tree(files: dict[str, bytes], word_sha: str = WORD_SHA256) -> dict[str, list[int]]:
    """path -> the line numbers of its mentions, for every file that has one."""
    out = {}
    for rel, data in files.items():
        text = text_of(rel, data)
        if text is None:
            continue
        hits = mentions(text, word_sha)
        if hits:
            out[rel] = hits
    return out


def problems(counts: dict[str, list[int]], allowed=ALLOWED) -> list[str]:
    """Every difference from the table, by path and line; never the line's text."""
    out = []
    for rel, hits in sorted(counts.items()):
        if rel not in allowed:
            out.append(f"{rel}: {len(hits)} mention(s) at line(s) {sorted(set(hits))}, not on the kept list")
    for rel, (n, _why) in sorted(allowed.items()):
        got = len(counts.get(rel, []))
        if got != n:
            out.append(f"{rel}: {got} mention(s), {n} kept")
    return out


_TREE: dict[str, bytes] | None = None


def _tree() -> dict[str, bytes]:
    global _TREE
    if _TREE is None:
        _TREE = {rel: (ROOT / rel).read_bytes() for rel in tracked_files() if (ROOT / rel).is_file()}
    return _TREE


# ---------------------------------------------------------------- the tree
def test_W1_no_mention_outside_the_kept_files():
    counts = count_tree(_tree())
    extra = [p for p in problems(counts) if "not on the kept list" in p]
    assert extra == [], f"{len(extra)} file(s) mention the word outside the kept list:\n" + "\n".join(extra)


@pytest.mark.parametrize("rel", sorted(ALLOWED))
def test_W2_each_kept_file_holds_exactly_its_count(rel):
    got = len(count_tree({rel: _tree()[rel]}).get(rel, [])) if rel in _tree() else None
    assert got == ALLOWED[rel][0], f"{rel}: {got} mention(s), {ALLOWED[rel][0]} kept ({ALLOWED[rel][1]})"


def test_W3_the_hash_finds_the_kept_mentions():
    """The self-check: LICENSING.md's three kept mentions are found, so WORD_SHA256 is the word's."""
    assert len(count_tree({"LICENSING.md": _tree()["LICENSING.md"]}).get("LICENSING.md", [])) == 3


def test_W4_every_kept_entry_has_a_reason_and_no_reason_holds_the_word():
    for rel, (n, why) in ALLOWED.items():
        assert n > 0 and why.strip(), rel
        assert mentions(why) == [], rel


# ---------------------------------------------------------------- the counter, on a made-up word
FAKE = "zqxj"
FAKE_SHA = hashlib.sha256(FAKE.encode()).hexdigest()


@pytest.mark.parametrize("text,lines", [
    ("zqxj", [1]), ("ZQXJ here", [1]), ("x\n a zqxjing", [2]), ("_zqxj-style", [1]), ("(zqxj)", [1]),
    ("azqxj", []), ("Bzqxj", []), ("zqx j", []), ("zqxj zqxj\nzqxj", [1, 1, 2]),
], ids=["bare", "upper", "word-start of a longer word", "after an underscore", "in brackets",
        "a letter before", "a capital before", "split", "three"])
def test_W5_the_word_start_rule(text, lines):
    assert mentions(text, FAKE_SHA) == lines


def test_W6_compressed_files_are_read_and_binaries_are_not():
    files = {"a.log.xz": lzma.compress(b"one zqxj\n"), "b.txt.gz": gzip.compress(b"zqxj\n"),
             "c.bin": b"\0zqxj", "d.txt": b"zqxj"}
    assert count_tree(files, FAKE_SHA) == {"a.log.xz": [1], "b.txt.gz": [1], "d.txt": [1]}


def test_W7_outside_a_checkout_it_fails_with_the_sentence(tmp_path):
    with pytest.raises(AssertionError, match="needs a git checkout"):
        tracked_files(tmp_path)


# ---------------------------------------------------------------- plants, in memory (the word is copied, never typed)
def _kept_word() -> bytes:
    """The four letters as they stand in LICENSING.md at its first mention: copied by position, never typed."""
    data = _tree()["LICENSING.md"]
    text = data.decode("utf-8")
    m = next(m for m in WORD_START.finditer(text) if _is_word(m.group(0), WORD_SHA256))
    return m.group(0).encode()


def test_PL1_a_new_mention_in_a_clean_file_is_reported():
    planted = dict(_tree())
    planted["src/telperion/__init__.py"] = planted["src/telperion/__init__.py"] + b"\n# " + _kept_word() + b"\n"
    reported = problems(count_tree(planted))
    assert any(p.startswith("src/telperion/__init__.py:") and "not on the kept list" in p for p in reported)


def test_PL2_a_kept_mention_that_disappears_is_reported():
    planted = dict(_tree())
    text = planted["LICENSING.md"].decode("utf-8")
    m = next(m for m in WORD_START.finditer(text) if _is_word(m.group(0), WORD_SHA256))
    planted["LICENSING.md"] = (text[:m.start()] + "XXXX" + text[m.end():]).encode()
    assert "LICENSING.md: 2 mention(s), 3 kept" in problems(count_tree(planted))


def test_PL3_a_wrong_hash_reads_zero_in_every_kept_file():
    wrong = ("0" if WORD_SHA256[0] != "0" else "1") + WORD_SHA256[1:]
    reported = problems(count_tree(_tree(), wrong))
    assert all(any(p.startswith(f"{rel}: 0 mention(s)") for p in reported) for rel in ALLOWED)
