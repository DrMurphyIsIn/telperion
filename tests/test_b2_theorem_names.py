"""B-2 pass 2, bb's one row (REVIEW_B2_PASS2_STAGED_af80356f_bb.md d4d51ecc, section 1): every theorem name in the
committed islands/ and missions/ passes the widened name rule (trust.names.check_name with trust.lean_tokens' lists),
as C-P2-10 holds for the literal namespaces. check_name is also the rule for check-built's theorem names and the
probes' (cli.py, kernel/telescope.py, kernel/sections.py), so a committed name it refused would be refused there.

Where the names are read: every file under islands/ and missions/, by kind.
- island.toml: the `theorems` list, and the keys of [replay.probe_sha256] and [replay.checks];
- comparator.json: `theorem_names`; replay/fingerprint.json: the keys of `fingerprints`; replay/probe-*.json: `theorem`;
- every .lean file: each theorem or lemma declaration's name as written (trust.scan.declarations). The file's
  `theorem` and `lemma` tokens in code (trust.scan.blank_code) are counted against those declarations, so a
  declaration the scanner missed fails the row (fail closed);
- not read: .md (prose; missions/judge/README.md shows a template, `_root_.MissionJudge.<Slug>`, not a name), .xz
  (compressed replay logs), LICENSE and NOTICE. A file of any other kind fails the row until it is placed here.
A pinned row, not RED: it passed when written (at the merge of main 72a4f775 into telperion/b2-door-a). Its control
plants a listed token in a toy tree, at each kind of place, and the row's own reader and check refuse it."""
from __future__ import annotations

import json
import re
import tomllib
from pathlib import Path

import pytest

from telperion.trust.lean_tokens import COMMAND_KEYWORDS, COMMAND_PREFIXES, K1A_TOKENS
from telperion.trust.names import check_name
from telperion.trust.scan import blank_code, declarations

ROOT = Path(__file__).resolve().parents[1]
_WORD = re.compile(r"[\w'!?.]+")
_THEOREM_KINDS = ("theorem", "lemma")
NOT_READ_SUFFIXES = (".md", ".xz")
NOT_READ_NAMES = ("LICENSE", "NOTICE")


def _show(capsys, row, measured):
    with capsys.disabled():
        print(f"\nMEASURED {row}: {measured}")


def theorem_names(root: Path, read: list | None = None) -> dict:
    """{name: [the files it was read from]} for every theorem name under root/islands and root/missions; `read`, if
    given, receives every file read, a file with no theorem name included."""
    out: dict = {}

    def add(name, rel):
        out.setdefault(name, set()).add(rel)

    for d in ("islands", "missions"):
        for f in sorted((root / d).rglob("*")):
            if not f.is_file():
                continue
            rel = f.relative_to(root).as_posix()
            if f.suffix in NOT_READ_SUFFIXES or f.name in NOT_READ_NAMES:
                continue
            if read is not None:
                read.append(rel)
            if f.name == "island.toml":
                t = tomllib.loads(f.read_text(encoding="utf-8"))
                for n in t["theorems"]:
                    add(n, rel)
                for table in ("probe_sha256", "checks"):
                    for n in t.get("replay", {}).get(table, {}):
                        add(n, rel)
            elif f.name == "comparator.json":
                for n in json.loads(f.read_text(encoding="utf-8"))["theorem_names"]:
                    add(n, rel)
            elif f.name == "fingerprint.json":
                for n in json.loads(f.read_text(encoding="utf-8"))["fingerprints"]:
                    add(n, rel)
            elif f.name.startswith("probe") and f.suffix == ".json":
                add(json.loads(f.read_text(encoding="utf-8"))["theorem"], rel)
            elif f.suffix == ".lean":
                text = f.read_text(encoding="utf-8")
                thms = [x for x in declarations(text) if x.kind in _THEOREM_KINDS]
                n_tok = sum(1 for w in _WORD.findall(blank_code(text)) if w in _THEOREM_KINDS)
                if n_tok != len(thms):
                    raise AssertionError(f"{rel}: {n_tok} theorem or lemma tokens in code, {len(thms)} declarations")
                for x in thms:
                    add(x.name, rel)
            else:
                raise AssertionError(f"{rel}: a kind of file this row does not read; place it in theorem_names")
    return {n: sorted(w) for n, w in out.items()}


def _refused(names) -> list:
    out = []
    for n in sorted(names):
        try:
            check_name(n)
        except ValueError as exc:
            out.append((n, str(exc)))
    return out


def test_C_P2_11_committed_theorem_names_pass_the_wider_rule(capsys):
    read: list = []
    names = theorem_names(ROOT, read)
    files = sorted({w for ws in names.values() for w in ws})
    comps = sorted({c for n in names for c in n.split(".")})
    refused = _refused(names)
    _show(capsys, "C-P2-11 committed theorem names", {"names": len(names), "components": len(comps),
                                                       "files": len(files), "refused": refused})
    _show(capsys, "C-P2-11 the files that hold theorem names", files)
    _show(capsys, "C-P2-11 files read that hold no theorem name", sorted(set(read) - set(files)))
    # every .lean file under islands/ and missions/ was read; every island's island.toml and challenge.lean gave names
    lean = sorted(p.relative_to(ROOT).as_posix() for d in ("islands", "missions") for p in (ROOT / d).rglob("*.lean"))
    assert lean and set(lean) <= set(read), lean
    islands = sorted(p.name for p in (ROOT / "islands").iterdir() if p.is_dir())
    for i in islands:
        assert f"islands/{i}/island.toml" in files and f"islands/{i}/challenge.lean" in files, i
    assert names and refused == [], refused


# ---------------------------------------------------------------- the control: a planted listed token is refused
_TOY_TOML = 'name = "toy"\ntheorems = [\n  "Toy.Challenge.ok_name",\n]\n'
_TOY_COMPARATOR = {"theorem_names": ["Toy.Challenge.ok_name"]}
_TOY_LEAN = "namespace Toy.Challenge\n\ntheorem ok_name : True := trivial\n\nend Toy.Challenge\n"
_TOY_MISSION_LEAN = "namespace ToyMission\n\nend ToyMission\n"


def _toy(root: Path, plant: str | None, token: str) -> str | None:
    """A toy islands/ and missions/ tree; `plant` names the one place where a name holding `token` is written."""
    (root / "islands" / "toy" / "replay").mkdir(parents=True)
    (root / "missions" / "toy").mkdir(parents=True)
    toml, comp, lean, mlean = _TOY_TOML, dict(_TOY_COMPARATOR), _TOY_LEAN, _TOY_MISSION_LEAN
    planted = None
    if plant == "toml":
        planted = f"Toy.Challenge.{token}"
        toml = toml.replace('  "Toy.Challenge.ok_name",\n', f'  "Toy.Challenge.ok_name",\n  "{planted}",\n')
    elif plant == "comparator":
        planted = f"Toy.{token}.ok_name"
        comp = {"theorem_names": ["Toy.Challenge.ok_name", planted]}
    elif plant == "lean":
        planted = token
        lean = lean.replace("end Toy.Challenge\n", f"theorem {token} : True := trivial\n\nend Toy.Challenge\n")
    elif plant == "mission_lean":
        planted = token
        mlean = mlean.replace("end ToyMission\n", f"theorem {token} : True := trivial\n\nend ToyMission\n")
    elif plant == "probe":
        planted = f"Toy.Challenge.{token}"
        (root / "islands" / "toy" / "replay" / "probe-0.json").write_text(json.dumps({"theorem": planted}))
    (root / "islands" / "toy" / "island.toml").write_text(toml, encoding="utf-8")
    (root / "islands" / "toy" / "comparator.json").write_text(json.dumps(comp), encoding="utf-8")
    (root / "islands" / "toy" / "challenge.lean").write_text(lean, encoding="utf-8")
    (root / "missions" / "toy" / "M.lean").write_text(mlean, encoding="utf-8")
    return planted


#: one listed token per place, from each list: command keywords (meta, seal), K1-a tokens (native, polyrith), a prefix
PLANTS = [("toml", "meta"), ("comparator", "native"), ("lean", "register_x"), ("mission_lean", "polyrith"),
          ("probe", "seal")]


def test_C_P2_11c_the_toy_tree_unplanted_passes(tmp_path, capsys):
    _toy(tmp_path, None, "")
    names = theorem_names(tmp_path)
    _show(capsys, "C-P2-11c unplanted toy", {"names": sorted(names), "refused": _refused(names)})
    assert sorted(names) == ["Toy.Challenge.ok_name", "ok_name"] and _refused(names) == []


@pytest.mark.parametrize("plant,token", PLANTS, ids=[p for p, _ in PLANTS])
def test_C_P2_11c_a_planted_listed_token_is_refused(plant, token, tmp_path, capsys):
    assert token in COMMAND_KEYWORDS or token in K1A_TOKENS or token.startswith(COMMAND_PREFIXES), token
    planted = _toy(tmp_path, plant, token)
    refused = _refused(theorem_names(tmp_path))
    _show(capsys, f"C-P2-11c planted {plant}", refused)
    assert [n for n, _ in refused] == [planted] and "module check refuses" in refused[0][1], refused


def test_C_P2_11c_a_missed_declaration_fails_closed(tmp_path, monkeypatch):
    """The occurrence count: with a scanner that finds no declaration, a file with a `theorem` token fails the read."""
    _toy(tmp_path, None, "")
    monkeypatch.setitem(globals(), "declarations", lambda text: [])
    with pytest.raises(AssertionError, match="theorem or lemma tokens in code"):
        theorem_names(tmp_path)
