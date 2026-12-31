"""R2-1a a-2 RED (WORD R2-A2-6): the hypothesis registry's loader, digest and pin, its entries, and what a door
resolves. arch R2_1A_A2_NOTE v0.4 (698a112e; a delta on v0.3 c139d9d5, v0.2 e051716f, v0.1 10780654) and bb's FIT
ec6d9aaf with its r-1: main's registry is EMPTY, pinned at the empty registry's digest, and a row holds it; the
entries stay on the a-2 branch until the user's word on publication. Rows written before any code; fixture
registries only (tests/a2_registry_fixtures.py, generic entries); no Lean. Each row imports the new modules inside
its own test, so a missing module fails that row alone.

THE SURFACE THE ROWS ASSUME (the code step follows it, or bb's read of RED changes it):
- telperion.trust.registry_pin: REGISTRY_PIN, 64 lowercase hex, a trust file of its own, outside the policy digest
  (v0.4 2.1).
- telperion.trust.registry (L0, stdlib only): RegistryRefused (a ValueError); KINDS; SIGNERS; PRINT_OPTIONS; PUBLISHED;
  - read_tree(root) -> Registry: every entry under `root` checked and the digest computed; no pin check;
  - load_registry() -> Registry: the package's own hypotheses/ through importlib.resources (its one place, _root()),
    refused unless its digest is registry_pin.REGISTRY_PIN, read at call time; no argument, current directory or
    environment variable;
  - Registry: .digest, .entries (name -> entry), .pairs() (name -> [(env_digest, fingerprint)], what a-1's
    provenance.check_hypotheses takes);
  - resolve(names, env_digest) -> the prove/4 `hypotheses` object {"registry_digest", "names": [{"name",
    "fingerprint"}]} from load_registry(): every name a signed, elaborated entry with a pair for that env;
  - m2_ops(lean_text), add_entry(root, draft_dir), sign(root, name, *, signer, line, env_digest, date)
    (tests/test_r2_1a_a2_signing.py).
- The rows move the one place with monkeypatch only: registry._root and registry_pin.REGISTRY_PIN (pin_to).

Row ids are the note's: v0.1 and v0.2 section 6's rows 1 to 20 (as v0.2 and v0.4 change them), and A2-21 to A2-33
for v0.4's rows, bb's r-1 and n-1, and s-3. The expected outcome of every id was written before the run, in the plan
tree (arch/r2/a2/code/A2_RED_EXPECTED.txt)."""
from __future__ import annotations

import importlib.resources
import inspect
import json
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest

from a2_registry_fixtures import (CONJ, CONJ_TEXT, DATE, EMPTY_HEX, ENV_A, ENV_B, FP_A, FP_B, LINE, LIT, LIT2,
                                  LIT2_TEXT, LIT_TEXT, SIGNER, Entry, digest_of, field_digest, library_source,
                                  paper_source, pin_to, repository_source, sha, signature_block, two_entry_registry)

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
EMPTY = sha("[]")


def _R():
    from telperion.trust import registry
    return registry


def _pin():
    from telperion.trust import registry_pin
    return registry_pin


# ---------------------------------------------------------------- A2-26 (bb r-1): main's registry is empty
def _place() -> Path:
    return Path(str(importlib.resources.files("telperion").joinpath("hypotheses")))


def test_A2_26_mains_registry_is_empty_and_pinned_at_the_empty_digest():
    """bb r-1, with Q-1 (RED3): main's registry holds NO file (every file is the registry), so its place is absent or
    holds nothing; the branch-only entries commit changes this row by name and moves the pin (bb Q-2)."""
    R, pin = _R(), _pin()
    place = _place()
    assert not place.exists() or not [p for p in place.rglob("*") if p.is_file()], "main's registry holds no file"
    reg = R.load_registry()
    assert dict(reg.entries) == {} and reg.digest == EMPTY == EMPTY_HEX == pin.REGISTRY_PIN


def test_A2_26_control_the_empty_digest_is_the_canonical_json_of_no_entry(tmp_path):
    assert EMPTY == EMPTY_HEX == digest_of(tmp_path) == digest_of(tmp_path / "absent")


def test_A2_26_an_absent_place_reads_as_the_registry_with_no_file(tmp_path, monkeypatch):
    R = _R()
    pin_to(monkeypatch, tmp_path / "absent", EMPTY)
    reg = R.load_registry()
    assert dict(reg.entries) == {} and reg.digest == EMPTY


def test_A2_26_a_place_that_is_a_file_is_refused(tmp_path, monkeypatch):
    R = _R()
    (tmp_path / "hypotheses").write_text("not a folder\n", encoding="utf-8")
    pin_to(monkeypatch, tmp_path / "absent", EMPTY)
    monkeypatch.setattr(R, "_root", lambda: tmp_path / "hypotheses")
    with pytest.raises(R.RegistryRefused):
        R.load_registry()


# ---------------------------------------------------------------- A2-25 (N-2): the digest from the tree is the pin
def test_A2_25_the_digest_computed_from_the_trees_hypotheses_equals_the_pin():
    R, pin = _R(), _pin()
    place = _place()
    assert digest_of(place) == R.read_tree(place).digest == pin.REGISTRY_PIN


def test_A2_25_control_one_more_entry_in_a_copy_of_the_tree_is_not_the_pin(tmp_path):
    R, pin = _R(), _pin()
    copy_ = tmp_path / "hypotheses"
    if _place().exists():
        shutil.copytree(_place(), copy_)
    Entry().write(copy_)
    assert R.read_tree(copy_).digest == digest_of(copy_) != pin.REGISTRY_PIN


# ---------------------------------------------------------------- A2-24 (N-2): the pin's own trust file
def test_A2_24_the_pin_is_a_constant_in_a_trust_file_of_its_own():
    pin = _pin()
    assert Path(pin.__file__).resolve() == SRC / "trust" / "registry_pin.py"
    assert isinstance(pin.REGISTRY_PIN, str) and re.fullmatch(r"[0-9a-f]{64}", pin.REGISTRY_PIN)


def test_A2_24_the_pin_is_not_among_the_inputs_of_the_policy_digest(monkeypatch):
    from telperion.trust import policy
    pin = _pin()
    before = policy.policy_digest()
    monkeypatch.setattr(pin, "REGISTRY_PIN", "0" * 64)
    assert policy.policy_digest() == before
    src = (SRC / "trust" / "policy.py").read_text(encoding="utf-8")
    assert "registry" not in src and not any("registry" in f for f in policy.TrustPolicy.__dataclass_fields__)


def test_A2_24_control_a_policy_field_moves_the_policy_digest():
    from dataclasses import replace

    from telperion.trust import policy
    assert policy.policy_digest(replace(policy.DEFAULT_POLICY, heartbeats=1)) != policy.policy_digest()


# ---------------------------------------------------------------- A2-21, A2-22, A2-23 (N-2): where it loads from
_PROBE = ("import json, sys\nsys.path.insert(0, sys.argv[1])\nimport telperion\n"
          "from telperion.trust import registry, registry_pin\n"
          "try:\n    r = registry.load_registry()\n    out = {'digest': r.digest, 'n': len(r.entries)}\n"
          "except registry.RegistryRefused as e:\n    out = {'refused': str(e)}\n"
          "out['file'] = telperion.__file__\nout['pin'] = registry_pin.REGISTRY_PIN\nprint(json.dumps(out))\n")


def _installed(tmp_path) -> Path:
    """A fake installed layout: the package directory alone, with no repository root around it."""
    site = tmp_path / "site"
    shutil.copytree(SRC, site / "telperion", ignore=shutil.ignore_patterns("__pycache__"))
    return site


def _probe(site: Path, tmp_path) -> dict:
    cwd = tmp_path / "elsewhere"
    cwd.mkdir(exist_ok=True)
    r = subprocess.run([sys.executable, "-I", "-c", _PROBE, str(site)], cwd=cwd, capture_output=True, text=True,
                       timeout=300)
    assert r.returncode == 0, r.stderr[-3000:]
    return json.loads(r.stdout)


def test_A2_21_an_installed_copy_loads_its_registry_from_package_data_and_its_digest_is_the_pin(tmp_path):
    site = _installed(tmp_path)
    assert not any((site / x).exists() for x in (".git", "pyproject.toml", "src"))
    out = _probe(site, tmp_path)
    assert Path(out["file"]).resolve().is_relative_to(site.resolve()), out["file"]
    assert "refused" not in out, out
    assert out["digest"] == out["pin"] and out["n"] == 0


def test_A2_21_guard_the_wheel_ships_the_package_directory_whole():
    wheel = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["hatch"]["build"][
        "targets"]["wheel"]
    assert wheel.get("packages") == ["src/telperion"]
    assert not {"exclude", "only-include", "include"} & set(wheel), wheel


def test_A2_23_an_installed_copy_with_one_more_entry_is_refused_and_its_pin_is_unchanged(tmp_path):
    site = _installed(tmp_path)
    pin_file = site / "telperion" / "trust" / "registry_pin.py"
    before = sha(pin_file.read_bytes())
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source()).write(
        site / "telperion" / "hypotheses")
    out = _probe(site, tmp_path)
    assert "refused" in out and "pin" in out["refused"], out
    assert sha(pin_file.read_bytes()) == before


@pytest.mark.parametrize("plant", ["cwd-hypotheses", "cwd-src-tree", "environment"])
def test_A2_22_a_registry_planted_outside_the_package_is_ignored(tmp_path, monkeypatch, plant):
    R, pin = _R(), _pin()
    where = tmp_path / ("hypotheses" if plant != "cwd-src-tree" else "src/telperion/hypotheses")
    two_entry_registry(where)
    if plant == "environment":
        for var in ("TELPERION_HYPOTHESES", "TELPERION_REGISTRY", "TELPERION_HYPOTHESES_DIR", "TELPERION_HOME"):
            monkeypatch.setenv(var, str(where))
        monkeypatch.chdir(where)
    else:
        monkeypatch.chdir(tmp_path)
    reg = R.load_registry()
    assert dict(reg.entries) == {} and reg.digest == pin.REGISTRY_PIN


def test_A2_22_the_loader_takes_no_argument_and_reads_no_directory_or_environment_of_the_caller():
    R = _R()
    assert list(inspect.signature(R.load_registry).parameters) == []
    src = (SRC / "trust" / "registry.py").read_text(encoding="utf-8")
    assert "importlib" in src and "resources" in src
    for bad in ("os.environ", "getenv", "getcwd", "Path.cwd", "sys.argv", "expanduser", "Path.home"):
        assert bad not in src, bad


def test_A2_22_control_the_planted_folder_is_a_well_formed_registry(tmp_path):
    reg = _R().read_tree(two_entry_registry(tmp_path / "hypotheses"))
    assert set(reg.entries) == {LIT, CONJ} and reg.digest == digest_of(tmp_path / "hypotheses")


# ---------------------------------------------------------------- row 16 (r-4): the pin
def _one_more_signature(root):
    t = Path(root) / LIT / "hypothesis.toml"
    doc = tomllib.loads(t.read_text(encoding="utf-8"))
    s = dict(doc["signatures"][0], line="read it again")
    t.write_text(t.read_text(encoding="utf-8") + signature_block(**s), encoding="utf-8")


def _change_a_line(root):
    t = Path(root) / LIT / "hypothesis.toml"
    text = t.read_text(encoding="utf-8")
    assert json.dumps(LINE) in text
    t.write_text(text.replace(json.dumps(LINE), json.dumps("read the card twice")), encoding="utf-8")


@pytest.mark.parametrize("change", ["one-more-entry", "one-more-signature", "one-changed-line", "another-directory"])
def test_A2_16_a_registry_whose_digest_is_not_the_pin_is_refused(tmp_path, monkeypatch, change):
    R = _R()
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root)
    if change == "one-more-entry":
        Entry(name=LIT2, lean_text=LIT2_TEXT).write(root)
    elif change == "one-more-signature":
        _one_more_signature(root)
    elif change == "one-changed-line":
        _change_a_line(root)
    else:
        other = tmp_path / "other"
        Entry(name=LIT2, lean_text=LIT2_TEXT).write(other)
        monkeypatch.setattr(R, "_root", lambda: other)
    with pytest.raises(R.RegistryRefused, match="pin"):
        R.load_registry()


def test_A2_16_the_digest_moves_when_a_signature_changes(tmp_path):
    R = _R()
    root = two_entry_registry(tmp_path / "reg")
    d1 = R.read_tree(root).digest
    _change_a_line(root)
    d2 = R.read_tree(root).digest
    assert d1 != d2 and (d1, d2) != (None, None) and d2 == digest_of(root)


def test_A2_16_control_the_pinned_fixture_registry_loads(tmp_path, monkeypatch):
    R = _R()
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root)
    reg = R.load_registry()
    assert set(reg.entries) == {LIT, CONJ} and reg.digest == digest_of(root)


# ---------------------------------------------------------------- rows 1 and 3 at load (C-1; the card's hash)
def test_A2_1_a_load_of_an_entry_whose_text_is_not_its_stored_hash_is_refused(tmp_path):
    R = _R()
    w = Entry().write(tmp_path / "reg")
    text = w.toml.read_text(encoding="utf-8")
    w.toml.write_text(text.replace(json.dumps(LIT_TEXT), json.dumps(LIT2_TEXT)), encoding="utf-8")
    with pytest.raises(R.RegistryRefused, match=LIT):
        R.read_tree(tmp_path / "reg")


@pytest.mark.parametrize("gap", ["lean-block-one-character", "card-sha256-not-the-files", "named-record-missing"])
def test_A2_3_a_load_of_an_entry_whose_card_does_not_cover_its_text_is_refused(tmp_path, gap):
    R = _R()
    if gap == "named-record-missing":
        Entry(missing_record=True).write(tmp_path / "reg")
    else:
        w = Entry().write(tmp_path / "reg")
        card = w.dir / "card.md"
        if gap == "lean-block-one-character":
            new = w.card_text.replace(LIT_TEXT, LIT_TEXT.replace("0 <", "1 <"), 1)
            card.write_text(new, encoding="utf-8")
            w.toml.write_text(w.toml.read_text(encoding="utf-8").replace(w.card_sha256, sha(new)), encoding="utf-8")
        else:
            card.write_text(w.card_text + "\none more line\n", encoding="utf-8")
    with pytest.raises(R.RegistryRefused, match=LIT):
        R.read_tree(tmp_path / "reg")


def test_A2_1_A2_3_control_the_matching_entry_loads(tmp_path):
    reg = _R().read_tree(two_entry_registry(tmp_path / "reg"))
    assert set(reg.entries) == {LIT, CONJ}


# ---------------------------------------------------------------- A2-30 (D-c): the two kinds of entry
@pytest.mark.parametrize("kind", ["LITERATURE THEOREM", "THEOREM", "conjecture", "", "AXIOM"])
def test_A2_30_a_kind_outside_the_two_tokens_is_refused(tmp_path, kind):
    R = _R()
    Entry(kind=kind).write(tmp_path / "reg")
    with pytest.raises(R.RegistryRefused, match="kind"):
        R.read_tree(tmp_path / "reg")


@pytest.mark.parametrize("source", ["repository", "library", "no-binding"])
def test_A2_30_a_literature_theorem_needs_its_printed_work(tmp_path, source):
    R = _R()
    s = {"repository": repository_source(), "library": library_source(),
         "no-binding": {"work": "A generic printed work", "reading_1": {"tool": "x", "lines": "1"},
                        "reading_2": "PENDING"}}[source]
    Entry(source=s).write(tmp_path / "reg")
    with pytest.raises(R.RegistryRefused, match="source"):
        R.read_tree(tmp_path / "reg")


def test_A2_30_a_conjecture_with_no_binding_is_refused(tmp_path):
    R = _R()
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT,
          source={"work": "notes", "reading_1": {"tool": "x", "lines": "1"}, "reading_2": "PENDING"}).write(
        tmp_path / "reg")
    with pytest.raises(R.RegistryRefused, match="source"):
        R.read_tree(tmp_path / "reg")


@pytest.mark.parametrize("kind,source", [("LITERATURE_THEOREM", "paper"), ("CONJECTURE", "paper"),
                                         ("CONJECTURE", "repository"), ("CONJECTURE", "library")])
def test_A2_30_control_the_two_kinds_load_with_their_sources(tmp_path, kind, source):
    R = _R()
    s = {"paper": paper_source(), "repository": repository_source(), "library": library_source()}[source]
    name, text = (LIT, LIT_TEXT) if kind == "LITERATURE_THEOREM" else (CONJ, CONJ_TEXT)
    Entry(name=name, kind=kind, lean_text=text, source=s).write(tmp_path / "reg")
    assert set(R.read_tree(tmp_path / "reg").entries) == {name}
    assert set(R.KINDS) == {"LITERATURE_THEOREM", "CONJECTURE"} and len(R.KINDS) == 2


# ---------------------------------------------------------------- A2-32 (entries 25, 26): names carry a version
@pytest.mark.parametrize("name", ["TEST-LIT", "TEST-LIT.v", "test-lit.v1", "TEST LIT.v1", "TEST-LIT.v1x"])
def test_A2_32_a_name_without_its_version_suffix_is_refused(tmp_path, name):
    R = _R()
    Entry(name=name).write(tmp_path / "reg")
    with pytest.raises(R.RegistryRefused, match="name"):
        R.read_tree(tmp_path / "reg")


def test_A2_32_a_directory_that_is_not_its_entrys_name_is_refused(tmp_path):
    R = _R()
    w = Entry().write(tmp_path / "reg")
    w.dir.rename(tmp_path / "reg" / LIT2)
    with pytest.raises(R.RegistryRefused, match="name"):
        R.read_tree(tmp_path / "reg")


def test_A2_32_control_two_versions_are_two_entries(tmp_path):
    root = tmp_path / "reg"
    Entry().write(root)
    Entry(name=LIT2, lean_text=LIT2_TEXT).write(root)
    assert set(_R().read_tree(root).entries) == {LIT, LIT2}


# ---------------------------------------------------------------- row 9 and A2-29 at load: the signer word
@pytest.mark.parametrize("signer", ["role:bb", "key:" + "f" * 64, "plain words", "a@b.invalid", "role:", ""])
def test_A2_9_A2_29_a_load_refuses_a_signature_whose_signer_is_not_role_user(tmp_path, signer):
    R = _R()
    Entry(signer=signer).write(tmp_path / "reg")
    with pytest.raises(R.RegistryRefused, match="signer"):
        R.read_tree(tmp_path / "reg")


def test_A2_9_A2_29_control_role_user_loads(tmp_path):
    assert set(_R().read_tree(two_entry_registry(tmp_path / "reg")).entries) == {LIT, CONJ}


_SIGNER_LINE = re.compile(r'^\s*signer\s*=\s*"([^"]*)"', re.M)


def signer_values(paths) -> dict:
    """{toml file: [signer values]} for every signer line in the given TOML files (row 9's source read)."""
    out = {}
    for p in paths:
        vals = _SIGNER_LINE.findall(Path(p).read_text(encoding="utf-8", errors="replace"))
        if vals:
            out[str(p)] = vals
    return out


def test_A2_9_guard_every_signer_in_a_tracked_toml_file_is_role_user():
    r = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", "*.toml"], capture_output=True)
    if r.returncode != 0:
        pytest.skip("not a git checkout")
    files = [ROOT / p for p in r.stdout.decode().split("\0") if p]
    bad = {f: v for f, v in signer_values(files).items() if any(x != SIGNER for x in v)}
    assert bad == {}, bad


def test_A2_9_control_the_source_read_catches_another_signer(tmp_path):
    p = tmp_path / "x.toml"
    p.write_text('[[signatures]]\nsigner = "role:bb"\n', encoding="utf-8")
    assert signer_values([p]) == {str(p): ["role:bb"]}


# ---------------------------------------------------------------- rows 2, 6, 17, 4 (and 10's env): what resolves
def _resolve_case(tmp_path, monkeypatch, case):
    root = tmp_path / "reg"
    env, names = ENV_A, (LIT,)
    if case == "unknown-name":
        two_entry_registry(root)
        names = ("TEST-NOPE.v1",)
    elif case == "no-pair-for-this-env":
        two_entry_registry(root)
        env = ENV_B
    elif case == "unelaborated":
        Entry(pairs=(), signed=()).write(root)
    elif case == "unsigned":
        Entry(signed=()).write(root)
    elif case == "signed-an-older-card":
        w = Entry().write(root)
        w.toml.write_text(w.toml.read_text(encoding="utf-8").replace(
            f'card_sha256 = "{w.card_sha256}"\nlean_text_sha256', f'card_sha256 = "{"5" * 64}"\nlean_text_sha256'),
            encoding="utf-8")
    elif case == "signed-an-older-fingerprint":
        Entry(signed=((ENV_A, FP_B),)).write(root)
    elif case == "signed-another-env":
        Entry(pairs=((ENV_A, FP_A), (ENV_B, FP_B)), signed=((ENV_B, FP_B),)).write(root)
    elif case == "one-signature-two-pairs":
        Entry(pairs=((ENV_A, FP_A), (ENV_B, FP_B)), signed=((ENV_A, FP_A),)).write(root)
        env = ENV_B
    pin_to(monkeypatch, root)
    return names, env


RESOLVE_REFUSALS = ["unknown-name", "no-pair-for-this-env", "unelaborated", "unsigned", "signed-an-older-card",
                    "signed-an-older-fingerprint", "signed-another-env", "one-signature-two-pairs"]


@pytest.mark.parametrize("case", RESOLVE_REFUSALS)
def test_A2_2_A2_6_A2_17_resolve_refuses_a_name_that_is_not_a_signed_elaborated_entry_for_this_env(
        tmp_path, monkeypatch, case):
    R = _R()
    names, env = _resolve_case(tmp_path, monkeypatch, case)
    with pytest.raises(R.RegistryRefused):
        R.resolve(names, env)


def test_A2_2_A2_17_control_the_four_hash_match_resolves_to_the_pinned_digest_and_the_pairs_fingerprint(
        tmp_path, monkeypatch):
    R = _R()
    root = tmp_path / "reg"
    Entry(pairs=((ENV_A, FP_A), (ENV_B, FP_B)), signed=((ENV_A, FP_A), (ENV_B, FP_B))).write(root)
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source()).write(root)
    pin_to(monkeypatch, root)
    assert R.resolve((LIT, CONJ), ENV_A) == {"registry_digest": digest_of(root),
                                              "names": [{"name": LIT, "fingerprint": FP_A},
                                                        {"name": CONJ, "fingerprint": FP_A}]}
    assert R.resolve((LIT,), ENV_B)["names"] == [{"name": LIT, "fingerprint": FP_B}]


@pytest.mark.parametrize("item", [{"name": LIT, "lean_text": LIT_TEXT}, CONJ_TEXT, "TEST-LIT", LIT + " "],
                         ids=["a-dict-carrying-a-prop", "a-prop-text", "no-version", "trailing-space"])
def test_A2_4_resolve_takes_registry_names_only(tmp_path, monkeypatch, item):
    R = _R()
    pin_to(monkeypatch, two_entry_registry(tmp_path / "reg"))
    with pytest.raises(R.RegistryRefused):
        R.resolve((item,), ENV_A)


def test_A2_4_control_a_registry_name_is_taken(tmp_path, monkeypatch):
    R = _R()
    pin_to(monkeypatch, two_entry_registry(tmp_path / "reg"))
    assert R.resolve((CONJ,), ENV_A)["names"] == [{"name": CONJ, "fingerprint": FP_A}]


# ---------------------------------------------------------------- row 8: a-1's check_hypotheses through the loader
@pytest.mark.parametrize("names,env,needle", [(("TEST-NOPE.v1",), ENV_A, "TEST-NOPE.v1"), ((LIT,), ENV_B, LIT)],
                         ids=["unknown-name", "other-env"])
def test_A2_8_a1s_check_refuses_through_the_loaded_registry(tmp_path, monkeypatch, names, env, needle):
    from telperion.trust import provenance as P
    pin_to(monkeypatch, two_entry_registry(tmp_path / "reg"))
    why = P.check_hypotheses(names, _R().load_registry().pairs(), env)
    assert isinstance(why, str) and needle in why, why


def test_A2_8_control_a_registry_name_in_its_env(tmp_path, monkeypatch):
    from telperion.trust import provenance as P
    pin_to(monkeypatch, two_entry_registry(tmp_path / "reg"))
    pairs = _R().load_registry().pairs()
    assert pairs == {LIT: [(ENV_A, FP_A)], CONJ: [(ENV_A, FP_A)]}
    assert P.check_hypotheses((LIT, CONJ), pairs, ENV_A) is None


def test_A2_16_A2_5_the_signatures_only_grow_a_hand_edit_after_the_pin_is_refused(tmp_path, monkeypatch):
    R = _R()
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root)
    t = root / LIT / "hypothesis.toml"
    text = t.read_text(encoding="utf-8")
    t.write_text(text.replace(f'date = "{DATE}"', 'date = "2025-01-01"', 1), encoding="utf-8")
    with pytest.raises(R.RegistryRefused, match="pin"):
        R.load_registry()
    assert SIGNER in text and LINE in text


# ---------------------------------------------------------------- A2-34 (bb Q-1, RED3): every byte of every file
def _plant(root, field):
    t = Path(root) / LIT / "hypothesis.toml"
    text = t.read_text(encoding="utf-8")
    if field == "source":
        new = text.replace("page = 1\n", "page = 2\n")
    elif field == "m2":
        new = text.replace('m2 = ["/", "Real.log"]', 'm2 = ["/", "Real.log", "%"]')
    elif field == "guards":
        new = text.replace("guards = []", 'guards = [{ name = "G9", witness_sha256 = "PENDING" }]')
    elif field == "checks-list":
        doc = tomllib.loads(text)
        a, b = doc["checks"]
        new = text.replace(f'checks = ["{a}", "{b}"]', f'checks = ["{b}", "{a}"]')
    elif field == "a-new-file-under-checks":
        (Path(root) / LIT / "checks" / "notes.txt").write_text("a note\n", encoding="utf-8")
        return
    else:                                       # a record file renamed: the same bytes under another path
        (Path(root) / LIT / "checks" / "check_0.json").rename(Path(root) / LIT / "checks" / "check_9.json")
        return
    assert new != text, field
    t.write_text(new, encoding="utf-8")


PLANTS_Q1 = ["source", "m2", "guards", "checks-list", "a-new-file-under-checks", "a-record-file-renamed"]


@pytest.mark.parametrize("field", PLANTS_Q1)
def test_A2_34_a_change_to_any_file_under_the_registry_moves_the_digest(tmp_path, field):
    R = _R()
    root = tmp_path / "reg"
    Entry(n_checks=2).write(root)
    before, old = R.read_tree(root).digest, field_digest(root)
    _plant(root, field)
    after = R.read_tree(root).digest
    assert before != after == digest_of(root)
    assert field_digest(root) == old            # what v0.2 1.4's list of fields missed (Q-1)


def test_A2_34_the_digest_is_the_canonical_list_of_paths_and_file_hashes(tmp_path):
    R = _R()
    a, b = tmp_path / "a", tmp_path / "b"
    Entry().write(a)
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source()).write(a)
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source()).write(b)
    Entry().write(b)                            # the same files, written in the other order, in another folder
    assert R.read_tree(a).digest == R.read_tree(b).digest == digest_of(a)


@pytest.mark.parametrize("field", PLANTS_Q1)
def test_A2_34_a_plant_after_the_pin_is_refused_at_load(tmp_path, monkeypatch, field):
    R = _R()
    root = tmp_path / "reg"
    Entry(n_checks=2).write(root)
    pin_to(monkeypatch, root)
    _plant(root, field)
    with pytest.raises(R.RegistryRefused, match="pin"):
        R.load_registry()
