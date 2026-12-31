"""R2-1a a-2 RED (WORD R2-A2-6): `hypothesis add` and `hypothesis sign`, the card's completeness, its two prints, the
signer word and the controls that must fail. arch R2_1A_A2_NOTE v0.4 (698a112e) on v0.3, v0.2 and v0.1; bb's FIT
ec6d9aaf. Rows written before any code; fixture checkouts in tmp_path (tests/a2_registry_fixtures.py); no Lean: the
rows that need Lean are registered here and NOT run (A2-28, and row 20's numeric half).

The surface: telperion.trust.registry's add_entry(root, draft_dir) and sign(root, name, *, signer, line, env_digest,
date) write into a git checkout's src/telperion/hypotheses/ only (s-3), refuse writing nothing, and return the text
they print; m2_ops(lean_text); SIGNERS, PRINT_OPTIONS and PUBLISHED; the CLI's `telperion hypothesis add DIR --root
ROOT` and `telperion hypothesis sign NAME --signer S --line L --env E --root ROOT` call them. See
tests/test_r2_1a_a2_registry.py's docstring for the rest of the surface and the row ids."""
from __future__ import annotations

import ast
import json
import re
import tomllib
from pathlib import Path

import pytest

from a2_registry_fixtures import (CONJ, CONJ_TEXT, DATE, ENV_A, ENV_B, FP_A, FP_B, HYP, LINE, LIT, LIT2, LIT2_TEXT,
                                  LIT_TEXT, PUBLISHED, SIGNER, Entry, checkout, digest_of, draft, opened_outside,
                                  paper_source, recording_opens, repository_source, sha, snapshot)

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"


def _R():
    from telperion.trust import registry
    return registry


def _sign(root, name=LIT, *, signer=SIGNER, line=LINE, env=ENV_A):
    return _R().sign(root, name, signer=signer, line=line, env_digest=env, date=DATE)


def _signatures(root, name=LIT) -> list:
    return tomllib.loads((Path(root) / HYP / name / "hypothesis.toml").read_text(encoding="utf-8")).get(
        "signatures", [])


def _refused_writing_nothing(root, call, match=None):
    R = _R()
    before = snapshot(root)
    with pytest.raises(R.RegistryRefused, match=match):
        call()
    assert snapshot(root) == before


# ---------------------------------------------------------------- A2-33 (s-3): a checkout, never an installed copy
@pytest.mark.parametrize("op", ["add", "sign"])
def test_A2_33_add_and_sign_refuse_a_root_that_is_not_a_git_checkout(tmp_path, op):
    root = tmp_path / "installed"
    (root / HYP).mkdir(parents=True)
    Entry(signed=()).write(root / HYP)
    d = draft(tmp_path / "card")
    call = (lambda: _R().add_entry(root, d)) if op == "add" else (lambda: _sign(root))
    _refused_writing_nothing(root, call, match="checkout")


def test_A2_33_control_a_git_checkout_takes_add_and_sign(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    _R().add_entry(root, draft(tmp_path / "card"))
    _sign(root)
    assert (root / HYP / LIT2 / "hypothesis.toml").is_file() and len(_signatures(root)) == 1


# ---------------------------------------------------------------- row 1 at add (C-1): a change gets a new name
@pytest.mark.parametrize("case", ["known-name-other-text", "known-name-same-text", "other-name-same-text"])
def test_A2_1_add_refuses_a_known_name_or_a_known_text_naming_the_entry(tmp_path, case):
    root = checkout(tmp_path)
    Entry().write(root / HYP)
    name, text = {"known-name-other-text": (LIT, LIT2_TEXT), "known-name-same-text": (LIT, LIT_TEXT),
                  "other-name-same-text": (LIT2, LIT_TEXT)}[case]
    d = draft(tmp_path / "card", name=name, lean_text=text)
    _refused_writing_nothing(root, lambda: _R().add_entry(root, d), match=re.escape(LIT))


def test_A2_1_control_a_new_name_for_a_new_text_is_added_with_its_two_hashes(tmp_path):
    root = checkout(tmp_path)
    Entry().write(root / HYP)
    outside = {k: v for k, v in snapshot(root).items() if not k.startswith(str(HYP))}
    out = _R().add_entry(root, draft(tmp_path / "card"))
    doc = tomllib.loads((root / HYP / LIT2 / "hypothesis.toml").read_text(encoding="utf-8"))
    card = (root / HYP / LIT2 / "card.md").read_bytes()
    assert doc["lean_text_sha256"] == sha(LIT2_TEXT) and doc["card_sha256"] == sha(card)
    assert not doc.get("envs") and not doc.get("signatures")
    assert digest_of(root / HYP) in out
    assert {k: v for k, v in snapshot(root).items() if not k.startswith(str(HYP))} == outside


# ---------------------------------------------------------------- row 4: one writer per thing
@pytest.mark.parametrize("part", ["envs", "signatures"])
def test_A2_4_add_refuses_a_draft_that_carries_env_pairs_or_signatures(tmp_path, part):
    root = checkout(tmp_path)
    d = draft(tmp_path / "card")
    block = {"envs": {"env_digest": ENV_A, "fingerprint": FP_A, "elaborated_sha256": "1" * 64,
                      "explicit_sha256": "2" * 64, "reading_sha256": "3" * 64},
             "signatures": {"signer": SIGNER, "line": LINE, "date": DATE, "card_sha256": "4" * 64,
                            "lean_text_sha256": sha(LIT2_TEXT), "env_digest": ENV_A, "fingerprint": FP_A}}[part]
    t = d / "hypothesis.toml"
    t.write_text(t.read_text(encoding="utf-8") + f"\n[[{part}]]\n"
                 + "".join(f"{k} = {json.dumps(v)}\n" for k, v in block.items()), encoding="utf-8")
    _refused_writing_nothing(root, lambda: _R().add_entry(root, d))


def _writes(fn: ast.FunctionDef) -> bool:
    for node in ast.walk(fn):
        if isinstance(node, ast.Attribute) and node.attr in ("write_text", "write_bytes", "rename", "mkdir", "touch",
                                                             "unlink"):
            return True
        if isinstance(node, ast.Call) and getattr(node.func, "id", None) == "open":
            return True
    return False


_CALLS_A_WRITER = re.compile(r"registry\.(?:add_entry|sign)\(|from (?:\.+|telperion\.)trust\.registry import[^\n]*"
                             r"\b(?:add_entry|sign)\b")


def test_A2_4_only_add_and_sign_write_and_only_the_cli_calls_them():
    tree = ast.parse((SRC / "trust" / "registry.py").read_text(encoding="utf-8"))
    public = {f.name for f in tree.body if isinstance(f, ast.FunctionDef) and not f.name.startswith("_")
              and _writes(f)}
    assert public == {"add_entry", "sign"}, public
    callers = set()
    for f in SRC.rglob("*.py"):
        if f.name == "registry.py" and f.parent.name == "trust":
            continue
        if _CALLS_A_WRITER.search(f.read_text(encoding="utf-8")):
            callers.add(str(f.relative_to(SRC)))
    assert callers == {"cli.py"}, callers


# ---------------------------------------------------------------- row 5: home paths, and the list only grows
@pytest.mark.parametrize("field,value", [("signer", "role:" + "~" + "/x"), ("line", "see " + "/" + "Users/x/notes"),
                                         ("line", "see " + "~" + "/notes"), ("line", ""), ("line", "x" * 501)],
                         ids=["signer-home", "line-users", "line-tilde", "line-empty", "line-501"])
def test_A2_5_sign_refuses_a_home_path_an_empty_line_or_one_over_500_characters(tmp_path, field, value):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    kw = {"signer": value} if field == "signer" else {"line": value}
    _refused_writing_nothing(root, lambda: _sign(root, **kw))


def test_A2_5_a_second_signature_appends_and_the_first_stays_byte_equal(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    t = root / HYP / LIT / "hypothesis.toml"
    _sign(root)
    first = t.read_text(encoding="utf-8")
    _sign(root, line="read it again")
    second = t.read_text(encoding="utf-8")
    assert second.startswith(first) and len(second) > len(first)
    assert [s["line"] for s in _signatures(root)] == [LINE, "read it again"]


def test_A2_5_control_a_clean_signer_and_line_sign(tmp_path):
    root = checkout(tmp_path)
    w = Entry(signed=()).write(root / HYP)
    _sign(root)
    assert _signatures(root) == [{"signer": SIGNER, "line": LINE, "date": DATE, "card_sha256": w.card_sha256,
                                  "lean_text_sha256": w.text_sha256, "env_digest": ENV_A, "fingerprint": FP_A}]


# ---------------------------------------------------------------- row 9 and A2-29 (D-c) at sign: role:user only
@pytest.mark.parametrize("signer", ["key:" + "f" * 64, "role:bb", "plain words", "a@b.invalid", "role:", "role:User"])
def test_A2_9_A2_29_sign_refuses_a_signer_that_is_not_role_user(tmp_path, signer):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    _refused_writing_nothing(root, lambda: _sign(root, signer=signer), match="signer")


def test_A2_29_control_role_user_signs_and_the_list_is_role_user_alone(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    _sign(root)
    assert [s["signer"] for s in _signatures(root)] == [SIGNER] and tuple(_R().SIGNERS) == (SIGNER,)


# ---------------------------------------------------------------- row 7 (r-7): M-2 rows cover the text (a floor)
@pytest.mark.parametrize("text,op", [("1 / 2 = 1 / 2", "/"), ("(2:ℝ)⁻¹ = 1 / 2", "⁻¹"),
                                     ("0 ≤ Real.log 2", "Real.log"), ("0 ≤ Real.sqrt 2", "Real.sqrt"),
                                     ("0 ≤ ∑' n : ℕ, (1:ℝ) / 2 ^ n", "∑'"), ("0 ≤ Real.rpow 2 2", "Real.rpow"),
                                     ("⌊(2:ℝ)⌋₊ = 2", "⌊⌋₊"), ("‖(2:ℂ)‖ = 2", "‖"),
                                     ("jacobiSym 1 5 = 1", "jacobiSym"), ("7 % 4 = 3", "%")])
def test_A2_7_the_lexer_pass_finds_each_partial_operation(text, op):
    assert op in _R().m2_ops(text)


def test_A2_7_control_a_text_without_them_finds_none():
    R = _R()
    assert R.m2_ops(CONJ_TEXT) == set() and "∑'" not in R.m2_ops("∑ i ∈ Finset.range 3, i = 3")


def test_A2_7_sign_refuses_an_entry_whose_m2_list_lacks_a_found_operation(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=(), m2=["/"]).write(root / HYP)
    _refused_writing_nothing(root, lambda: _sign(root), match="Real.log")


def test_A2_7_control_the_entry_with_every_found_operation_signs(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=(), m2=["/", "Real.log"]).write(root / HYP)
    _sign(root)
    assert len(_signatures(root)) == 1


# ---------------------------------------------------------------- row 14 (r-2): no signature before elaboration
INCOMPLETE = {
    "no-pair-for-this-env": (dict(), ENV_B),
    "unelaborated": (dict(pairs=()), ENV_A),
    "first-print-not-quoted": (dict(quote_first=False), ENV_A),
    "explicit-print-not-named": (dict(name_explicit=False), ENV_A),
    "reading-2-pending": (dict(source=paper_source(reading_2="PENDING")), ENV_A),
    "reading-2-differs": (dict(source=paper_source(reading_2={"sha256": "8" * 64, "section": "1",
                                                              "result": "DIFFERS: a sign"})), ENV_A),
    "check-record-not-named": (dict(name_records=False), ENV_A),
    "m2-operation-not-shown": (dict(show_m2=False), ENV_A),
    "a-pending-marker": (dict(card_extra="The M-2 table: PENDING."), ENV_A),
    "not-elaborated-marker": (dict(card_extra="The fingerprint: NOT_ELABORATED."), ENV_A),
}


@pytest.mark.parametrize("gap", list(INCOMPLETE))
def test_A2_14_sign_refuses_an_entry_before_its_lean_block_or_an_incomplete_card(tmp_path, gap):
    root = checkout(tmp_path)
    kw, env = INCOMPLETE[gap]
    Entry(signed=(), **kw).write(root / HYP)
    _refused_writing_nothing(root, lambda: _sign(root, env=env))


def test_A2_14_control_the_complete_card_signs_and_prints_what_it_binds(tmp_path):
    root = checkout(tmp_path)
    w = Entry(signed=()).write(root / HYP)
    out = _sign(root)
    first = (w.dir / "checks" / f"print_card_{ENV_A[:12]}.txt").read_text(encoding="utf-8")
    for x in (w.card_sha256, w.text_sha256, ENV_A, FP_A, first, "not refuted", PUBLISHED, digest_of(root / HYP)):
        assert x in out, x
    assert _R().PUBLISHED == PUBLISHED


# ---------------------------------------------------------------- row 17 (r-5): one signature, one pair
def test_A2_17_a_signature_binds_the_one_pair_of_the_env_given(tmp_path):
    root = checkout(tmp_path)
    Entry(pairs=((ENV_A, FP_A), (ENV_B, FP_B)), signed=()).write(root / HYP)
    _sign(root, env=ENV_B)
    assert [(s["env_digest"], s["fingerprint"]) for s in _signatures(root)] == [(ENV_B, FP_B)]


# ---------------------------------------------------------------- row 18 (r-6): the source's published binding
def _abs_tool():
    return {"tool": "pdftotext -layout " + "/" + "srv/papers/work.pdf", "lines": "1-2"}


def _home_tool():
    return {"tool": "pdftotext -layout " + "~" + "/papers/work.pdf", "lines": "1-2"}


SOURCE_GAPS = {
    "an-absolute-path": lambda: paper_source(reading_2="PENDING", reading_1=_abs_tool()),
    "a-home-path": lambda: paper_source(reading_2="PENDING", reading_1=_home_tool()),
    "no-arxiv": lambda: {k: v for k, v in paper_source(reading_2="PENDING").items() if k != "arxiv"},
    "no-pdf-sha256": lambda: {k: v for k, v in paper_source(reading_2="PENDING").items() if k != "pdf_sha256"},
    "no-reading-2": lambda: {k: v for k, v in paper_source(reading_2="PENDING").items() if k != "reading_2"},
}


@pytest.mark.parametrize("gap", list(SOURCE_GAPS))
def test_A2_18_add_refuses_a_literature_entry_without_its_published_binding(tmp_path, gap):
    root = checkout(tmp_path)
    d = draft(tmp_path / "card", source=SOURCE_GAPS[gap]())
    _refused_writing_nothing(root, lambda: _R().add_entry(root, d), match="source")


def test_A2_18_control_the_full_binding_adds_with_reading_2_pending(tmp_path):
    root = checkout(tmp_path)
    _R().add_entry(root, draft(tmp_path / "card"))
    doc = tomllib.loads((root / HYP / LIT2 / "hypothesis.toml").read_text(encoding="utf-8"))
    assert doc["source"]["reading_2"] == "PENDING" and doc["source"]["arxiv"] == "0000.00000v1"


# ---------------------------------------------------------------- row 19 (r-8): each guard's witness
@pytest.mark.parametrize("pending", ["G1", "G2"])
def test_A2_19_an_entry_whose_guard_lacks_its_witness_cannot_be_signed(tmp_path, pending):
    root = checkout(tmp_path)
    Entry(signed=(), guards=("G1", "G2"), pending_guards=(pending,)).write(root / HYP)
    _refused_writing_nothing(root, lambda: _sign(root), match=pending)


def test_A2_19_control_both_witnesses_recorded_sign(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=(), guards=("G1", "G2")).write(root / HYP)
    _sign(root)
    assert len(_signatures(root)) == 1


# ---------------------------------------------------------------- row 20 with N-6 (v0.4 2.5): never in silence
_FAILS = {"name": "bracket", "result": "FAILS"}
_DNS = {"name": "one-theta", "result": "did not separate", "range": "the range registered before the run"}
_BRACKET_SENTENCE = "The bracket rests on the three readings of the page alone."
CONTROL_GAPS = {
    "did-not-separate-without-its-range": dict(controls=({"name": "one-theta", "result": "did not separate"},)),
    "the-range-not-on-the-card": dict(controls=(_DNS,), card_extra="", quote_first=True),
    "the-sentence-not-on-the-card": dict(controls=({**_DNS, "name": "bracket", "sentence": _BRACKET_SENTENCE},)),
    "an-unknown-result": dict(controls=({"name": "one-theta", "result": "passed"},)),
}


@pytest.mark.parametrize("gap", list(CONTROL_GAPS))
def test_A2_20_a_control_that_did_not_separate_is_never_passed_in_silence(tmp_path, gap):
    root = checkout(tmp_path)
    kw = dict(CONTROL_GAPS[gap])
    w = Entry(signed=(), **kw).write(root / HYP)
    if gap in ("the-range-not-on-the-card", "the-sentence-not-on-the-card"):
        c = kw["controls"][0]
        cut = c["sentence"] if gap == "the-sentence-not-on-the-card" else \
            f"The control {c['name']} did not separate over {c['range']}."
        new = w.card_text.replace(cut + "\n", "")
        assert new != w.card_text
        (w.dir / "card.md").write_text(new, encoding="utf-8")
        w.toml.write_text(w.toml.read_text(encoding="utf-8").replace(w.card_sha256, sha(new)), encoding="utf-8")
    _refused_writing_nothing(root, lambda: _sign(root))


def test_A2_20_control_a_stated_non_separation_with_its_range_does_not_block_the_signature(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=(), controls=(_FAILS, _DNS, {**_DNS, "name": "bracket-2", "sentence": _BRACKET_SENTENCE})).write(
        root / HYP)
    _sign(root)
    assert len(_signatures(root)) == 1


@pytest.mark.skip(reason="REGISTERED, NOT RUN: the transcription check's numeric code (v0.2 5.2, Python with arb) "
                         "is its own step, on its own word (v0.2 7). On the numeric fake: the one-theta control and the "
                         "bracket control each give FAILS at a planted instance, the corrected form holds, and a "
                         "control that fails nowhere gives 'did not separate' with the range checked (v0.4 2.5).")
def test_A2_20_numeric_fake_the_controls_give_FAILS_at_a_planted_instance():
    raise AssertionError("registered, not run")


# ---------------------------------------------------------------- A2-27 (N-4): two prints, fixed once
def test_A2_27_the_print_options_are_fixed_once_for_the_two_prints():
    opts = _R().PRINT_OPTIONS
    assert set(opts) == {"card", "explicit"}
    for k, v in opts.items():
        assert isinstance(v, tuple) and v and all(re.fullmatch(r"pp\.[A-Za-z][A-Za-z.]*", o) for o in v), (k, v)
    assert "pp.explicit" in opts["explicit"] and "pp.explicit" not in opts["card"]


@pytest.mark.parametrize("gap", ["no-explicit-print-in-the-pair", "the-explicit-print-names-no-file"])
def test_A2_27_an_env_pair_without_both_prints_recorded_is_refused_at_load(tmp_path, gap):
    R = _R()
    if gap == "no-explicit-print-in-the-pair":
        Entry(omit_explicit=True).write(tmp_path / "reg")
    else:
        w = Entry().write(tmp_path / "reg")
        (w.dir / "checks" / f"print_explicit_{ENV_A[:12]}.txt").write_text("another print\n", encoding="utf-8")
    with pytest.raises(R.RegistryRefused, match=LIT):
        R.read_tree(tmp_path / "reg")


def test_A2_27_control_both_prints_recorded_load_and_sign(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    assert set(_R().read_tree(root / HYP).entries) == {LIT}
    _sign(root)


@pytest.mark.skip(reason="REGISTERED, NOT RUN (no Lean; v0.4 2.3): at the Lean block of v0.2 section 3, in the "
                         "trusted env, each option of each print of PRINT_OPTIONS is set and the entry's Prop prints; "
                         "an option name the pinned toolchain does not know fails the row. The candidate names are "
                         "from memory until this row confirms or replaces them.")
def test_A2_28_lean_every_print_option_is_known_to_the_pinned_toolchain():
    raise AssertionError("registered, not run")


@pytest.mark.skip(reason="REGISTERED, NOT RUN (no Lean; v0.4 2.3): the control of A2-28: an invented option name "
                         "set the same way must fail.")
def test_A2_28_lean_control_an_invented_option_name_fails():
    raise AssertionError("registered, not run")


# ---------------------------------------------------------------- row 15 (r-3): the product reads no outside file
def test_A2_15_sign_opens_no_file_outside_the_fixture_checkout_and_says_the_line_is_published(tmp_path):
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    R = _R()
    with recording_opens() as seen:
        out = R.sign(root, LIT, signer=SIGNER, line=LINE, env_digest=ENV_A, date=DATE)
    assert seen, "the recorder saw sign read its entry"
    assert opened_outside(seen, root) == [], opened_outside(seen, root)
    assert PUBLISHED in out


def test_A2_15_control_a_planted_read_outside_the_root_is_caught(tmp_path):
    root = checkout(tmp_path)
    inside, outside = root / "inside.txt", tmp_path / "outside.txt"
    inside.write_text("x", encoding="utf-8")
    outside.write_text("y", encoding="utf-8")
    with recording_opens() as seen:
        inside.read_text(encoding="utf-8")
        with open(outside, encoding="utf-8") as fh:
            fh.read()
    assert opened_outside(seen, root) == [outside.resolve()]


def test_A2_15_the_cli_sign_command_prints_the_published_sentence(tmp_path, capsys):
    from telperion import cli
    root = checkout(tmp_path)
    Entry(signed=()).write(root / HYP)
    rc = cli.main(["hypothesis", "sign", LIT, "--signer", SIGNER, "--line", LINE, "--env", ENV_A,
                   "--root", str(root)])
    out = capsys.readouterr().out
    assert rc == 0 and PUBLISHED in out and len(_signatures(root)) == 1


def test_A2_15_the_cli_add_command_adds(tmp_path, capsys):
    from telperion import cli
    root = checkout(tmp_path)
    rc = cli.main(["hypothesis", "add", str(draft(tmp_path / "card")), "--root", str(root)])
    assert rc == 0 and (root / HYP / LIT2 / "hypothesis.toml").is_file()


# ---------------------------------------------------------------- the conjecture kind signs the same way
def test_A2_30_control_a_conjecture_from_a_repository_signs(tmp_path):
    root = checkout(tmp_path)
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source(), signed=()).write(root / HYP)
    _sign(root, CONJ)
    assert len(_signatures(root, CONJ)) == 1
