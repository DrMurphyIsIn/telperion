"""Round One C-8 (O11; KERNEL_BRIDGE_ARCH v0.3, the docs-claim test): docs/TRUST.md is generated from
telperion.trust.claims and telperion.trust.policy and equals the generator's output (D-1), and no doc uses a kernel
claim word (test_k0a_honesty's CLAIM, or a capital word VERIFIED: bb's Q-2) outside an allowed context with its
reason (D-2); README.md points to docs/TRUST.md in one line with no claim word (D-3, bb's Q-3). bb's f-5: C-11 moves
TRUST.md by a regeneration, never by a hand edit. No Lean.

Regenerate:  python -m telperion.trust.trust_doc > docs/TRUST.md
"""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest

from test_k0a_honesty import CLAIM

ROOT = Path(__file__).resolve().parents[1]
TRUST_MD = ROOT / "docs" / "TRUST.md"
#: bb's Q-2: the capital word, as in "VERIFIED IN THIS BOX" (word-bounded and case-sensitive: not UNVERIFIED, not
#: "verified"). On the docs D-2 reads, no line carries it today; CHANGELOG.md's four are excluded with the file.
VERIFIED = re.compile(r"\bVERIFIED\b")


def is_claim(line: str) -> bool:
    return bool(CLAIM.search(line) or VERIFIED.search(line))

#: Docs the D-2 rule does not read, each with its reason.
EXCLUDED = {
    "CHANGELOG.md": "a history file: B-4 put dated corrections beside its old words, which stay as first written",
    "docs/TRUST.md": "generated from the claims tables themselves; D-1 holds it equal to the generator",
    "docs/STANDARD.md": "generated from telperion.trust.standard's tables; tests/test_standard.py holds it equal to "
                        "render()",
}
EXCLUDED_DIRS = {
    "docs/superpowers/": "design specs and plans of 2026-09, working records kept as written",
}
# (file, text the line must contain, reason with its evidence). Each entry must match exactly one line.
ALLOWED_DOCS = (
    ("README.md", "3. **Kernel-checked Lean 4.** Only a family that certified",
     "the build sentence: it says the kernel re-proves every theorem when you run `lake build` (T-6's entry)"),
    ("docs/ANALYTIC_CERT_STRUCTURES.md", "Nothing (type ascription is kernel-checked)",
     "the trust-boundary table's 'Who verifies' column: what the kernel does when the emitted Lean is built"),
    ("docs/AUDIT_INDEPENDENCE_2026-09-23.md", "list has a kernel-checked proof and an unverified reading",
     "a dated record (2026-09-23) about mission nodes, which the missions run builds with Lean"),
    ("docs/MISSIONS_HOWTO.md", "A closed, kernel-checked proof with",
     "probe-negation runs Lean: the kernel checks the probe's False proof in that run"),
    ("docs/MISSIONS_HOWTO.md", "It is kernel-checked and axiom-audited the same way",
     "probe-negation runs Lean: the second witness check is checked in that run"),
    ("docs/MISSIONS_HOWTO.md", "over the reducing telescope too (kernel-checked, standard axioms)",
     "the WITNESSED verdict's row: probe-negation ran Lean on the witness"),
    ("docs/SECOND_PASS_EMITTER_CATALOG.md", "generator-producible / kernel-checkable certificate boundary",
     "a property of a certificate shape (checkable), not a claim that a check ran"),
    ("README.md", "A green run means these 17 goals and the constant goal `0 ≤ 1/2` were kernel-checked at that "
                  "commit",
     "C-7's CI paragraph: the emitter-kernel workflow runs the Lean kernel on these 17 goals and the constant goal "
     "0 ≤ 1/2 in that run, and the sentence limits the claim to them (bb's c7-3; row 90, bb R-623)"),
)


def docs() -> list[str]:
    """Every tracked or new (not ignored) .md file, less the named exclusions."""
    r = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", "--cached", "--others", "--exclude-standard",
                        "--", "*.md"], capture_output=True)
    if r.returncode != 0:
        pytest.skip("not a git checkout")
    out = sorted({p for p in r.stdout.decode("utf-8", "surrogateescape").split("\0") if p})
    return [p for p in out if p not in EXCLUDED and not p.startswith(tuple(EXCLUDED_DIRS))]


def claim_lines(root: Path, rels):
    for rel in rels:
        for i, line in enumerate((root / rel).read_text(encoding="utf-8").splitlines(), 1):
            if is_claim(line):
                yield rel, i, line


def stray(hits, allowed=ALLOWED_DOCS):
    return [(rel, i, line.strip()[:120]) for rel, i, line in hits
            if not any(rel == f and s in line for f, s, _ in allowed)]


# ---------------------------------------------------------------- D-1 docs/TRUST.md is the generator's output

def test_D1_trust_md_equals_the_generator():
    from telperion.trust import trust_doc
    assert TRUST_MD.read_text(encoding="utf-8") == trust_doc.render(), \
        "docs/TRUST.md differs: run python -m telperion.trust.trust_doc > docs/TRUST.md"


def test_D1_main_prints_render(capsys):
    from telperion.trust import trust_doc
    trust_doc.main()
    assert capsys.readouterr().out == trust_doc.render()


def test_D1_every_table_entry_is_rendered():
    from telperion.trust import claims, policy, trust_doc
    text = trust_doc.render()
    assert "python -m telperion.trust.trust_doc > docs/TRUST.md" in text and "GENERATED" in text
    for s in claims.Status:                                       # bb's r-1: every name; a sentence where one exists
        assert f"`{s.value}`" in text, s
    for s, sentence in claims.SENTENCE.items():
        assert sentence in text, s
    for s, code in claims.KERNEL_EXIT.items():
        assert f"| `{s.value}` | {code} |" in text, s
    for stage in claims.GATE_STAGES:
        assert f"`{stage}`" in text, stage
    for sentence in (*claims.STAGE_SENTENCE.values(), *claims.NONKERNEL_SENTENCE.values(), claims.DEV_LOOP_SENTENCE):
        assert sentence in text, sentence
    assert claims.status_line(claims.Status.CERTIFICATE_EMITTED, emitter="<Emitter>") in text
    assert policy.policy_digest() in text
    for a in (*policy.CLEAN_AXIOMS_ORDERED, *policy.REFUSED_AXIOMS):
        assert f"`{a}`" in text, a
    for reason in policy.REFUSED_AXIOMS.values():
        assert reason in text, reason
    for name in ("TOOLCHAIN_FLOOR", "PINNED_TOOLCHAIN", "DEFAULT_MEMORY_MB", "DEFAULT_HEARTBEATS", "BATCH_MAX",
                 "CHECK_COMPOSITE_MAX", "CHECK_RUN_MAX"):
        assert f"| `{name}` | `{getattr(policy, name)}` |" in text, name
    assert ", ".join(f"`{r}`" for r in policy.LIBRARY_ROOTS) in text


def test_D1_no_claim_word_outside_the_tables_sentences():
    """A line of TRUST.md with a claim word (CLAIM or capital VERIFIED) carries one of the tables' own sentences: the
    generator's fixed text (title, banner, headings, column headers) claims nothing."""
    from telperion.trust import claims, trust_doc
    sentences = (*claims.SENTENCE.values(), *claims.STAGE_SENTENCE.values(), *claims.NONKERNEL_SENTENCE.values(),
                 claims.DEV_LOOP_SENTENCE)
    bad = [line for line in trust_doc.render().splitlines()
           if is_claim(line) and not any(s in line for s in sentences)]
    assert bad == [], bad


def test_D1_control_render_reads_the_tables_live(monkeypatch):
    from telperion.trust import claims, policy, trust_doc
    monkeypatch.setitem(claims.SENTENCE, claims.Status.INFRA, "PLANTED SENTENCE ({why})")
    monkeypatch.setattr(policy, "BATCH_MAX", 99)
    text = trust_doc.render()
    assert "PLANTED SENTENCE ({why})" in text and "| `BATCH_MAX` | `99` |" in text


def test_D1_control_the_dev_loop_section_reads_the_sentence_live(monkeypatch):
    """Round One C-10 (c10-2): the DEV_LOOP_SENTENCE section is rendered from the table as it stands."""
    from telperion.trust import claims, trust_doc
    monkeypatch.setattr(claims, "DEV_LOOP_SENTENCE", "PLANTED DEV LOOP at {env}")
    text = trust_doc.render()
    assert "## `DEV_LOOP_SENTENCE`" in text and "| `env` | PLANTED DEV LOOP at {env} |" in text


def test_D1_a_status_without_a_sentence_renders_none(monkeypatch):
    """bb's r-1: a Status may have no SENTENCE by design (telperion/r2-1a's CONDITIONAL and STATEMENT_UNSIGNED), so
    render() writes `none` in its sentence and fields cells, as for an exit code, and raises no KeyError."""
    from telperion.trust import claims, trust_doc
    monkeypatch.delitem(claims.SENTENCE, claims.Status.INFRA)
    text = trust_doc.render()
    assert "| `INFRA` | 9 | none | none |" in text


def test_D1_trust_md_is_ascii_and_ends_with_one_newline():
    text = TRUST_MD.read_text(encoding="utf-8")
    assert text.isascii() and text.endswith("\n") and not text.endswith("\n\n")


# ---------------------------------------------------------------- D-2 no doc claims a kernel check outside its context

def test_D2_docs_claim_words_only_in_allowed_contexts():
    assert stray(list(claim_lines(ROOT, docs()))) == []


def test_D2_each_allowed_entry_matches_exactly_one_line():
    hits = list(claim_lines(ROOT, docs()))
    for f, s, _reason in ALLOWED_DOCS:
        assert sum(1 for rel, _i, line in hits if rel == f and s in line) == 1, (f, s)


def test_D2_scope_reads_the_docs_and_names_its_exclusions():
    d = docs()
    assert {"README.md", "docs/MISSIONS_HOWTO.md", "docs/NEW_EMITTERS_SUMMARY.md"} <= set(d) and len(d) >= 28
    for rel in EXCLUDED:
        assert (ROOT / rel).is_file(), rel
    for rel in EXCLUDED_DIRS:
        assert (ROOT / rel).is_dir(), rel


def test_D2_control_a_planted_claim_word_is_caught(tmp_path):
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs" / "X.md").write_text("plain words\nthis leaf is kernel" + "-verified on main\n"
                                            "a kernel" + "-checkable shape\n", encoding="utf-8")
    hits = list(claim_lines(tmp_path, ["docs/X.md"]))
    assert [(rel, i) for rel, i, _ in hits] == [("docs/X.md", 2), ("docs/X.md", 3)]
    allowed = (("docs/X.md", "a kernel" + "-checkable shape", "a planted allowed context"),)
    assert [(rel, i) for rel, i, _ in stray(hits, allowed)] == [("docs/X.md", 2)]


def test_D2_control_capital_verified_is_word_bounded_and_case_sensitive(tmp_path):
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs" / "V.md").write_text("RH " + "VERIFIED IN A BOX\nan UN" + "VERIFIED reading\n"
                                            "a verified count\n", encoding="utf-8")
    assert [(rel, i) for rel, i, _ in claim_lines(tmp_path, ["docs/V.md"])] == [("docs/V.md", 1)]


# ---------------------------------------------------------------- D-3 README points to TRUST.md (bb's Q-3)

def test_D3_readme_points_to_trust_md_in_one_line_with_no_claim_word():
    lines = [ln for ln in (ROOT / "README.md").read_text(encoding="utf-8").splitlines() if "docs/TRUST.md" in ln]
    assert len(lines) == 1, lines
    assert not is_claim(lines[0]), lines[0]
