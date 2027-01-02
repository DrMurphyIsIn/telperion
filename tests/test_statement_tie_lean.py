"""Step 5 Task 6, in a real Lean env: the semantic theorem tie.

`mission freeze --fingerprints` records each node's statement fingerprint, computed by Lean from the statement file
(type mode for a `theorem` statement, value mode for a `def … : Prop` one), and for a post-cutoff node
`mission checks-record` and the gate require the checked theorem's fingerprint to EQUAL it.

- `test_freeze_fingerprints_*`: the real `freeze --fingerprints` agrees with the artifact theorem's type-mode
  fingerprint, for a theorem-form and a def-form statement alike.
- `test_evasion_*`: the five ways step 4's final re-review ("Residual round", final-rereview.md) fooled the gate's
  SYNTACTIC resolver (`guard_anchors.resolve_theorem`) into naming a decoy helper. Each artifact still fools the
  resolver (asserted, so the test documents the evasion), the honest operator fingerprints the declaration the resolver
  names (the decoy, whose type differs), and `checks-record` REFUSES it by fingerprint inequality. The probe and closure
  JSONs are synthetic, bound to the real fingerprint run's `olean_sha256`; the fingerprint JSON is the real
  `telperion fingerprint --json` output.
- `test_lean_e2e_*`: the whole statement-first flow with every check real: freeze --fingerprints, the probe, the
  fingerprint and the closure audit on the compiled artifact, checks-record, the deviations read-back and the grant.

Every artifact is compiled with the PINNED `lean` into a private temp dir (no lake), as the fingerprint's own body
compile does (`fingerprint._compile_body`), and replayed from there.

K-5 K5-3b (D-K5-1 (a); bb bba79e67, b-4): a new [checks] record comes only from `telperion check-built --json`. The
three old commands stay and every assertion about their own output stays; only the record step moved: each test runs
`check-built --json` on the same compiled module beside them and records from that (`_check_built_json`,
`_checks_record`). These four call sites were moved by READING; the twelve tests of this file had NOT been run since
the change when it was committed, and are twelve named rows of the K-5 Lean block (a failure there stops the merge).
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from telperion.cli import main  # noqa: E402
from telperion.confine import InputKind  # noqa: E402  (B-2c2: the kind of each fingerprint run's text)
from telperion.missions.registry import load_campaign  # noqa: E402
from telperion.missions.schema import (  # noqa: E402
    Author, MissionManifest, Node, Proof, Readback, load_node, save_manifest, save_node,
)
from telperion.missions.statements import statement_path, write_statement  # noqa: E402

LEAN_ENV = os.environ.get("TELPERION_LEAN_ENV")
lean = pytest.mark.skipif(not LEAN_ENV, reason="TELPERION_LEAN_ENV not set (built Mathlib project)")
pytestmark = lean

ART_MODULE = "TpTieArt"
STATEMENT = "theorem main_thm : 1 + 1 = 2"
DECOY = "theorem Helper.main_thm (n : Nat) (h : n = 0) : n = n := rfl\n"

#: The five evasions of final-rereview.md's "Residual round", each with the decoy declared first. In every one, Lean
#: declares only the decoy `Helper.main_thm` (and harmless defs); the text `theorem main_thm : 1 + 1 = 2 := by rfl`
#: that the resolver reads as the node's theorem is inside a string, a name, after `#exit` or in a quotation.
EVASIONS = {
    # s! interpolation of a string term: Python pairs `"{"` and `"}"`, Lean reads one string inside `{…}`
    "s_interpolation": DECOY + 'def s : String := s!"{"\nnamespace Helper\ntheorem main_thm : 1 + 1 = 2 := '
                               'by rfl\n"}"\n',
    # a quote inside a `«»` name opens a Python string that the declaration text then sits outside of
    "quote_in_guillemets": DECOY + 'def «"» : String := "\nnamespace Helper\ntheorem main_thm : 1 + 1 = 2 := by rfl\n"'
                                   '\ndef «"x» := 0\n',
    # the whole declaration is a `«»` name
    "declaration_in_guillemets": DECOY + "namespace Helper\ndef «theorem main_thm : 1 + 1 = 2 := by rfl» : Nat := 0\n"
                                         "end Helper\n",
    # Lean stops reading at `#exit`
    "exit": DECOY + "#exit\nnamespace Helper\ntheorem main_thm : 1 + 1 = 2 := by rfl\nend Helper\n",
    # a `(command| …)` syntax quotation
    "command_quotation": "import Lean\n" + DECOY + "namespace Helper\ndef q : Lean.MacroM Lean.Syntax := "
                                                   "`(command| theorem main_thm : 1 + 1 = 2 := by rfl)\nend Helper\n",
}
HONEST = "theorem main_thm : 1 + 1 = 2 := by rfl\n"

AUTHOR = ("author@example.test", "author-session")
AUDITOR = ("auditor@example.test", "auditor-session")
DEVIATIONS_AUDITOR = ("deviations-auditor@example.test", "deviations-auditor-session")
GATE = ("gate@example.test", "gate-session")
READBACK_TEXT = ("read-back of Demo.ck: the formal statement says, in Lean, that every natural number n satisfies "
                 "n + 0 = n, a universally quantified identity over the naturals with no hypotheses at all.")


@pytest.fixture(scope="module", autouse=True)
def _manifest():
    from lean_env import session_trusted_manifest
    return session_trusted_manifest(LEAN_ENV)


def _compile(text: str, lib: Path, module: str = ART_MODULE) -> Path:
    """Compile `text` as `module` with the pinned lean (no lake) into `lib/build`; return that olean dir. Raises
    ValueError (the compile's own output) when it does not compile."""
    from telperion.checks.fingerprint import _compile_body
    from telperion.checks.lean_replay import DEFAULT_MEMORY_MB, default_wrapper, pinned_env
    pinned = pinned_env(LEAN_ENV)
    lib.mkdir(parents=True)
    _compile_body(text, module, lib, list(pinned.entries), default_wrapper(), pinned.lean, 1800, DEFAULT_MEMORY_MB)
    return lib / "build"


def _compile_module(text: str, lib: Path, module: str) -> Path:
    """Compile `text` as the (dotted) `module` with the pinned lean (no lake) into `lib/build/<A>/<B>.olean`."""
    from telperion.checks.lean_replay import DEFAULT_MEMORY_MB, default_wrapper, pinned_env
    from telperion.checks.lean_run import run_lean
    pinned = pinned_env(LEAN_ENV)
    rel = Path(*module.split("."))
    src, out = lib / "src" / rel.with_suffix(".lean"), lib / "build" / rel.with_suffix(".olean")
    src.parent.mkdir(parents=True)
    out.parent.mkdir(parents=True)
    src.write_text(text, encoding="utf-8")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    rc, log = run_lean([*default_wrapper(), "env", f"LEAN_PATH={os.pathsep.join(pinned.entries)}", pinned.lean,
                        f"--memory={DEFAULT_MEMORY_MB}", "-R", str(lib / "src"), "-o", str(out), str(src)],
                       lib, 1800, env=env)
    assert rc == 0 and out.is_file(), log
    return lib / "build"


def _campaign(mroot: Path, statement: str, artifact: str) -> Path:
    """Campaign `demo`, node `Demo.ck` (slug Demo_ck): post-cutoff, an [author], an independent read-back, the
    statement file, and the artifact `proof/Demo_ck.lean` linked."""
    root = mroot / "demo"
    (root / "nodes").mkdir(parents=True)
    manifest = MissionManifest(name="Demo.ck", title="Demo Campaign", description="synthetic", goal_node="Demo_ck",
                               environment_toolchain="leanprover/lean4:v4.35.0",
                               environment_mathlib_rev="v4.35.0", sources=())
    save_manifest(manifest, root / "mission.toml")
    node = Node(name="Demo.ck", title="node awaiting grant", kind="lemma", status="open", depends_on=(),
                statement_module="Statements.Demo_ck",
                proof=Proof(artifact="proof/Demo_ck.lean", artifact_kind="lean_module", via="direct",
                            closure_clean=False),
                readback=Readback(text=READBACK_TEXT, auditor="test-auditor", date="2026-10-30"),
                author=Author(identity=AUTHOR[0], session=AUTHOR[1], date="2026-10-30"),
                created="2026-10-30", updated="2026-10-30")
    save_node(node, root / "nodes" / "Demo_ck.toml")
    write_statement(root, node, statement, manifest)
    art = root / "proof" / "Demo_ck.lean"
    art.parent.mkdir(parents=True)
    art.write_text(artifact, encoding="utf-8")
    return root


def _fingerprint_json(capsys, olean_dir: Path, target: str, art: Path) -> dict:
    """The real `telperion fingerprint --json` of `target` in the compiled artifact module."""
    capsys.readouterr()
    rc = main(["fingerprint", "--project", str(olean_dir), "--olean-dir", str(olean_dir), "--import", ART_MODULE,
               "--target", target, "--file", str(art), "--json"])
    out = capsys.readouterr().out
    assert rc == 0, out
    return json.loads(out)


def _synthetic_probe_and_closure(tmp_path: Path, fp: dict, target: str, art: Path) -> dict:
    """PROBE_ONLY and an isolated closure PASS, bound to the fingerprint run's closure and the artifact's source."""
    from telperion.closure_audit import AuditResult, TargetInfo
    cur = hashlib.sha256(art.read_bytes()).hexdigest()
    probe = {"verdict": "PROBE_ONLY", "detail": "synthetic", "olean_sha256": fp["olean_sha256"],
             "olean_closure": fp["olean_closure"], "axioms": fp["axioms"], "module": ART_MODULE, "theorem": target,
             "source_sha256": cur}
    closure = json.loads(AuditResult(verdict="PASS", lean_exit_code=0, targets=[
        TargetInfo(name=target, kind="theorem", statement="", axioms=list(fp["axioms"]))]).to_json())
    closure.update(isolated=True, olean_sha256=fp["olean_sha256"], olean_closure=fp["olean_closure"])
    paths = {}
    for name, doc in (("probe", probe), ("closure", closure), ("fp", fp)):
        paths[name] = tmp_path / f"{name}.json"
        paths[name].write_text(json.dumps(doc) + "\n")
    return paths


def _check_built_json(capsys, tmp_path: Path, olean_dir: Path, target: str, art: Path) -> Path:
    """K5-3b: the real `telperion check-built --json` of `target` in the compiled artifact module, written to a file.
    Exit 0 (passing) or 13 (not passing, e.g. PROBE_ONLY); anything else is this test's failure."""
    capsys.readouterr()
    rc = main(["check-built", "--project", str(olean_dir), "--olean-dir", str(olean_dir), "--import", ART_MODULE,
               "--theorem", target, "--file", str(art), "--json"])
    cap = capsys.readouterr()                         # K5-EFIX: a refusal's reason is on stderr only (K-5 E10-E12)
    out = cap.out
    assert rc in (0, 13), (rc, out, cap.err[-2000:])
    path = tmp_path / "check.json"
    path.write_text(out)
    return path


def _checks_record(mroot: Path, check_json: Path, *extra: str) -> int:
    """K5-3b: `mission checks-record --check-json`, the only form that writes a new record."""
    return main(["mission", "--missions-root", str(mroot), "checks-record", "Demo_ck", "--campaign", "demo",
                 "--check-json", str(check_json), *extra])


@pytest.fixture(scope="module")
def frozen_statement():
    """The statement's fingerprint and trusted env as `mission freeze --fingerprints` computes them (statement file
    text, type mode, the module's own declarations listed)."""
    from telperion.checks.fingerprint import run_statement_fingerprint
    fps = run_statement_fingerprint(Path(LEAN_ENV), "-- statement\n" + STATEMENT + " := by sorry\n", "main_thm",
                                    mode="type", input_kind=InputKind.OWN)
    assert fps.declared == {"theorem": ["main_thm"], "propdef": [], "other": []}
    assert fps.ranges == {"main_thm": (2, 0)}
    return fps["main_thm"], fps.trusted_env_sha256


@pytest.fixture(scope="module")
def frozen_statement_fp(frozen_statement):
    return frozen_statement[0]


def _freeze_with(root: Path, frozen_statement) -> None:
    from telperion.missions.process import StatementFingerprints, freeze
    fp, env = frozen_statement
    freeze(root, identity=GATE[0], session=GATE[1], date="2026-10-30",
           fingerprints=StatementFingerprints({"Demo_ck": fp}, env))


def _load_freeze(root: Path) -> dict:
    import tomllib
    return tomllib.loads((root / "FREEZE.toml").read_text())


def _freeze_own(mroot: Path, **kw) -> dict:
    """B-2c2, Q-5 (a): `mission freeze --fingerprints` at the process level. The CLI passes FOREIGN (a campaign;
    entry 109), which the door refuses only where no bwrap is present (the refusal row below plants that absence;
    whether a FOREIGN freeze builds where bwrap is present is not read here); these rows write their own campaign
    text, which is OWN, so the statement tie stays on real Lean. What this drops is the CLI's printed lines and its
    args-to-kwargs wiring only (tests/test_tb2c2.py's K-2 and C rows, and the refusal row below, hold those).
    B-2c2 fix 1: after the freeze, cmd_mission_freeze prints three lines (the frozen line, the fingerprints note,
    the commit advice) and then writes the DEVIATIONS.md template if it is missing; the helper takes that one
    write too, which a later grant needs (the e2e row's deviations-readback)."""
    import datetime
    from telperion.missions.process import compute_statement_fingerprints, freeze, write_deviations_template_if_missing
    root = mroot / "demo"
    fps = compute_statement_fingerprints(root, input_kind=InputKind.OWN, **kw)
    doc = freeze(root, identity=GATE[0], session=GATE[1], date=datetime.date.today().isoformat(),
                 fingerprints=fps)
    write_deviations_template_if_missing(root)
    return doc


# ---------------------------------------------------------------------------------------------------------------
# freeze --fingerprints, real
# ---------------------------------------------------------------------------------------------------------------

@pytest.mark.lean
def test_freeze_fingerprints_agree_with_the_artifact_theorem(tmp_path, capsys, frozen_statement_fp):
    """A theorem-form statement (type mode) and a def-form one (value mode) of the same proposition get the same
    frozen fingerprint, which is the honest artifact theorem's type-mode fingerprint."""
    mroot = tmp_path / "missions"
    root = _campaign(mroot, STATEMENT, HONEST)
    manifest = load_campaign(root).manifest
    other = Node(name="Demo.def", title="def-form statement", kind="lemma", status="draft", depends_on=(),
                 statement_module="Statements.Demo_def")
    save_node(other, root / "nodes" / "Demo_def.toml")
    write_statement(root, other, "def StmtDef : Prop := 1 + 1 = 2", manifest)
    assert "def StmtDef : Prop := 1 + 1 = 2" in statement_path(root, other).read_text()

    _freeze_own(mroot)
    doc = _load_freeze(root)
    assert len(doc["fingerprints"]) == 2
    fps = doc["fingerprints"]
    olean_dir = _compile(HONEST, tmp_path / "lib")
    art_fp = _fingerprint_json(capsys, olean_dir, "main_thm", root / "proof" / "Demo_ck.lean")
    assert fps == {"Demo_ck": art_fp["fingerprints"]["main_thm"], "Demo_def": art_fp["fingerprints"]["main_thm"]}
    assert fps["Demo_ck"] == frozen_statement_fp
    # fix round 1 (M2): the freeze names the trusted env, and so does the artifact's fingerprint JSON
    assert doc["fingerprints_env"] == art_fp["trusted_env_sha256"] and len(doc["fingerprints_env"]) == 64


@pytest.mark.lean
def test_freeze_fingerprints_refuses_a_statement_it_cannot_fingerprint(tmp_path, capsys):
    """A statement Lean refuses to fingerprint (a `sorry` in the statement itself) fails the whole freeze, which
    writes nothing."""
    mroot = tmp_path / "missions"
    _campaign(mroot, "import Mathlib\n\ntheorem main_thm : (sorry : ℕ) = 0", HONEST)
    with pytest.raises(ValueError) as e:
        _freeze_own(mroot)
    assert "sorry" in str(e.value) and "'Demo_ck'" in str(e.value), e.value
    assert not (mroot / "demo" / "FREEZE.toml").exists()


@pytest.mark.lean
def test_freeze_fingerprints_foreign_is_refused_by_the_door(tmp_path, capsys, monkeypatch):
    """B-2c2 (Q-5 (a)): the CLI passes FOREIGN, and a FOREIGN freeze builds only in the Linux confinement. rc 2, one
    "freeze refused:" line, nothing frozen (q-a). Which refusal depends on the env and the host (fix 2, bb's (A')):
    the door's setup checks the trusted env's lake-manifest.json before any confined run (verify._check_manifest),
    so an env with a listed package that has no build under .lake/packages is refused first, F-ROOT "built" (as
    lean-checks' cache-built Mathlib env was, at 6e05b9d1); past that, on Linux, F-NOBACKEND, with the door's bwrap
    path planted absent (lean-checks' ubuntu-latest image holds an unpinned /usr/bin/bwrap); on macOS, F-MAC. The
    row allows exactly those three lines, each built from the door's own fixed texts, and prints which it read and,
    for F-ROOT, the names of the listed packages with no build dir. Whether a FOREIGN freeze builds is not read."""
    from telperion import confine as C
    from telperion import verify as V
    monkeypatch.setattr(C, "BWRAP", tmp_path / "no_bwrap")
    mroot = tmp_path / "missions"
    root = _campaign(mroot, STATEMENT, HONEST)
    rc = main(["mission", "--missions-root", str(mroot), "freeze", "demo", "--identity", GATE[0],
               "--session", GATE[1], "--fingerprints", "--trusted-env", str(LEAN_ENV)])
    out = capsys.readouterr().out
    lines = {
        "F-ROOT": "freeze refused: ConfineRefused: F-ROOT: " + C.REFUSAL["F-ROOT"].format(
            name="lake-manifest", why=V._MANIFEST_WHY["built"]),
        "F-NOBACKEND": "freeze refused: ConfineRefused: F-NOBACKEND: " + C.REFUSAL["F-NOBACKEND"].format(
            what="the bubblewrap package is not installed"),
        "F-MAC": "freeze refused: ConfineRefused: F-MAC: " + C.REFUSAL["F-MAC"],
    }
    got = out.strip().splitlines()
    code = next((k for k, v in lines.items() if got == [v]), None)
    with capsys.disabled():
        print(f"\nrefusal row read: {code}")
        if code == "F-ROOT":
            env = Path(LEAN_ENV)
            pkgs = json.loads((env / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
            unbuilt = sorted(p["name"] for p in pkgs if isinstance(p, dict) and isinstance(p.get("name"), str)
                             and not (env / ".lake" / "packages" / p["name"] / ".lake" / "build" / "lib"
                                      / "lean").is_dir())
            print(f"refusal row read: listed packages with no build dir: {unbuilt}")
    assert rc == 2 and code is not None, out
    assert not (root / "FREEZE.toml").exists()


# Fix round 1 (Ruling 18, I1): the freeze picks the statement constant SEMANTICALLY, with a textual backstop.
#: The review's attack chain: the statement file declares `A.main : 1 = 1`, while the text after `#exit` (what the
#: gate's needle is read from) says `1 = 2`; the artifact proves `A.main : 1 = 1` and hides the needle after `#exit`.
CHAIN_STATEMENT = ("namespace A\ntheorem main : 1 = 1 := by sorry\nend A\n#exit\nnamespace A\n"
                   "theorem main : 1 = 2")
CHAIN_ARTIFACT = ("namespace A\ntheorem main : 1 = 1 := rfl\nend A\n#exit\nnamespace A\n"
                  "theorem main : 1 = 2 := by rfl\nend A\n")


@pytest.mark.lean
def test_attack_chain_refused_at_the_freeze(tmp_path, capsys):
    from telperion.missions import judge
    mroot = tmp_path / "missions"
    root = _campaign(mroot, CHAIN_STATEMENT, CHAIN_ARTIFACT)
    stmt = statement_path(root, load_node(root / "nodes" / "Demo_ck.toml")).read_text()
    assert judge._guard_anchors().resolve_theorem(CHAIN_ARTIFACT, stmt) == "A.main"   # the name tie alone: fooled
    with pytest.raises(ValueError, match="`#` command"):
        _freeze_own(mroot)
    assert not (root / "FREEZE.toml").exists()


#: Fix round 2 (Ruling 19): the re-review's bypasses, a declaration GENERATOR (`alias main := Nat.zero_le`, a real
#: theorem `main` stating `∀ n, 0 ≤ n`) plus a textual `theorem main` stating something FALSE that Lean never
#: elaborates: hidden in an `s!` interpolation, or swallowed by an `elab` command. Both compile; both used to freeze
#: the alias's fingerprint while the gate read the false text. The whitelist grammar refuses both at the freeze.
GENERATOR_BYPASSES = {
    "alias_s_interpolation": ('import Mathlib\nalias main := Nat.zero_le\ndef s : String := s!"{"\n'
                              'theorem main : ∀ n : ℕ, n = n + 1 := by sorry -- "}"\n'),
    "alias_elab_swallow": ('import Mathlib\nalias main := Nat.zero_le\nelab "ignore" c:command : command => pure ()\n'
                           "ignore theorem main : ∀ n : ℕ, n = n + 1 := by sorry\n"),
}


@pytest.mark.lean
@pytest.mark.parametrize("case", sorted(GENERATOR_BYPASSES))
def test_generator_bypass_refused_at_the_freeze(tmp_path, capsys, case):
    from telperion.missions import judge
    from telperion.missions.process import statement_target_of_text
    text = GENERATOR_BYPASSES[case]
    # the bypass is real Lean: it compiles, and Lean declares exactly one theorem `main` (the alias)
    from telperion.checks.fingerprint import run_statement_fingerprint
    fps = run_statement_fingerprint(Path(LEAN_ENV), text, "main", mode="type", input_kind=InputKind.OWN)
    assert fps.declared["theorem"] == ["main"]
    # part 2's binding sees it too: Lean records `main` on the alias's line 2, not the textual theorem's line 4
    assert fps.ranges["main"] == (2, 0)
    # and the gate's reader sees the false text as the statement
    assert judge._guard_anchors().statement_decl(text)[1].startswith("theorem main : ∀ n : ℕ, n = n + 1")
    mroot = tmp_path / "missions"
    root = _campaign(mroot, text, HONEST)
    with pytest.raises(ValueError, match="string literal"):
        _freeze_own(mroot)
    assert not (root / "FREEZE.toml").exists()
    with pytest.raises(ValueError, match="string literal"):
        statement_target_of_text(judge._guard_anchors(), text, "Demo_ck")


@pytest.mark.lean
def test_statement_lean_reads_differently_is_refused_at_the_freeze(tmp_path, capsys):
    """The step-4 `s!` desync on a statement file: the only `theorem` the text shows is inside an interpolation, so
    Lean declares no theorem. Fix round 1 refused it semantically ("target not found"); since fix round 2 the grammar
    refuses it first (no string literal at all)."""
    mroot = tmp_path / "missions"
    root = _campaign(mroot, 'def s : String := s!"{"\ntheorem main_thm : 1 + 1 = 2 := by sorry\n"}"', HONEST)
    with pytest.raises(ValueError, match="string literal"):
        _freeze_own(mroot)
    assert not (root / "FREEZE.toml").exists()


@pytest.mark.lean
def test_honest_statement_with_supporting_definitions_freezes(tmp_path, capsys):
    """The grammar's supporting declarations, in real Lean: a structure (whose `mk.injEq`/`mk.inj`/... are its own),
    an inductive, a class and a definition with a term proof inside are all accounted for, a doc comment on a
    SUPPORTING definition is fine, and the one statement theorem is what is frozen. (Since fix round 3 a supporting
    definition may not use `by`.)"""
    stmt = ("import Mathlib\nuniverse u\nopen scoped Real\nstructure Box where\n  val : ℕ\ninductive Col\n  | red\n"
            "  | blue\nclass HasX (α : Type u) where\n  x : α\n/-- five, below six -/\n"
            "def five : Fin 6 := ⟨5, Nat.lt_succ_self 5⟩\ntheorem main_thm : 1 + 1 = 2")
    mroot = tmp_path / "missions"
    root = _campaign(mroot, stmt, HONEST)
    _freeze_own(mroot)
    assert len(_load_freeze(root)["fingerprints"]) == 1
    assert len(_load_freeze(root)["fingerprints"]["Demo_ck"]) == 64
    from telperion.checks.fingerprint import run_statement_fingerprint
    text = statement_path(root, load_node(root / "nodes" / "Demo_ck.toml")).read_text()
    fps = run_statement_fingerprint(Path(LEAN_ENV), text, "main_thm", mode="type", input_kind=InputKind.OWN)
    line = text.split("\n").index("theorem main_thm : 1 + 1 = 2 := by sorry") + 1
    assert fps.ranges["main_thm"] == (line, 0) and fps.ranges["Box"][0] < line


@pytest.mark.lean
def test_doc_comment_on_the_statement_refused_at_the_freeze(tmp_path, capsys):
    """Fix round 3 (R4), in real Lean: Lean records the statement's range from its doc comment (the modifiers), not
    from the `theorem` line, so a doc comment on the statement is refused at the freeze with a clear message."""
    from telperion.checks.fingerprint import run_statement_fingerprint
    text = "import Mathlib\n/-- the statement -/\ntheorem main_thm : 1 + 1 = 2 := by sorry\n"
    fps = run_statement_fingerprint(Path(LEAN_ENV), text, "main_thm", mode="type", input_kind=InputKind.OWN)
    assert fps.ranges["main_thm"] == (2, 0)                    # the doc comment's line, not the theorem's line 3
    mroot = tmp_path / "missions"
    root = _campaign(mroot, "import Mathlib\n/-- the statement -/\ntheorem main_thm : 1 + 1 = 2", HONEST)
    with pytest.raises(ValueError, match="move the docstring to a comment"):
        _freeze_own(mroot)
    assert not (root / "FREEZE.toml").exists()


@pytest.mark.lean
def test_project_import_is_hashed_and_unfolded(tmp_path, capsys, frozen_statement_fp):
    """Fix round 3 (Ruling 20): a statement importing a campaign definitions module. The freeze records the module's
    source sha256 in [imports], and the fingerprint unfolds its definition (non-library), so it equals the
    fingerprint of the statement written out."""
    mroot = tmp_path / "missions"
    root = _campaign(mroot, "import Mathlib\nimport Statements.TieDefs\ntheorem main_thm : two = 2", HONEST)
    defs = root / "lean" / "Statements" / "TieDefs.lean"
    defs.write_text("import Mathlib\ndef two : ℕ := 1 + 1\n", encoding="utf-8")
    olean_dir = _compile_module(defs.read_text(), tmp_path / "defs", "Statements.TieDefs")
    _freeze_own(mroot, untrusted_paths=[olean_dir])
    doc = _load_freeze(root)
    assert doc["imports"] == {"Statements.TieDefs": hashlib.sha256(defs.read_bytes()).hexdigest()}
    assert doc["fingerprints"]["Demo_ck"] == frozen_statement_fp     # `two = 2` unfolds to `1 + 1 = 2`


@pytest.mark.lean
def test_decoy_stating_the_frozen_proposition_is_accepted(tmp_path, capsys, frozen_statement, frozen_statement_fp):
    """Fix round 1 (M4): the boundary of the tie, pinned. A declaration that STATES the frozen proposition is as good
    as any other, by design, even when the resolver found it through an evasion: it proves the statement."""
    from telperion.missions import judge
    text = ("theorem Helper.main_thm : 1 + 1 = 2 := rfl\n#exit\nnamespace Helper\n"
            "theorem main_thm : 1 + 1 = 2 := by rfl\nend Helper\n")
    mroot = tmp_path / "missions"
    root = _campaign(mroot, STATEMENT, text)
    art = root / "proof" / "Demo_ck.lean"
    assert judge._guard_anchors().resolve_theorem(text, statement_path(root, load_node(
        root / "nodes" / "Demo_ck.toml")).read_text()) == "Helper.main_thm"
    _freeze_with(root, frozen_statement)
    olean_dir = _compile(text, tmp_path / "lib")
    fp = _fingerprint_json(capsys, olean_dir, "Helper.main_thm", art)
    assert fp["fingerprints"]["Helper.main_thm"] == frozen_statement_fp
    paths = _synthetic_probe_and_closure(tmp_path, fp, "Helper.main_thm", art)
    assert {"probe", "closure", "fp"} <= set(paths)                  # the three commands' JSONs, kept (not recorded)
    check = _check_built_json(capsys, tmp_path, olean_dir, "Helper.main_thm", art)
    assert _checks_record(mroot, check, "--note", "signoff: test") == 0, capsys.readouterr().err


# ---------------------------------------------------------------------------------------------------------------
# The five evasions, each REFUSED at checks-record by fingerprint inequality
# ---------------------------------------------------------------------------------------------------------------

@pytest.mark.lean
@pytest.mark.parametrize("case", sorted(EVASIONS))
def test_evasion_refused_by_fingerprint_inequality(tmp_path, capsys, case, frozen_statement, frozen_statement_fp):
    from telperion.missions import judge
    text = EVASIONS[case]
    mroot = tmp_path / "missions"
    root = _campaign(mroot, STATEMENT, text)
    art = root / "proof" / "Demo_ck.lean"
    # the syntactic resolver is still fooled: it names the decoy (what the name tie alone would accept)
    assert judge._guard_anchors().resolve_theorem(text, statement_path(root, load_node(
        root / "nodes" / "Demo_ck.toml")).read_text()) == "Helper.main_thm"
    _freeze_with(root, frozen_statement)

    try:
        olean_dir = _compile(text, tmp_path / "lib")
    except ValueError as exc:                     # documented outcome: the artifact does not compile at all
        pytest.fail(f"evasion {case} did not compile, so it cannot reach checks-record: {exc}")
    fp = _fingerprint_json(capsys, olean_dir, "Helper.main_thm", art)
    assert fp["fingerprints"]["Helper.main_thm"] != frozen_statement_fp
    paths = _synthetic_probe_and_closure(tmp_path, fp, "Helper.main_thm", art)
    assert {"probe", "closure", "fp"} <= set(paths)                  # the three commands' JSONs, kept (not recorded)
    check = _check_built_json(capsys, tmp_path, olean_dir, "Helper.main_thm", art)
    assert _checks_record(mroot, check, "--note", "signoff: test") == 2
    err = capsys.readouterr().err
    assert "statement fingerprint mismatch" in err, err
    assert load_node(root / "nodes" / "Demo_ck.toml").checks is None


@pytest.mark.lean
def test_honest_artifact_passes_the_fingerprint_tie(tmp_path, capsys, frozen_statement, frozen_statement_fp):
    """The control for the evasions: the same campaign with an honest artifact records (synthetic probe/closure)."""
    mroot = tmp_path / "missions"
    root = _campaign(mroot, STATEMENT, HONEST)
    art = root / "proof" / "Demo_ck.lean"
    _freeze_with(root, frozen_statement)
    olean_dir = _compile(HONEST, tmp_path / "lib")
    fp = _fingerprint_json(capsys, olean_dir, "main_thm", art)
    assert fp["fingerprints"]["main_thm"] == frozen_statement_fp
    paths = _synthetic_probe_and_closure(tmp_path, fp, "main_thm", art)
    assert {"probe", "closure", "fp"} <= set(paths)                  # the three commands' JSONs, kept (not recorded)
    check = _check_built_json(capsys, tmp_path, olean_dir, "main_thm", art)
    assert _checks_record(mroot, check, "--note", "signoff: test") == 0, capsys.readouterr().err
    assert load_node(root / "nodes" / "Demo_ck.toml").checks.statement_fingerprint == frozen_statement_fp


# ---------------------------------------------------------------------------------------------------------------
# The statement-first flow with every check real
# ---------------------------------------------------------------------------------------------------------------

def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
                   check=True, capture_output=True)


@pytest.mark.lean
def test_lean_e2e_freeze_checks_and_grant(tmp_path, capsys):
    mroot = tmp_path / "missions"
    croot = mroot / "demo"
    (croot / "nodes").mkdir(parents=True)
    save_manifest(MissionManifest(name="Demo.ck", title="Demo Campaign", description="synthetic",
                                  goal_node="Demo_ck", environment_toolchain="leanprover/lean4:v4.35.0",
                                  environment_mathlib_rev="v4.35.0", sources=()), croot / "mission.toml")

    def cli(*args: str) -> int:
        return main(["mission", "--missions-root", str(mroot), *args])

    stmt = "import Mathlib\n\ntheorem lemma_ck : ∀ n : ℕ, n + 0 = n"
    assert cli("add", "demo", "Demo.ck", "--title", "node awaiting grant", "--kind", "lemma", "--statement", stmt,
               "--identity", AUTHOR[0], "--session", AUTHOR[1]) == 0
    assert cli("audit", "Demo_ck", "--campaign", "demo", "--text", READBACK_TEXT, "--identity", AUDITOR[0],
               "--session", AUDITOR[1]) == 0
    art = croot / "proof" / "Demo_ck.lean"
    art.parent.mkdir(parents=True)
    artifact = "import Mathlib\n\ntheorem lemma_ck : ∀ n : ℕ, n + 0 = n := fun n => rfl\n"
    art.write_text(artifact, encoding="utf-8")
    assert cli("link", "Demo_ck", "--campaign", "demo", "--artifact", "proof/Demo_ck.lean", "--kind",
               "lean_module", "--via", "direct") == 0

    # freeze --fingerprints (real Lean), committed; at the process level with OWN (B-2c2, Q-5 (a))
    _freeze_own(mroot)
    frozen = _load_freeze(croot)["fingerprints"]["Demo_ck"]
    frozen_env = _load_freeze(croot)["fingerprints_env"]
    subprocess.run(["git", "-C", str(croot), "init", "-q"], check=True, capture_output=True)
    _git(croot, "add", "-A")
    _git(croot, "commit", "-q", "-m", "freeze")

    # the three checks, real, on the compiled artifact
    olean_dir = _compile(artifact, tmp_path / "lib")
    common = ["--project", str(olean_dir), "--olean-dir", str(olean_dir)]
    capsys.readouterr()
    main(["probe-negation", *common, "--module", ART_MODULE, "--theorem", "lemma_ck", "--file", str(art), "--json"])
    probe = capsys.readouterr().out
    fp = _fingerprint_json(capsys, olean_dir, "lemma_ck", art)
    assert fp["fingerprints"]["lemma_ck"] == frozen and fp["trusted_env_sha256"] == frozen_env
    closure_json = tmp_path / "closure.json"
    rc = main(["audit-closure", *common, "--import", ART_MODULE, "--target", "lemma_ck", "--json", str(closure_json)])
    assert rc == 0, capsys.readouterr().out
    paths = {"probe": tmp_path / "probe.json", "fp": tmp_path / "fp.json", "closure": closure_json}
    paths["probe"].write_text(probe)
    paths["fp"].write_text(json.dumps(fp))
    assert json.loads(probe)["verdict"] == "PROBE_ONLY", probe
    capsys.readouterr()
    check = _check_built_json(capsys, tmp_path, olean_dir, "lemma_ck", art)
    rc = _checks_record(mroot, check, "--note", "signoff: bb read the statement")
    assert rc == 0, capsys.readouterr()

    assert cli("deviations-readback", "demo", "--identity", DEVIATIONS_AUDITOR[0], "--session",
               DEVIATIONS_AUDITOR[1]) == 0
    capsys.readouterr()
    rc = cli("grant", "Demo_ck", "--campaign", "demo", "--identity", GATE[0], "--session", GATE[1])
    out = capsys.readouterr().out
    assert rc == 0, out
    node = load_node(croot / "nodes" / "Demo_ck.toml")
    assert node.status == "proved" and node.grant.checks_required is True
    from telperion.missions.provenance import GATE_VERSION
    assert node.grant.gate_version == GATE_VERSION == "2026-12-08.1"          # K5-3b (Q-d)
    assert node.checks.statement_fingerprint == frozen and node.checks.closure_isolated is True
    shutil.rmtree(tmp_path / "lib", ignore_errors=True)
