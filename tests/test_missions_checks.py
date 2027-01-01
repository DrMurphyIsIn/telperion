"""The `[checks]` record, `checks_problem`, the grant gate, and `mission checks-record`.

Spec 5.2 grant rule: no node is granted unless the negation probe passes (or is
`probe-only` with a reviewer's sign-off) and the closure audit is clean; the statement
fingerprint is recorded. Only nodes created on or after the cutoff (2026-10-28) are gated,
and a node with no `created` date is gated too (Ruling 2, fail-closed). The verdicts are
read from the JSON the checks themselves print, never from flags; the probe and
fingerprint JSONs must name the same replayed olean closure (Ruling 9).
"""
from __future__ import annotations

import dataclasses
import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from telperion.cli import main  # noqa: E402
from telperion.closure_audit import AuditResult, TargetInfo  # noqa: E402
from telperion.missions.process import (  # noqa: E402
    DEVIATIONS_TEMPLATE, deviations_path, deviations_readback_path, freeze, freeze_path,
    write_deviations_readback,
)
from telperion.missions.registry import load_campaign  # noqa: E402
from telperion.missions.schema import (  # noqa: E402
    Author, ChecksRecord, MissionManifest, Node, Proof, Readback, SchemaError,
    load_node, save_manifest, save_node,
)
from telperion.missions.statements import write_statement  # noqa: E402
from telperion.missions.verify import GateError, grant_status  # noqa: E402

# K5-3b (bb m-4): the digests, and the one helper that builds a check JSON, live in tests/k5_check_fixtures.py. A new
# [checks] record is written only from `telperion check-built --json` (D-K5-1 (a)); `_write_jsons` and `_record` stay
# for the tests that show the three-JSON form refused (exit 10).
from k5_check_fixtures import FP_ENV, FPRINT, OLEAN, SIGNOFF, check_doc, check_record, entry  # noqa: E402
from telperion.confine import InputKind  # B-2b: the kind of each call's text (RED v0.3 group I)


def _fps(fps: dict, env: str = FP_ENV):
    """Statement fingerprints as `process.compute_statement_fingerprints` returns them, with their trusted env."""
    from telperion.missions.process import StatementFingerprints
    return StatementFingerprints(fps, env)


#: The fixtures' frozen statement fingerprints (FREEZE.toml [fingerprints]; step 5 Task 6).
FROZEN_FP = _fps({"Demo_ck": FPRINT})


def _rec(art_sha: str, *, probe: str = "WITNESSED", closure: str = "PASS",
         note: str = "", theorem: str = "lemma_ck", axioms=("propext",),
         closure_isolated: bool = True) -> ChecksRecord:
    # final review I1/I3: the record is of the node's registered theorem (the campaign fixtures'
    # `lemma_ck`) and carries the replay's axiom list; step 5 Task 7: its closure audit was replayed
    return ChecksRecord(date="2026-10-29", artifact_sha256=art_sha, olean_sha256=OLEAN,
                        probe_verdict=probe, closure_verdict=closure,
                        statement_fingerprint=FPRINT, theorem=theorem, note=note, axioms=axioms,
                        closure_isolated=closure_isolated)


def _art_sha(root: Path, node: Node) -> str:
    return hashlib.sha256((root / node.proof.artifact).read_bytes()).hexdigest()


def test_checks_roundtrip(tmp_path):
    from telperion.missions.schema import _node_to_doc, _doc_to_node
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    rec = _rec("b" * 64, probe="PROBE_ONLY", note="signoff: reviewer bb")
    node2 = _doc_to_node(_node_to_doc(dataclasses.replace(node, checks=rec)), tmp_path / "n.toml")
    assert node2.checks == rec
    assert node2.extra is None                 # `checks` is modelled, not carried as extra
    p = tmp_path / "n.toml"
    save_node(dataclasses.replace(node, checks=rec), p)
    assert "[checks]" in p.read_text()
    assert load_node(p).checks == rec


def test_checks_roundtrip_without_optional_fields(tmp_path):
    from telperion.missions.schema import _node_to_doc, _doc_to_node
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    rec = ChecksRecord(date="2026-10-29", artifact_sha256="b" * 64, olean_sha256=OLEAN,
                       probe_verdict="WITNESSED", closure_verdict="PASS",
                       statement_fingerprint=FPRINT)
    doc = _node_to_doc(dataclasses.replace(node, checks=rec))
    assert "note" not in doc["checks"] and "theorem" not in doc["checks"]
    assert _doc_to_node(doc, tmp_path / "n.toml").checks == rec


@pytest.mark.parametrize("bad", [
    dict(probe_verdict="PASS"),                  # not a probe verdict
    dict(closure_verdict="pass"),                # PASS/FAIL only, exact case
    dict(statement_fingerprint="e" * 63),
    dict(olean_sha256=""),                       # Ruling 9: the replayed closure is required
    dict(olean_sha256="D" * 64),                 # lowercase hex only
    dict(artifact_sha256="z" * 64),
    dict(date=" "),
])
def test_bad_checks_record_rejected(bad):
    fields = dict(date="2026-10-29", artifact_sha256="b" * 64, olean_sha256=OLEAN,
                  probe_verdict="WITNESSED", closure_verdict="PASS",
                  statement_fingerprint=FPRINT)
    fields.update(bad)
    with pytest.raises(SchemaError):
        ChecksRecord(**fields)


def test_probe_verdicts_match_negation_probe():
    from telperion.checks.negation_probe import VERDICTS
    from telperion.missions.schema import PROBE_VERDICTS
    assert set(PROBE_VERDICTS) == set(VERDICTS)


def _statement_for(root: Path, node: Node, fingerprint: str | None = FPRINT) -> None:
    """The node's statement file, so `checks_problem` can resolve its registered theorem (final review I1):
    `minimal_proved_node`'s artifact declares `theorem t : True`. Step 5 Task 6: and, unless `fingerprint` is
    None, a FREEZE.toml recording `fingerprint` as its frozen statement fingerprint (the semantic tie), written
    through the freeze's own writer."""
    from telperion.missions.process import _write_freeze
    from telperion.missions.schema import slug_of
    from telperion.missions.statements import statement_path
    p = statement_path(root, node)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text("theorem t : True\n")
    if fingerprint is not None:
        slug = slug_of(node.name)
        _write_freeze(root, {"version": 1, "frozen": "2026-10-29", "identity": "freezer@test",
                             "session": "freezer-session", "statements": {slug: "0" * 64},
                             "fingerprints": {slug: fingerprint}, "fingerprints_env": FP_ENV})


def test_checks_current_record_has_no_problem(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    _statement_for(tmp_path, node)
    assert checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(_art_sha(tmp_path, node),
                                                                          theorem="t"))) == ""


def test_checks_missing_record_is_a_problem(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    assert "checks-record" in checks_problem(tmp_path, node)


def test_checks_stale_artifact(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    old = _art_sha(tmp_path, node)
    (tmp_path / node.proof.artifact).write_text("theorem t : True := by trivial\n")
    problem = checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(old)))
    assert "artifact" in problem and old[:12] in problem


@pytest.mark.parametrize("verdict", ["VACUOUS", "REFUTED", "ERROR"])
def test_vacuous_blocks_grant(tmp_path, verdict):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    rec = _rec(_art_sha(tmp_path, node), probe=verdict, note="signoff: does not help here")
    assert verdict in checks_problem(tmp_path, dataclasses.replace(node, checks=rec))


def test_probe_only_needs_signoff(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    sha = _art_sha(tmp_path, node)
    for note in ("", "reviewed, looks fine", "signoff:", "signoff:   "):
        problem = checks_problem(tmp_path, dataclasses.replace(
            node, checks=_rec(sha, probe="PROBE_ONLY", note=note)))
        assert "PROBE_ONLY" in problem and "signoff:" in problem, note
    _statement_for(tmp_path, node)
    ok = _rec(sha, probe="PROBE_ONLY", note="probe could not run; signoff: bb 2026-10-29", theorem="t")
    assert checks_problem(tmp_path, dataclasses.replace(node, checks=ok)) == ""


def test_closure_fail_blocks(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    rec = _rec(_art_sha(tmp_path, node), closure="FAIL")
    assert "closure" in checks_problem(tmp_path, dataclasses.replace(node, checks=rec))


@pytest.mark.parametrize("created,required", [
    ("2026-10-01", False), ("2026-10-27", False),
    ("2026-10-27T23:59:00Z", True), ("2026-10-01junk", True),   # Ruling 12: the WHOLE string
    ("2026-10-28", True), ("2026-10-29", True),
    ("", True),                       # Ruling 2: no date is not pre-process
    ("1999", True), ("yesterday", True), ("2026-00-00", True),   # unparseable: fail-closed
])
def test_checks_required_by_created(created, required):
    from telperion.missions.provenance import checks_required
    node = Node(name="n", title="t", kind="lemma", status="open", depends_on=(),
                statement_module="S", created=created)
    assert checks_required(node) is required


# ---------------------------------------------------------------------------
# The grant gate
# ---------------------------------------------------------------------------

def _grant_campaign(tmp_path: Path, *, created: str, campaign: str = "campaign") -> Path:
    """An `open`, non-heavy node with a statement, an independent read-back and a matching
    artifact: everything the gate needs except (possibly) a `[checks]` record."""
    root = tmp_path / campaign
    (root / "nodes").mkdir(parents=True)
    manifest = MissionManifest(
        name="Demo.ck", title="Demo Campaign", description="synthetic",
        goal_node="Demo_ck", environment_toolchain="leanprover/lean4:v4.32.0",
        environment_mathlib_rev="v4.32.0", sources=(),
    )
    save_manifest(manifest, root / "mission.toml")
    stmt = "theorem lemma_ck : 1 + 1 = 2"
    node = Node(
        name="Demo.ck", title="node awaiting grant", kind="lemma", status="open",
        depends_on=(), statement_module="Statements.Demo_ck",
        proof=Proof(artifact="proof/Demo_ck.lean", artifact_kind="lean_module",
                    via="direct", closure_clean=False),
        readback=Readback(text="read-back of Demo.ck, rendering the formal statement in "
                               "the auditor's own words at length", auditor="test-auditor",
                          date="2026-10-29"),
        # Fix round 2 (Ruling 13): a post-cutoff grant now refuses outright when [author]
        # is absent (it used to silently defeat the read-back independence checks), so
        # this fixture carries one unconditionally; harmless for a pre-cutoff node, which
        # the new check does not even look at (`checks_required` gates it).
        author=Author(identity="demo-author@example.com", session="demo-author-session",
                      date=created or "2026-10-01"),
        created=created, updated=created,
    )
    save_node(node, root / "nodes" / "Demo_ck.toml")
    write_statement(root, node, stmt, manifest)
    art = root / "proof" / "Demo_ck.lean"
    art.parent.mkdir(parents=True, exist_ok=True)
    art.write_text(f"{stmt} := by simp\n")
    return root


def _with_checks(root: Path, rec: ChecksRecord) -> None:
    p = root / "nodes" / "Demo_ck.toml"
    save_node(dataclasses.replace(load_node(p), checks=rec), p)


def _grant(root: Path) -> Node:
    # Step 5 Task 1: a post-cutoff node is granted only once the campaign is frozen
    # (freeze_grant_problem). Fix round 2 (Controller Ruling 6): freeze_grant_problem also
    # refuses on any freeze_problems(root) problem, history included, and
    # freeze_history_problems fails closed on a post-cutoff FREEZE.toml with no git history
    # -- so a real grant now also needs the freeze committed. These fixtures predate all of
    # that, so freeze AND commit once here, same as a real session would run `mission
    # freeze` + `git commit` before `mission grant`; a campaign already frozen (e.g. a
    # re-grant in the same test) is left alone.
    # Step 5 Task 6: the freeze records the node's statement fingerprint (here the fixtures' FPRINT, injected
    # the way `mission freeze --fingerprints` would record the Lean-computed one); a campaign frozen earlier
    # (`_cli_campaign`) is committed here if it is not yet.
    if not freeze_path(root).exists():
        freeze(root, identity="gate@test", session="gate-session", date="2026-10-29",
               fingerprints=FROZEN_FP)
    if not (root / ".git").exists():
        subprocess.run(["git", "-C", str(root), "init", "-q"],
                       check=True, capture_output=True, text=True)
        subprocess.run(["git", "-C", str(root), "add", "."],
                       check=True, capture_output=True, text=True)
        subprocess.run(
            ["git", "-C", str(root), "-c", "user.name=Test User",
             "-c", "user.email=test@example.com", "commit", "-q", "-m",
             "test fixture: initial freeze"],
            check=True, capture_output=True, text=True,
        )
    # Step 5 Task 3: a post-cutoff grant also needs a DEVIATIONS.md ledger
    # (deviations_grant_problem); write the "none" template here, same as freezing above,
    # unless a test already put one in place.
    if not deviations_path(root).exists():
        deviations_path(root).write_text(DEVIATIONS_TEMPLATE)
    # Fix round 1: and, now, an independent read-back of it (deviations_grant_problem's
    # second layer) -- a DISTINCT identity/session from the gate's own and from anything a
    # test might set as the node's [author], so this fixture's grant is never accidentally
    # refused as a self-read-back.
    if not deviations_readback_path(root).exists():
        write_deviations_readback(root, identity="deviations-auditor@test",
                                  session="deviations-auditor-session", date="2026-10-29")
    return grant_status(load_campaign(root), "Demo_ck", identity="gate@test",
                        session="gate-session")


def test_pre_cutoff_node_not_required(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-01")
    assert _grant(root).status == "proved"
    assert load_node(root / "nodes" / "Demo_ck.toml").status == "proved"


def test_post_cutoff_node_required(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-28")
    with pytest.raises(GateError, match=r"\[checks\]"):
        _grant(root)
    assert load_node(root / "nodes" / "Demo_ck.toml").status == "open"


def test_missing_created_requires_checks(tmp_path):
    root = _grant_campaign(tmp_path, created="")
    with pytest.raises(GateError, match=r"\[checks\]"):
        _grant(root)
    assert load_node(root / "nodes" / "Demo_ck.toml").status == "open"


def test_post_cutoff_node_with_passing_checks_granted(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-29")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    _with_checks(root, _rec(_art_sha(root, node)))
    assert _grant(root).status == "proved"


@pytest.mark.parametrize("probe,closure,note", [
    ("VACUOUS", "PASS", ""), ("REFUTED", "PASS", ""), ("ERROR", "PASS", ""),
    ("PROBE_ONLY", "PASS", ""), ("WITNESSED", "FAIL", ""),
])
def test_post_cutoff_node_with_blocking_checks_refused(tmp_path, probe, closure, note):
    root = _grant_campaign(tmp_path, created="2026-10-29")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    _with_checks(root, _rec(_art_sha(root, node), probe=probe, closure=closure, note=note))
    with pytest.raises(GateError, match=r"\[checks\]"):
        _grant(root)
    assert load_node(root / "nodes" / "Demo_ck.toml").status == "open"


def test_post_cutoff_node_with_stale_checks_refused(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-29")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    _with_checks(root, _rec(_art_sha(root, node)))
    art = root / node.proof.artifact
    art.write_text(art.read_text() + "-- edited after the checks ran\n")
    with pytest.raises(GateError, match="artifact"):
        _grant(root)


def test_provenance_report_shows_checks(tmp_path):
    from telperion.missions.provenance import render_provenance_report
    pre = _grant_campaign(tmp_path, created="2026-10-01", campaign="pre")
    _grant(pre)
    report = render_provenance_report(load_campaign(pre))
    assert "pre-process" in report
    post = _grant_campaign(tmp_path, created="2026-10-29", campaign="post")
    node = load_node(post / "nodes" / "Demo_ck.toml")
    _with_checks(post, _rec(_art_sha(post, node)))
    _grant(post)
    report = render_provenance_report(load_campaign(post))
    assert "probe WITNESSED, closure PASS" in report
    assert "pre-process" not in report


# ---------------------------------------------------------------------------
# CLI: `mission checks-record`
# ---------------------------------------------------------------------------

def _cli(mroot: Path, *args: str) -> int:
    return main(["mission", "--missions-root", str(mroot), *args])


#: Stands for "the sha256 of the CLI campaign's artifact as it is on disk now".
CUR = object()
_SAME = object()


def _write_jsons(tmp_path: Path, *, verdict: str = "WITNESSED", closure: str = "PASS",
                 probe_olean: str = OLEAN, fp_olean: str = OLEAN,
                 fingerprints=None, targets=("lemma_ck",), lean_exit_code=0,
                 probe_theorem="lemma_ck", fp_theorem=_SAME, probe_src=CUR, fp_src=CUR,
                 probe_axioms=("propext",), fp_axioms=("propext",), closure_axioms=("propext",), stale=None,
                 closure_olean=OLEAN, isolated=True, fp_env=FP_ENV):
    """The three JSONs in the exact shapes the checks print: `probe-negation --json`
    (ProbeResult.to_json plus module/theorem/source_sha256, cmd_probe_negation),
    `fingerprint --json` (cmd_fingerprint) and `audit-closure --json` (AuditResult.to_json,
    the real serializer). A value of None leaves the key out (an older JSON). The closure audit
    is the replayed one (step 5 Task 7: `isolated`, `olean_sha256`) unless `isolated` is False
    (`audit-closure --legacy-import`) or None (a JSON from before step 5, without the keys)."""
    cur = hashlib.sha256((tmp_path / "missions" / "demo" / "proof" / "Demo_ck.lean")
                         .read_bytes()).hexdigest()
    closure_list = [["Demo.Proof", "olean", "f" * 64]]
    fps = fingerprints if fingerprints is not None else {"lemma_ck": FPRINT}
    if fp_theorem is _SAME:
        fp_theorem = next(iter(fps)) if len(fps) == 1 else None
    probe = {"verdict": verdict, "detail": "synthetic"}
    if probe_olean is not None:
        probe.update(olean_sha256=probe_olean, olean_closure=closure_list)
    if probe_axioms is not None:
        probe["axioms"] = list(probe_axioms)
    if stale is not None:
        probe["stale"] = stale
    probe["module"] = "Demo.Proof"
    if probe_theorem is not None:
        probe["theorem"] = probe_theorem
    if probe_src is not None:
        probe["source_sha256"] = cur if probe_src is CUR else probe_src
    fp = {"fingerprints": fps, "olean_sha256": fp_olean, "olean_closure": closure_list,
          "module": "Demo.Proof", "theorem": fp_theorem}
    if fp_src is not None:
        fp["source_sha256"] = cur if fp_src is CUR else fp_src
    if fp_axioms is not None:
        fp["axioms"] = list(fp_axioms)
    if fp_env is not None:
        fp["trusted_env_sha256"] = fp_env
    audit = AuditResult(verdict=closure, lean_exit_code=lean_exit_code,
                        targets=[TargetInfo(name=t, kind="theorem", statement="1 + 1 = 2",
                                            axioms=list(closure_axioms)) for t in targets])
    closure_doc = json.loads(audit.to_json())
    if isolated is None:
        for k in ("isolated", "olean_sha256", "olean_closure"):
            closure_doc.pop(k, None)
    else:
        closure_doc.update(isolated=isolated, olean_sha256=closure_olean if isolated else None,
                           olean_closure=closure_list if isolated else [])
    paths = {}
    for name, body in (("probe", json.dumps(probe)), ("fp", json.dumps(fp)),
                       ("closure", json.dumps(closure_doc))):
        paths[name] = tmp_path / f"{name}.json"
        paths[name].write_text(body + "\n")
    return paths


def _record(mroot: Path, paths: dict, *extra: str) -> int:
    return _cli(mroot, "checks-record", "Demo_ck", "--campaign", "demo",
                "--probe-json", str(paths["probe"]), "--closure-json", str(paths["closure"]),
                "--fingerprint-json", str(paths["fp"]), *extra)


def _cli_campaign(tmp_path: Path, created: str = "2026-10-29", fingerprints="frozen") -> Path:
    """The CLI campaign, frozen (uncommitted; `_grant` commits it) with FPRINT as the node's statement
    fingerprint (step 5 Task 6: `checks-record` ties a post-cutoff record to it), or with `fingerprints`."""
    mroot = tmp_path / "missions"
    root = _grant_campaign(mroot, created=created, campaign="demo")
    freeze(root, identity="gate@test", session="gate-session", date="2026-10-29",
           fingerprints=FROZEN_FP if fingerprints == "frozen" else fingerprints)
    return mroot


def _node(mroot: Path) -> Node:
    return load_node(mroot / "demo" / "nodes" / "Demo_ck.toml")


def test_cli_reads_verdicts_from_json(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    n = _node(mroot)
    c = n.checks
    assert c is not None
    assert (c.probe_verdict, c.closure_verdict) == ("WITNESSED", "PASS")
    assert c.statement_fingerprint == FPRINT and c.theorem == "lemma_ck"
    assert c.olean_sha256 == OLEAN
    assert c.artifact_sha256 == _art_sha(mroot / "demo", n)
    assert n.updated == c.date
    assert n.status == "open"                 # checks-record never flips status itself


@pytest.mark.parametrize("verdict,rc", [("VACUOUS", 1), ("REFUTED", 1), ("ERROR", 2), ("PROBE_ONLY", 1)])
def test_cli_blocking_probe_recorded_exit1(tmp_path, verdict, rc):
    """K5-3b: ERROR is a check that did not complete, refused with no record (Q-a), no longer recorded as failing."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, verdict=verdict, passing=False, probe_verdict=verdict)) == rc
    c = _node(mroot).checks
    assert (c.probe_verdict if c is not None else None) == (verdict if rc == 1 else None)


def test_cli_probe_only_with_signoff_exit0(tmp_path):
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, verdict="PROBE_ONLY", passing=False, probe_verdict="PROBE_ONLY")
    assert check_record(mroot, tmp_path, doc, "--note", "signoff: bb reviewed the hypotheses") == 0
    assert "signoff:" in _node(mroot).checks.note


def test_cli_closure_not_ok_recorded_as_fail(tmp_path):
    """K5-3b (R-1): the three ways of the closure JSON (verdict FAIL, no verdict, PASS with a Lean error) are one
    verdict on one JSON, AUDIT_FAIL, recorded as closure FAIL."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, verdict="AUDIT_FAIL", passing=False)) == 1
    assert _node(mroot).checks.closure_verdict == "FAIL"


def test_cli_olean_mismatch_refused(tmp_path, capsys):
    """K5-3b (m-2): one JSON has one olean digest; a malformed one (a hand-written file) is refused."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(olean_sha256="C" * 64))) == 2
    assert _node(mroot).checks is None
    assert "olean_sha256" in capsys.readouterr().err


def test_cli_probe_without_olean_refused(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(olean_sha256=None))) == 2
    assert _node(mroot).checks is None


def test_cli_fingerprint_error_json_refused(tmp_path):
    """K5-3b: the target's fingerprint is null (the FP section gave none)."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, fingerprint=None)) == 2
    assert _node(mroot).checks is None


def test_cli_unknown_probe_verdict_refused(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, probe_verdict="PASS")) == 2
    assert _node(mroot).checks is None


def test_cli_several_fingerprints_need_target(tmp_path):
    # final review I1: the target is the node's registered theorem (lemma_ck), with or without
    # --target, so several fingerprints are no longer ambiguous and a helper's are refused.
    # K5-3b (R-1): the old second case (the probe of the helper) is one theorem entry now: merged with the first.
    # K5-3b (bb 79a5b046, the I1 row): `other` carries the FROZEN fingerprint, so that only I1 refuses it.
    mroot = _cli_campaign(tmp_path)
    both = {"lemma_ck": entry(), "other": entry(fingerprint=FPRINT)}
    assert check_record(mroot, tmp_path, check_doc(mroot, theorems=both), "--target", "other") == 2
    assert _node(mroot).checks is None
    assert check_record(mroot, tmp_path, check_doc(mroot, theorems=both), *SIGNOFF) == 0
    assert _node(mroot).checks.statement_fingerprint == FPRINT


@pytest.mark.parametrize("kind", [None, "missing"])
def test_cli_fingerprint_target_must_be_closure_audited(tmp_path, kind, capsys):
    """K5-3b (m-2): the target's audit_kind is null or "missing" (not audited) beside a recorded verdict."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, audit_kind=kind)) == 2
    assert _node(mroot).checks is None
    assert "audit" in capsys.readouterr().err


def test_cli_no_verdict_flags():
    """The verdicts come from the JSON files; there is no flag to assert one."""
    with pytest.raises(SystemExit):
        main(["mission", "checks-record", "X", "--campaign", "c", "--probe-verdict", "WITNESSED"])


@pytest.mark.parametrize("flag", ["probe", "closure", "fp"])
def test_cli_the_three_json_form_is_refused_with_exit_10(tmp_path, flag, capsys):
    """K5-3b (D-K5-1 (a), m-2, m-3): any one of the three-JSON flags, with a real file, is refused with exit 10
    naming --check-json, and writes no record; there is no override."""
    mroot = _cli_campaign(tmp_path)
    paths = _write_jsons(tmp_path)
    opt = {"probe": "--probe-json", "closure": "--closure-json", "fp": "--fingerprint-json"}[flag]
    assert _cli(mroot, "checks-record", "Demo_ck", "--campaign", "demo", opt, str(paths[flag])) == 10
    assert _node(mroot).checks is None
    assert "--check-json" in capsys.readouterr().err


def test_checks_record_then_grant_closes_the_loop(tmp_path):
    mroot = _cli_campaign(tmp_path)
    croot = mroot / "demo"
    with pytest.raises(GateError, match=r"\[checks\]"):
        _grant(croot)
    assert check_record(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert _grant(croot).status == "proved"


# ---------------------------------------------------------------------------
# Ruling 11: GATE_VERSION, and `mission verify` re-checks [checks] on proved nodes
# ---------------------------------------------------------------------------

def test_gate_version_bumped_for_checks(tmp_path):
    from telperion.missions import provenance as prov
    assert prov.GATE_VERSION == "2026-12-08.1"           # K-5 K5-3b (Q-d): [checks] of source check-built
    root = _grant_campaign(tmp_path, created="2026-10-29")
    _with_checks(root, _rec(_art_sha(root, load_node(root / "nodes" / "Demo_ck.toml"))))
    assert _grant(root).grant.gate_version == "2026-12-08.1"


def prov_gate_version() -> str:
    from telperion.missions.provenance import GATE_VERSION
    return GATE_VERSION


def _proved(tmp_path: Path, *, created: str, checks: bool = True) -> Path:
    """A node granted `proved` through the gate (with a current [checks] record when the
    gate demands one), then optionally stripped of its record afterwards."""
    root = _grant_campaign(tmp_path, created=created)
    p = root / "nodes" / "Demo_ck.toml"
    _with_checks(root, _rec(_art_sha(root, load_node(p))))
    _grant(root)
    if not checks:
        save_node(dataclasses.replace(load_node(p), checks=None), p)
    return root


def _checks_errors(root: Path) -> list:
    from telperion.missions.verify import verify_campaign
    return [e for e in verify_campaign(root, input_kind=InputKind.OWN).errors if "[checks]" in e]


def test_verify_post_cutoff_proved_node_with_current_checks_passes(tmp_path):
    assert _checks_errors(_proved(tmp_path, created="2026-10-29")) == []


def test_verify_post_cutoff_proved_node_missing_checks_fails(tmp_path):
    errs = _checks_errors(_proved(tmp_path, created="2026-10-29", checks=False))
    assert len(errs) == 1 and "Demo_ck" in errs[0] and "checks-record" in errs[0], errs


def test_verify_post_cutoff_proved_node_stale_checks_fails(tmp_path):
    root = _proved(tmp_path, created="2026-10-29")
    art = root / "proof" / "Demo_ck.lean"
    art.write_text(art.read_text() + "-- edited after the grant\n")
    errs = _checks_errors(root)
    assert len(errs) == 1 and "artifact" in errs[0], errs


def test_verify_proved_node_without_created_needs_checks(tmp_path):
    root = _proved(tmp_path, created="2026-10-29", checks=False)
    p = root / "nodes" / "Demo_ck.toml"
    save_node(dataclasses.replace(load_node(p), created=""), p)
    assert len(_checks_errors(root)) == 1


def test_verify_pre_cutoff_proved_node_without_checks_passes(tmp_path):
    assert _checks_errors(_proved(tmp_path, created="2026-10-01", checks=False)) == []


def test_verify_open_post_cutoff_node_without_checks_not_an_error(tmp_path):
    """Only a PROVED status rests on the checks; an open node simply has not been granted."""
    assert _checks_errors(_grant_campaign(tmp_path, created="2026-10-29")) == []


# ---------------------------------------------------------------------------
# Ruling 12: the requirement survives a `created` edit; strict parsing; unknown keys;
# the probe and fingerprint JSONs are tied to the artifact source and to one theorem
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("flag,required", [(True, True), (False, False)])
def test_checks_required_by_grant_record(flag, required):
    from telperion.missions.provenance import checks_required
    from telperion.missions.schema import Grant
    node = Node(name="n", title="t", kind="lemma", status="open", depends_on=(),
                statement_module="S", created="2026-10-01",
                grant=Grant("a" * 64, "b" * 64, "2026-10-29.1", "2026-10-29", "gi", "gs",
                            checks_required=flag))
    assert checks_required(node) is required


@pytest.mark.parametrize("created,flag", [("2026-10-29", True), ("", True), ("2026-10-01", False)])
def test_gate_records_its_checks_decision(tmp_path, created, flag):
    """Every grant the new gate writes is 2026-10-29.1 or later, so the decision itself is recorded: a
    pre-cutoff node granted today stays exempt (Ruling 11), a post-cutoff one keeps the rule."""
    root = _proved(tmp_path, created=created)
    p = root / "nodes" / "Demo_ck.toml"
    assert load_node(p).grant.checks_required is flag
    assert ("checks_required = true" in p.read_text()) is flag


def test_verify_created_edited_after_new_gate_grant_still_needs_checks(tmp_path):
    root = _proved(tmp_path, created="2026-10-29", checks=False)
    p = root / "nodes" / "Demo_ck.toml"
    assert load_node(p).grant.gate_version == prov_gate_version()
    save_node(dataclasses.replace(load_node(p), created="2026-10-01"), p)
    errs = _checks_errors(root)
    assert len(errs) == 1 and "checks-record" in errs[0], errs


def test_regrant_after_created_edit_still_needs_checks(tmp_path):
    """The re-grant path shares the predicate: a node reopened with its [grant] block kept
    cannot be granted again without [checks] by back-dating `created`."""
    root = _proved(tmp_path, created="2026-10-29", checks=False)
    p = root / "nodes" / "Demo_ck.toml"
    n = load_node(p)
    save_node(dataclasses.replace(n, status="open", created="2026-10-01"), p)
    with pytest.raises(GateError, match=r"\[checks\]"):
        _grant(root)


def test_unknown_checks_key_rejected(tmp_path):
    from telperion.missions.schema import _node_to_doc, _doc_to_node
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    doc = _node_to_doc(dataclasses.replace(node, checks=_rec("b" * 64)))
    doc["checks"]["probe_override"] = "WITNESSED"
    with pytest.raises(SchemaError, match="probe_override"):
        _doc_to_node(doc, tmp_path / "n.toml")


def test_cli_stale_source_sha_refused(tmp_path, capsys):
    """K5-3b (R-1): probe_src and fp_src are one source_sha256 now: merged."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(source_sha256="0" * 64))) == 2   # a WRONG value
    assert _node(mroot).checks is None
    assert "source_sha256" in capsys.readouterr().err


def test_cli_missing_source_or_theorem_needs_flag(tmp_path, capsys):
    # final review I2: --allow-missing-source is gone; an absent value is always refused.
    # K5-3b (R-1): probe_src and fp_src are one source_sha256 (merged); probe_theorem is merged with
    # test_cli_theorem_must_agree (the target is a key of `theorems`).
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, top=dict(source_sha256=None))
    assert check_record(mroot, tmp_path, doc) == 2
    assert _node(mroot).checks is None
    assert "--file" in capsys.readouterr().err
    with pytest.raises(SystemExit):
        check_record(mroot, tmp_path, doc, "--allow-missing-source")


def test_cli_theorem_must_agree(tmp_path, capsys):
    """K5-3b (m-2, R-1): one theorem across the three checks holds by construction (one entry per theorem); what a
    hand-written file can still do is key the entry by another name: refused. probe and fp merged."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, theorems={"other": entry()})) == 2
    assert _node(mroot).checks is None
    assert "theorem" in capsys.readouterr().err


def test_cli_probe_json_carries_module_theorem_source(tmp_path, monkeypatch, capsys):
    from telperion.checks import negation_probe as np_
    from telperion.checks.negation_probe import ProbeResult
    monkeypatch.setattr(np_, "run_probe", lambda spec, project, **kw: ProbeResult("WITNESSED", "ok"))
    assert main(["probe-negation", "--project", str(tmp_path), "--module", "T", "--theorem",
                 "Foo.bar", "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert (out["module"], out["theorem"], out["source_sha256"]) == ("T", "Foo.bar", None)


def test_cli_fingerprint_json_carries_module_theorem_source(tmp_path, monkeypatch, capsys):
    from telperion.checks import fingerprint as fp_
    monkeypatch.setattr(fp_, "run_fingerprint", lambda project, imports, targets, **kw:
                        fp_.Fingerprints({t: "a" * 64 for t in targets}, "b" * 64, []))
    src = tmp_path / "M.lean"
    src.write_text("theorem foo : True := trivial\n")
    assert main(["fingerprint", "--project", ".", "--import", "M", "--target", "foo",
                 "--file", str(src), "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert (out["module"], out["theorem"]) == ("M", "foo")
    assert out["source_sha256"] == hashlib.sha256(src.read_bytes()).hexdigest()
    assert main(["fingerprint", "--project", ".", "--import", "M", "--import", "N",
                 "--target", "foo", "--target", "bar", "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert (out["module"], out["theorem"], out["source_sha256"]) == (None, None, None)


# ---------------------------------------------------------------------------
# Final review: I1 (the node's own theorem), I3 (the replay's axioms), I4 (stale builds)
# ---------------------------------------------------------------------------

def test_helper_lemma_record_refused_by_the_gate(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-29")
    art = root / "proof" / "Demo_ck.lean"
    art.write_text(art.read_text() + "theorem helper : True := trivial\n")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    _with_checks(root, _rec(_art_sha(root, node), theorem="helper"))
    with pytest.raises(GateError, match="registered theorem is 'lemma_ck'"):
        _grant(root)
    _with_checks(root, _rec(_art_sha(root, node)))
    assert _grant(root).status == "proved"


def test_helper_lemma_record_refused_by_checks_record(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path)
    art = mroot / "demo" / "proof" / "Demo_ck.lean"
    art.write_text(art.read_text() + "theorem helper : True := trivial\n")
    assert check_record(mroot, tmp_path, check_doc(mroot, theorems={"helper": entry()})) == 2
    assert _node(mroot).checks is None
    assert "registered theorem" in capsys.readouterr().err


def test_record_of_another_theorem_than_the_comparator_record_fails(tmp_path):
    from telperion.missions.provenance import checks_problem
    from telperion.missions.schema import ComparatorRecord
    root = _grant_campaign(tmp_path, created="2026-10-29")
    freeze(root, identity="gate@test", session="gate-session", date="2026-10-29", fingerprints=FROZEN_FP)
    p = root / "nodes" / "Demo_ck.toml"
    node = load_node(p)
    node = dataclasses.replace(node, checks=_rec(_art_sha(root, node)))
    assert checks_problem(root, node) == ""
    comp = ComparatorRecord(run_id="1", date="2026-10-29", artifact_sha256=_art_sha(root, node),
                            theorem="other_thm")
    assert "Comparator record" in checks_problem(root, dataclasses.replace(node, comparator=comp))


@pytest.mark.parametrize("axioms,why", [(None, "no replay axiom list"),
                                        (("propext", "TpBad.bad"), "non-standard axioms")])
def test_checks_problem_needs_clean_replay_axioms(tmp_path, axioms, why):
    from telperion.missions.provenance import checks_problem
    root = _grant_campaign(tmp_path, created="2026-10-29")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    assert why in checks_problem(root, dataclasses.replace(node, checks=_rec(_art_sha(root, node), axioms=axioms)))


@pytest.mark.parametrize("top,ent,why", [
    (dict(axioms=None), {}, "axioms"),                       # probe_axioms None; fp_axioms None merged (R-1)
    (dict(axioms=["propext", "Lean.ofReduceBool"]), {}, "non-standard"),
    ({}, dict(audit_axioms=["propext", "Classical.choice"]), "closure audit's axioms"),   # "differ" merged (R-1)
])
def test_cli_replay_axioms_cross_check(tmp_path, top, ent, why, capsys):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=top, **ent)) == 2
    assert _node(mroot).checks is None
    assert why in capsys.readouterr().err


def test_cli_records_the_replay_axioms(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(axioms=["propext", "Quot.sound"])), *SIGNOFF) == 0
    assert _node(mroot).checks.axioms == ("Quot.sound", "propext")


def test_cli_stale_json_refused(tmp_path, capsys):
    """K5-3b: a stale build is check-built's own refusal before any JSON exists (test_k5_1_check_built); a `stale`
    key in a check JSON is an unknown key."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(stale=True))) == 2
    assert "stale" in capsys.readouterr().err


def _stale_project(tmp_path: Path, newer_source: bool) -> tuple[Path, Path]:
    import os
    proj = tmp_path / "proj"
    olean = proj / ".lake" / "build" / "lib" / "lean" / "M.olean"
    olean.parent.mkdir(parents=True)
    olean.write_bytes(b"olean")
    src = proj / "M.lean"
    src.write_text("theorem foo : True := trivial\n")
    t = olean.stat().st_mtime
    os.utime(src, (t + 100, t + 100) if newer_source else (t - 100, t - 100))
    return proj, src


def test_cli_probe_refuses_a_stale_build(tmp_path, monkeypatch, capsys):
    from telperion.checks import negation_probe as np_
    from telperion.checks.negation_probe import ProbeResult
    ran = []
    monkeypatch.setattr(np_, "run_probe", lambda spec, project, **kw: ran.append(1) or ProbeResult("WITNESSED", "ok"))
    proj, src = _stale_project(tmp_path, newer_source=True)
    assert main(["probe-negation", "--project", str(proj), "--module", "M", "--theorem", "foo",
                 "--file", str(src), "--json"]) == 2
    out = json.loads(capsys.readouterr().out)
    assert out["verdict"] == "ERROR" and "stale" in out["detail"] and out["stale"] is True and not ran
    assert out["source_mtime"] > out["olean_mtime"]
    proj2, src2 = _stale_project(tmp_path / "fresh", newer_source=False)
    assert main(["probe-negation", "--project", str(proj2), "--module", "M", "--theorem", "foo",
                 "--file", str(src2), "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["stale"] is False and ran


def test_cli_fingerprint_refuses_a_stale_build(tmp_path, monkeypatch, capsys):
    from telperion.checks import fingerprint as fp_
    monkeypatch.setattr(fp_, "run_fingerprint", lambda project, imports, targets, **kw:
                        fp_.Fingerprints({t: "a" * 64 for t in targets}, "b" * 64, [], ["propext"]))
    proj, src = _stale_project(tmp_path, newer_source=True)
    assert main(["fingerprint", "--project", str(proj), "--import", "M", "--target", "foo",
                 "--file", str(src), "--json"]) == 2
    assert "stale" in json.loads(capsys.readouterr().out)["error"]
    proj2, src2 = _stale_project(tmp_path / "fresh", newer_source=False)
    assert main(["fingerprint", "--project", str(proj2), "--import", "M", "--target", "foo",
                 "--file", str(src2), "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["axioms"] == ["propext"] and out["stale"] is False


# ---------------------------------------------------------------------------------------------------------------
# Step 5 Task 7: the closure audit runs on the SAME replayed closure as the probe and the fingerprint.
def test_checks_closure_isolated_roundtrip_and_type(tmp_path):
    from telperion.missions.schema import _node_to_doc, _doc_to_node
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    for flag in (True, False):
        rec = _rec("b" * 64, closure_isolated=flag)
        doc = _node_to_doc(dataclasses.replace(node, checks=rec))
        assert ("closure_isolated" in doc["checks"]) is flag      # written only when true
        assert _doc_to_node(doc, tmp_path / "n.toml").checks == rec
    doc = _node_to_doc(dataclasses.replace(node, checks=_rec("b" * 64)))
    doc["checks"]["closure_isolated"] = "yes"
    with pytest.raises(SchemaError, match="closure_isolated"):
        _doc_to_node(doc, tmp_path / "n.toml")


def test_checks_problem_refuses_a_non_isolated_closure(tmp_path):
    """A record whose closure audit imported the submission (`--legacy-import`, or a record from before step 5)
    does not pass: an imported module could have forged that audit."""
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    _statement_for(tmp_path, node)
    rec = _rec(_art_sha(tmp_path, node), theorem="t", closure_isolated=False)
    problem = checks_problem(tmp_path, dataclasses.replace(node, checks=rec))
    assert "not isolated" in problem and "--legacy-import" in problem, problem
    assert checks_problem(tmp_path, dataclasses.replace(node, checks=dataclasses.replace(
        rec, closure_isolated=True))) == ""


def test_post_cutoff_grant_refuses_a_non_isolated_closure(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-29")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    _with_checks(root, _rec(_art_sha(root, node), closure_isolated=False))
    with pytest.raises(GateError, match="not isolated"):
        _grant(root)
    assert load_node(root / "nodes" / "Demo_ck.toml").status == "open"


@pytest.mark.parametrize("isolated,why", [(False, "not isolated"), (None, "isolated")])
def test_cli_legacy_closure_json_refused_for_post_cutoff_node(tmp_path, isolated, why, capsys):
    """A check JSON that is not isolated (false), or has no `isolated` key, is refused for a node created on or after
    the cutoff (K5-3b: the strict read)."""
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, top=dict(isolated=isolated))
    if isolated is None:
        del doc["isolated"]
    assert check_record(mroot, tmp_path, doc) == 2
    assert _node(mroot).checks is None
    assert why in capsys.readouterr().err


def test_cli_closure_olean_must_match_probe_and_fingerprint(tmp_path, capsys):
    """K5-3b (m-2): one olean digest by construction; a malformed or null one is refused."""
    mroot = _cli_campaign(tmp_path)
    for olean in ("c" * 63, None):
        assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(olean_sha256=olean))) == 2
        assert _node(mroot).checks is None
        assert "olean_sha256" in capsys.readouterr().err


def test_cli_records_closure_isolation(tmp_path):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    c = _node(mroot).checks
    assert c.closure_isolated is True and c.olean_sha256 == OLEAN


def test_cli_non_isolated_check_json_refused_for_pre_cutoff_node(tmp_path, capsys):
    """K5-3b (R-2): RETIRED test_cli_legacy_closure_json_accepted_for_pre_cutoff_node. The legacy, non-isolated form
    went with the three-JSON form; a pre-cutoff node's new record also comes only from an isolated check JSON."""
    mroot = _cli_campaign(tmp_path, created="2026-10-01")
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(isolated=False))) == 2
    assert _node(mroot).checks is None
    assert "not isolated" in capsys.readouterr().err


@pytest.mark.parametrize("how,why", [("null", "missing"), ("absent", "lacks key")])
def test_cli_isolated_closure_without_olean_refused_as_missing(tmp_path, how, why, capsys):
    """Cleanup M6: a check JSON with no olean_sha256 is refused, and the message says it is missing (K5-3b: null);
    an absent key is the strict read's refusal."""
    mroot = _cli_campaign(tmp_path)
    doc = check_doc(mroot, top=dict(olean_sha256=None))
    if how == "absent":
        del doc["olean_sha256"]
    assert check_record(mroot, tmp_path, doc) == 2
    assert _node(mroot).checks is None
    err = capsys.readouterr().err
    assert why in err and "None" not in err, err


# ---------------------------------------------------------------------------
# Step 5 Task 6: the semantic theorem tie. For a post-cutoff node, the [checks] fingerprint must
# equal the node's FROZEN statement fingerprint (FREEZE.toml [fingerprints]); none frozen is refused.
# ---------------------------------------------------------------------------

def test_checks_problem_passes_on_the_frozen_fingerprint(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    _statement_for(tmp_path, node, fingerprint=FPRINT)
    assert checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(_art_sha(tmp_path, node),
                                                                          theorem="t"))) == ""


def test_checks_problem_refuses_a_mismatched_fingerprint(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    _statement_for(tmp_path, node, fingerprint="f" * 64)
    problem = checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(_art_sha(tmp_path, node),
                                                                             theorem="t")))
    assert problem.startswith("statement fingerprint mismatch") and FPRINT[:16] in problem, problem


@pytest.mark.parametrize("frozen", ["no-freeze", "no-entry"])
def test_checks_problem_refuses_an_unfrozen_fingerprint(tmp_path, frozen):
    from telperion.missions.process import _write_freeze
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    _statement_for(tmp_path, node, fingerprint=None)
    if frozen == "no-entry":
        _write_freeze(tmp_path, {"version": 1, "frozen": "2026-10-29", "identity": "i", "session": "s",
                                 "statements": {"t": "0" * 64}})
    problem = checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(_art_sha(tmp_path, node),
                                                                             theorem="t")))
    assert problem.startswith("statement fingerprint not frozen"), problem


def test_checks_problem_refuses_an_untrustworthy_freeze(tmp_path):
    from telperion.missions.process import freeze_path
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = minimal_proved_node(tmp_path, heavy=False)
    _statement_for(tmp_path, node, fingerprint=None)
    freeze_path(tmp_path).symlink_to("elsewhere.toml")
    problem = checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(_art_sha(tmp_path, node),
                                                                             theorem="t")))
    assert problem.startswith("statement fingerprint not frozen: FREEZE.toml is a symlink"), problem


def test_checks_problem_pre_cutoff_node_has_no_fingerprint_tie(tmp_path):
    from telperion.missions.provenance import checks_problem
    from missions_fixtures import minimal_proved_node
    node = dataclasses.replace(minimal_proved_node(tmp_path, heavy=False), created="2026-10-01")
    _statement_for(tmp_path, node, fingerprint=None)
    assert checks_problem(tmp_path, dataclasses.replace(node, checks=_rec(_art_sha(tmp_path, node),
                                                                          theorem="t"))) == ""


def test_grant_refused_on_a_fingerprint_that_is_not_the_frozen_one(tmp_path):
    root = _grant_campaign(tmp_path, created="2026-10-29")
    node = load_node(root / "nodes" / "Demo_ck.toml")
    freeze(root, identity="gate@test", session="gate-session", date="2026-10-29",
           fingerprints=_fps({"Demo_ck": "f" * 64}))
    _with_checks(root, _rec(_art_sha(root, node)))
    with pytest.raises(GateError, match=r"\[checks\] required .*statement fingerprint mismatch"):
        _grant(root)
    assert load_node(root / "nodes" / "Demo_ck.toml").status == "open"


def test_verify_flags_a_proved_node_whose_frozen_fingerprint_moved(tmp_path):
    """An unfreeze that records a different fingerprint for a granted node: its [checks] no longer tie."""
    from telperion.missions.process import unfreeze
    root = _proved(tmp_path, created="2026-10-29")
    assert _checks_errors(root) == []
    unfreeze(root, author="owner@test", reason="re-fingerprint", readback_identity="reviewer@test",
             date="2026-10-30", fingerprints=_fps({"Demo_ck": "f" * 64}))
    errs = _checks_errors(root)
    assert len(errs) == 1 and "statement fingerprint mismatch" in errs[0], errs


def test_cli_record_refused_on_a_mismatched_frozen_fingerprint(tmp_path, capsys):
    mroot = _cli_campaign(tmp_path, fingerprints=_fps({"Demo_ck": "f" * 64}))
    assert check_record(mroot, tmp_path, check_doc(mroot)) == 2
    assert _node(mroot).checks is None
    assert "statement fingerprint mismatch" in capsys.readouterr().err


@pytest.mark.parametrize("fps", [None, {}])
def test_cli_record_refused_without_a_frozen_fingerprint(tmp_path, capsys, fps):
    if fps is None:                                         # not frozen at all
        mroot = tmp_path / "missions"
        _grant_campaign(mroot, created="2026-10-29", campaign="demo")
    else:                                                   # frozen without --fingerprints
        mroot = _cli_campaign(tmp_path, fingerprints=fps)
    assert check_record(mroot, tmp_path, check_doc(mroot)) == 2
    assert _node(mroot).checks is None
    assert "statement fingerprint not frozen" in capsys.readouterr().err


def test_cli_record_refuses_a_value_mode_fingerprint_json(tmp_path, capsys):
    """K5-3b: check-built fingerprints in type mode by construction; a `mode` key is an unknown key."""
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(mode="value"))) == 2
    assert _node(mroot).checks is None
    assert "mode" in capsys.readouterr().err
    assert check_record(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0


def test_cli_record_pre_cutoff_node_has_no_fingerprint_tie(tmp_path):
    mroot = tmp_path / "missions"
    _grant_campaign(mroot, created="2026-10-01", campaign="demo")    # pre-cutoff, never frozen
    assert check_record(mroot, tmp_path, check_doc(mroot), *SIGNOFF) == 0
    assert _node(mroot).checks.statement_fingerprint == FPRINT


# Task 6 fix round 1 (M2): the fingerprint JSON must name the trusted env the campaign's fingerprints were frozen under.
@pytest.mark.parametrize("env,why", [("8" * 64, "fingerprint computed under a different trusted env"),
                                     (None, "trusted_env_sha256 is missing")])   # None: R-1, the read's refusal
def test_cli_record_refuses_a_fingerprint_from_another_trusted_env(tmp_path, capsys, env, why):
    mroot = _cli_campaign(tmp_path)
    assert check_record(mroot, tmp_path, check_doc(mroot, top=dict(trusted_env_sha256=env))) == 2
    assert _node(mroot).checks is None
    assert why in capsys.readouterr().err
