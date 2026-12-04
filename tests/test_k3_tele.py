"""K-3 K3-0 (K3_SHEET v0.3 addendum 1fb18602; bb RULING_K3_0 61c11897 a-1..a-3; REVIEW_K3_0_ADDENDUM ead3d383
d-1..d-4): the TELE composite section and `examined`, with no Lean.

- TELE prints ONE tagged line per theorem on the probe's own head-unfolded type: `TELE COUNTS <name> <p> <k> <n>`
  (p = TelperionProbe.premises, called through the probe's helper block; k = Prop binders among the first p; n = Prop
  binders of the full non-reducing telescope), or `TELE <MISSING|NOTTHEOREM|UNFOLD_EXHAUSTED|TIMEOUT|FAILED> <name>`.
  No module text is printed. A missing, doubled or malformed line, or a wrong name, is ERROR.
- examined_of ties p to the S3 section's PREMISES for the same theorem (a-2): ERROR, with no examined value, unless
  p == PREMISES, 0 <= k <= n and k <= p. A disagreement is never repaired in Python (d-4).
- A composite TELE needs a same-subject S3 (Q-1: S3 only); PROBE and S3 treat a tagged `TELE ` line as foreign.
  Plans without TELE render byte-identically (md5s taken at 9543b45 before any source edit).
- The rendered text has its own byte fixture (tests/fixtures/k3_render); from K3-2's end a difference is a STOP to
  bb, never a fixture update. The text has never met Lean: first contact is in the K-3 block."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

import pytest

import k3_zoo_v3 as z3
from telperion.checks import negation_probe, vacuity_sections
from telperion.checks.audit import AuditSpec
from telperion.checks.lean_replay import ReplayResult
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel import sections as S
from telperion.kernel import telescope as T
from telperion.kernel.prove_plan import prove_sections
from telperion.kernel.sections import AuditSection, FingerprintSection, ProbeSection, S3Section, TieSection

FIX = Path(__file__).parent / "fixtures" / "k3_render"
MANIFEST = FIX / "MANIFEST.json"
MANIFEST_MD5 = "3bf594742d10cd0ebc15880b1297e9b2"     # the MANIFEST.json written at K3-0
CASES = {"tele_t_partial": lambda: T.render_tele_section("S3Zoo_t_partial.t_partial", "Tele_1")}

TAG = "TR0123456789abcdef0123456789abcdef"
CLOSURE = [["TpK", "olean", "c" * 64]]
SPEC = ProbeSpec("TpK", "TpK.t")


def _md5(b: bytes) -> str:
    return hashlib.md5(b).hexdigest()


def _view(lines, status="OK"):
    return ReplayResult(status, "d", list(lines), "", ["propext"], [], "d" * 64, CLOSURE, "e" * 64)


def _s3_lines(premises=2):
    return [f"PREMISES {premises}", "FALSE FAILED linarith failed", "NEGATION SUCCESS", "ELAB PASS", "TRIV NONE",
            "HEAD OK Eq", "V8 PASS", "V5 DONE empty= unknown= skipped="]


def _s3(premises=2):
    return vacuity_sections.columns(_s3_lines(premises), False)


def _counts(p, k, n):
    return T.TeleResult("COUNTS", p, k, n)


# ---------------------------------------------------------------- render (a-1; conditions 2 and 3)
def _callback_part(src: str) -> str:
    return src.split("def TelperionProbe.targetStr", 1)[1]


def test_render_includes_the_probe_helper_block_verbatim_and_premises_once():
    src = T.render_tele_section("TpK.t", "Tele_1")
    helpers = negation_probe._HELPERS_TEMPLATE.replace("__HEARTBEATS__", str(negation_probe.HEARTBEATS))
    assert src.count(helpers) == 1
    assert src.count("partial def premises") == 1 and src.count("def premises") == 1
    assert "TelperionProbe.unfoldHeads (← getEnv) 1000 info.type" in src
    assert "let p := TelperionProbe.premises ty" in src


def test_render_uses_the_probe_target_expression_and_a_checked_name_string():
    src = T.render_tele_section("TpK.t", "Tele_1")
    assert f"def TelperionProbe.target : Lean.Name := {negation_probe._lean_name_expr('TpK.t')}" in src
    assert 'def TelperionProbe.targetStr : String := "TpK.t"' in src
    assert src.startswith("namespace TelperionK.Tele_1\n") and src.rstrip().endswith("end TelperionK.Tele_1")


def test_render_callback_prints_no_module_text():
    cb = _callback_part(T.render_tele_section("TpK.t", "Tele_1"))
    assert "TelperionProbe.budget" not in cb and "toMessageData" not in cb and "{msg}" not in cb
    printed = re.findall(r'TelperionReplay\.line\s+(s!"[^"\n]*"|\S+)', cb)
    assert printed and all(p.startswith('s!"TELE ') for p in printed), printed
    assert "forallBoundedTelescope ty (some p)" in cb and "forallTelescope ty" in cb
    assert cb.count("isProp (← inferType x)") == 1


@pytest.mark.parametrize("bad", ["", "TpK..t", "TpK.t x", "TpK.«t»", "TpK.def", "1t", "TpK.t\nend"])
def test_render_refuses_a_name_the_trust_rule_refuses(bad):
    with pytest.raises(ValueError):
        T.render_tele_section(bad, "Tele_1")


def test_render_is_byte_identical_to_the_fixture():
    man = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert MANIFEST_MD5 is not None, "pin MANIFEST_MD5 after the first --write"
    assert _md5(MANIFEST.read_bytes()) == MANIFEST_MD5
    assert set(man["files"]) == set(CASES)
    for name, fn in CASES.items():
        data = (FIX / f"{name}.lean").read_bytes()
        assert _md5(data) == man["files"][name], name
        assert fn().encode("utf-8") == data, f"{name}: a difference is a STOP to bb, never a fixture update"


# ---------------------------------------------------------------- parse (the TIE pattern)
@pytest.mark.parametrize("line,want", [
    ("TELE COUNTS TpK.t 2 1 2", ("COUNTS", 2, 1, 2)),
    ("TELE COUNTS TpK.t 0 0 0", ("COUNTS", 0, 0, 0)),
    ("TELE MISSING TpK.t", ("MISSING", None, None, None)),
    ("TELE NOTTHEOREM TpK.t", ("NOTTHEOREM", None, None, None)),
    ("TELE UNFOLD_EXHAUSTED TpK.t", ("UNFOLD_EXHAUSTED", None, None, None)),
    ("TELE TIMEOUT TpK.t", ("TIMEOUT", None, None, None)),
    ("TELE FAILED TpK.t", ("FAILED", None, None, None)),
])
def test_parse_each_well_formed_line(line, want):
    r = T.parse_tele(_view([line]), "TpK.t")
    assert (r.status, r.p, r.k, r.n) == want


@pytest.mark.parametrize("lines,why", [
    ([], "0 tagged lines"),
    (["TELE COUNTS TpK.t 2 1 2", "TELE COUNTS TpK.t 2 1 2"], "2 tagged lines"),
    (["TELE COUNTS TpK.t 2 1"], "malformed"),
    (["TELE COUNTS TpK.t 2 1 2 9"], "malformed"),
    (["TELE COUNTS TpK.t +2 1 2"], "malformed"),
    (["TELE COUNTS TpK.t -1 0 0"], "malformed"),
    (["TELE COUNTS TpK.t 02 1 2"], "malformed"),
    (["TELE COUNTS TpK.t  2 1 2"], "malformed"),
    (["TELE FAILED TpK.t deterministic timeout"], "malformed"),
    (["TELE COUNTS TpK.u 2 1 2"], "name"),
    (["TELE SOMETHING TpK.t"], "malformed"),
])
def test_parse_errors(lines, why):
    r = T.parse_tele(_view(lines), "TpK.t")
    assert r.status == "ERROR" and why in r.detail and r.p is None
    assert T.examined_of(r, _s3(2)).startswith("ERROR(")


def test_parse_a_refused_replay_is_error():
    r = T.parse_tele(_view(["TELE COUNTS TpK.t 2 1 2"], status="FAILED"), "TpK.t")
    assert r.status == "ERROR" and "replay FAILED" in r.detail


# ---------------------------------------------------------------- examined_of (a-2; d-4: one test per bound)
@pytest.mark.parametrize("pkn,prem,want", [
    ((2, 1, 2), 2, "PARTIAL(1 of 2)"),
    ((2, 1, 1), 2, "1/1"),
    ((1, 0, 3), 1, "UNEXAMINED(0 of 3)"),
    ((2, 0, 2), 2, "UNEXAMINED(0 of 2)"),
    ((0, 0, 0), 0, "N/A(no hypotheses)"),
    ((3, 0, 0), 3, "N/A(no hypotheses)"),
    ((3, 3, 3), 3, "3/3"),
])
def test_examined_forms(pkn, prem, want):
    assert T.examined_of(_counts(*pkn), _s3(prem)) == want


def test_bound_p_equals_s3_premises():
    got = T.examined_of(_counts(3, 1, 2), _s3(2))
    assert got == "ERROR(p=3 differs from S3 PREMISES 2)"


def test_bound_k_at_most_n():
    got = T.examined_of(_counts(2, 2, 1), _s3(2))
    assert got == "ERROR(k=2 exceeds n=1)"


def test_bound_k_at_most_p():
    got = T.examined_of(_counts(1, 2, 3), _s3(1))
    assert got == "ERROR(k=2 exceeds p=1)"


def test_bound_counts_are_naturals():
    for p, k, n in ((-1, 0, 0), (0, -1, 0), (0, 0, -1), (True, 0, 0), (1.0, 0, 0), (None, 0, 0)):
        assert T.examined_of(T.TeleResult("COUNTS", p, k, n), _s3(0)).startswith("ERROR("), (p, k, n)


def test_s3_without_premises_is_error():
    cols = vacuity_sections.columns(["MISSING"], False)
    assert cols.PREMISES is None
    assert T.examined_of(_counts(2, 1, 2), cols) == "ERROR(S3 printed no PREMISES count)"


def test_tele_without_its_s3_is_error():
    assert T.examined_of(_counts(2, 1, 2), None) == "ERROR(no S3 section for the same theorem)"


@pytest.mark.parametrize("status", ["MISSING", "NOTTHEOREM", "UNFOLD_EXHAUSTED", "TIMEOUT", "FAILED", "ERROR"])
def test_tele_not_counts_is_error(status):
    got = T.examined_of(T.TeleResult(status, detail="x"), _s3(2))
    assert got.startswith(f"ERROR(TELE {status}")


def test_the_non_composite_text():
    assert T.EXAMINED_NONCOMPOSITE == "examined: not available (non-composite run)"
    assert T.examined_of(None, _s3(2)) == T.EXAMINED_NONCOMPOSITE
    assert T.examined_of(None, None) == T.EXAMINED_NONCOMPOSITE


def test_no_error_value_reads_like_an_examined_form():
    errs = [T.examined_of(_counts(3, 1, 2), _s3(2)), T.examined_of(_counts(2, 2, 1), _s3(2)),
            T.examined_of(T.TeleResult("FAILED"), _s3(2))]
    for e in errs:
        assert re.fullmatch(r"ERROR\([^()]*\)", e) and not re.search(r"\d+/\d+|of \d+\)$", e), e


# ---------------------------------------------------------------- the composite (KEYS, order, pairing)
def test_keys_and_namespace():
    assert S.KEYS == ("AUDIT", "TIE", "FP", "PROBE", "S3", "TELE")
    assert K._ORDER["TELE"] == K._ORDER["S3"] == K._ORDER["PROBE"]
    src = K.render_composite([S3Section(SPEC), T.TeleSection(SPEC)])
    assert "namespace TelperionK.Tele_1\n" in src
    assert 'TelperionK.runSection "TELE" 1 (TelperionK.Tele_1.run)' in src


def test_tele_needs_a_same_subject_s3():
    with pytest.raises(ValueError, match="TELE .*S3"):
        K.render_composite([T.TeleSection(SPEC)])
    with pytest.raises(ValueError, match="TELE .*S3"):
        K.render_composite([ProbeSection(SPEC), T.TeleSection(SPEC)])          # Q-1: S3 only
    with pytest.raises(ValueError, match="TELE .*S3"):
        K.render_composite([S3Section(ProbeSpec("TpK", "TpK.u")), T.TeleSection(SPEC)])
    K.render_composite([T.TeleSection(SPEC), S3Section(SPEC)])                   # either order among probes


def test_tele_order_duplicate_and_witness():
    a = AuditSection(AuditSpec(imports=("TpK",), targets=("TpK.t",)), nonce="a" * 32)
    with pytest.raises(ValueError, match="order"):
        K.render_composite([S3Section(SPEC), T.TeleSection(SPEC), a])
    with pytest.raises(ValueError, match="duplicate"):
        K.render_composite([S3Section(SPEC), T.TeleSection(SPEC), T.TeleSection(SPEC)])
    with pytest.raises(ValueError, match="witness"):
        T.TeleSection(ProbeSpec("TpK", "TpK.t", witness="⟨0, le_rfl, trivial⟩"))


def _plans():
    a, f = "a" * 32, "f" * 32
    return {"k1": [AuditSection(AuditSpec(imports=("TpK",), targets=("TpK.t",)), nonce=a),
                   FingerprintSection(["TpK.t"], nonce=f), ProbeSection(SPEC)],
            "s3": [S3Section(SPEC)],
            "probe_s3": [ProbeSection(SPEC), S3Section(SPEC)],
            "k2": prove_sections("0123456789abcdef", audit_nonce=a, fp_nonce=f)}


# md5 of render_composite for each plan, taken at 9543b45 (tree = f74c8d8's src) BEFORE any K3-0 source edit
BEFORE = {"k1": "d17215ec65cd364f41793327474068a8", "s3": "52d69b8d3c295526f7bcc032fa725ab7",
          "probe_s3": "fb2bcb7980ee15815c413d4648e5680c", "k2": "c89f3f7bfee55f120771ee638825f5ce"}


@pytest.mark.parametrize("name", sorted(BEFORE))
def test_plans_without_tele_render_byte_identically(name):
    assert _md5(K.render_composite(_plans()[name]).encode("utf-8")) == BEFORE[name]


# ---------------------------------------------------------------- foreign lines (U-5)
def _out(items):
    rows = [f"{TAG}-REPLAY OK modules=[TpK] constants=3 declared=[] axioms=[propext]"]
    rows += [(f"{TAG}-{t}" if tagged else t) for t, tagged in items]
    rows.append(f"{TAG}-DONE")
    return "\n".join(rows) + "\n"


def _sec(key, i, body, tagged=True):
    return [(f"SEC {key} {i} BEGIN", True), *[(t, tagged) for t in body], (f"SEC {key} {i} END", True)]


def _replay(output):
    lines = [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", output)][1:-1]
    r = ReplayResult("OK", "modules=[TpK] constants=3 declared=[] axioms=[propext]", lines, output, ["propext"], [],
                     "d" * 64, CLOSURE, "e" * 64)
    r.tag = TAG
    return r


def _run(s3_body, tele_body, tele_tagged=True, premises=2):
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    out = _out(_sec("S3", 0, s3_body) + _sec("TELE", 1, tele_body, tagged=tele_tagged))
    res = K.section_results(secs, _replay(out))
    return secs, res


def test_a_tele_line_in_an_s3_slice_is_foreign():
    secs, res = _run(_s3_lines(2) + ["TELE COUNTS TpK.t 2 1 2"], ["TELE COUNTS TpK.t 2 1 2"])
    assert "foreign protocol line" in res[0].detail and res[0].V3 == "ERROR"
    assert T.tele_examined(secs, res) == {"TpK.t": "ERROR(S3 printed no PREMISES count)"}


def test_a_tele_line_in_a_probe_slice_is_foreign():
    out = _out(_sec("PROBE", 0, ["PREMISES 0", "FALSE FAILED x", "NEGATION SUCCESS", "TELE COUNTS TpK.t 0 0 0"]))
    (got,) = K.section_results([ProbeSection(SPEC)], _replay(out))
    assert got.verdict == "ERROR" and "foreign protocol line" in got.detail


def test_tie_already_treats_a_tele_line_as_foreign():
    assert TieSection("0123456789abcdef").foreign("TELE COUNTS TpK.t 2 1 2", True)


@pytest.mark.parametrize("body,tagged", [(["TELE COUNTS TpK.t 2 1 2", "PREMISES 2"], True),
                                         (["TELE COUNTS TpK.t 2 1 2", "@@" + "a" * 32 + "\tverdict\tPASS"], True),
                                         (["FP-BEGIN " + "f" * 32 + " TpK.t"], False)])
def test_other_protocol_lines_in_a_tele_slice_are_foreign(body, tagged):
    if tagged:
        secs, res = _run(_s3_lines(2), body)
    else:
        secs = [S3Section(SPEC), T.TeleSection(SPEC)]
        out = _out(_sec("S3", 0, _s3_lines(2)) + [("SEC TELE 1 BEGIN", True), ("TELE COUNTS TpK.t 2 1 2", True),
                                                   (body[0], False), ("SEC TELE 1 END", True)])
        res = K.section_results(secs, _replay(out))
    assert res[1].status == "ERROR" and "foreign protocol line" in res[1].detail
    assert T.tele_examined(secs, res)["TpK.t"].startswith("ERROR(TELE ERROR")


def test_an_untagged_raw_line_in_a_tele_slice_is_not_foreign():
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    out = _out(_sec("S3", 0, _s3_lines(2)) + [("SEC TELE 1 BEGIN", True), ("TELE COUNTS TpK.t 2 1 2", True),
                                               ("some elaborator noise", False), ("SEC TELE 1 END", True)])
    res = K.section_results(secs, _replay(out))
    assert res[1].status == "COUNTS"


# ---------------------------------------------------------------- end to end (synthetic): the tie through section_results
def test_end_to_end_the_tie_gives_examined():
    secs, res = _run(_s3_lines(2), ["TELE COUNTS TpK.t 2 1 2"])
    assert res[0].PREMISES == 2 and res[1].status == "COUNTS"
    assert T.tele_examined(secs, res) == {"TpK.t": "PARTIAL(1 of 2)"}


def test_end_to_end_a_disagreement_is_error_not_repaired():
    secs, res = _run(_s3_lines(1), ["TELE COUNTS TpK.t 2 1 2"])
    assert T.tele_examined(secs, res) == {"TpK.t": "ERROR(p=2 differs from S3 PREMISES 1)"}


def test_end_to_end_a_raised_tele_section_is_error():
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    out = _out(_sec("S3", 0, _s3_lines(2)) + [("SEC TELE 1 BEGIN", True), ("SEC TELE 1 RAISED boom", True),
                                               ("SEC TELE 1 END", True)])
    res = K.section_results(secs, _replay(out))
    assert res[1].status == "ERROR" and T.tele_examined(secs, res)["TpK.t"].startswith("ERROR(TELE ERROR")


def test_tele_examined_lists_only_tele_subjects():
    secs, res = _run(_s3_lines(2), ["TELE COUNTS TpK.t 2 1 2"])
    assert set(T.tele_examined(secs, res)) == {"TpK.t"}
    assert T.tele_examined([S3Section(SPEC)], [_s3(2)]) == {}


# ---------------------------------------------------------------- the block line (condition 4; d-2), registered now
# p/k/n per theorem. t_partial and bernoulli_k2 are bb's (ruling 61c11897); t_inst and t_after_arrow derived by the
# rule and checked by bb's reading (ead3d383); t_r2 2/0/2 and v23_root_num 0/0/0 added by d-2. None is measured.
BLOCK_PKN = {
    "S3Zoo_t_partial.t_partial": ((2, 1, 2), "PARTIAL(1 of 2)"),
    "S3Zoo_t_inst.t_inst": ((2, 1, 1), "1/1"),
    "S3Zoo_t_after_arrow.t_after_arrow": ((1, 0, 3), "UNEXAMINED(0 of 3)"),
    "S3Zoo_t_r2.t_r2": ((2, 0, 2), "UNEXAMINED(0 of 2)"),            # through t_r2_stmt (unfoldHeads): Door A
    "S3bCorpus_Bernoulli.bernoulli_k2": ((2, 1, 1), "1/1"),
    "S3bCorpus_PadicValuation.v23_root_num": ((0, 0, 0), "N/A(no hypotheses)"),
}
# d-2: the corpus rows' source files (s3/s3b/corpus/src, the frozen S3b corpus), by md5
BLOCK_SOURCES = {"S3bCorpus_Bernoulli.lean": "f6a6b60c2ef94e9abfc6ce434646b46d",
                 "S3bCorpus_PadicValuation.lean": "46ae7e0a4dedeb4510e80e824a79ef55"}


@pytest.mark.parametrize("thm", sorted(BLOCK_PKN))
def test_block_rows_examined(thm):
    (p, k, n), want = BLOCK_PKN[thm]
    assert T.examined_of(_counts(p, k, n), _s3(p)) == want


@pytest.mark.parametrize("row", ["t_partial", "t_inst", "t_after_arrow", "t_r2"])
def test_block_rows_agree_with_k3_1s_registration(row):
    (_, want) = BLOCK_PKN[f"S3Zoo_{row}.{row}"]
    assert z3.REG[row]["today"]["examined"] == want
    assert next(r for r in z3.ZOO_V3 if r.name == row).module == f"S3Zoo_{row}"


def test_block_sources_are_named_by_md5():
    assert all(re.fullmatch(r"[0-9a-f]{32}", v) for v in BLOCK_SOURCES.values())


def write() -> None:
    """Create the fixture and MANIFEST.json from the CURRENT renderer (create-exclusive)."""
    FIX.mkdir(parents=True, exist_ok=False)
    files = {}
    for name, fn in CASES.items():
        data = fn().encode("utf-8")
        with open(FIX / f"{name}.lean", "xb") as fh:
            fh.write(data)
        files[name] = _md5(data)
    with open(MANIFEST, "x", encoding="utf-8") as fh:
        json.dump({"files": files}, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        write()
        print(_md5(MANIFEST.read_bytes()))
