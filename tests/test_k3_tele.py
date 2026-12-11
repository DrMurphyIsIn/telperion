"""K-3 K3-0 and K3-2: the TELE composite section, `examined` and the full-premise columns, with no Lean.

K3-0 (K3_SHEET v0.3 addendum 1fb18602; bb RULING_K3_0 61c11897 a-1..a-3; REVIEW_K3_0_ADDENDUM ead3d383 d-1..d-4) and
K3-2 (K3_SHEET v0.4 2670aede; bb RULING_K3_2_B1 f3e86a7b, e-1..e-4, Q-B, Q-C; B1 (i) and (ii) confirmed by the user):
- TELE prints, per theorem, on the probe's own head-unfolded type, exactly three tagged lines in order:
  `TELE COUNTS <name> <p> <k> <n> <m>`, `TELE FALSE <name> <status>`, `TELE TRIV <name> <status>`; or exactly one
  line alone: `TELE MISSING|NOTTHEOREM|UNFOLD_EXHAUSTED <name>` or `TELE COUNTS <name> FAILED|TIMEOUT|RUNTIME` (e-2).
  p = TelperionProbe.premises (the probe's helper block); k = Prop binders among the first p; n = Prop binders and
  m = ALL binders of the full non-reducing telescope (Q-B). FALSE and TRIV run on all m binders (B1 (i)), calling
  S3's helper block (Q-C). No module text is printed: FALSE says CLEAN or UNCLEAN, TRIV a battery index.
- examined_of ties p to the S3 section's PREMISES (a-2) and checks p <= m, n <= m, n - k <= m - p: ERROR, with no
  value, otherwise. A disagreement is never repaired in Python (d-4).
- full_columns: V3FULL (ordinary: the FALSE mapping; a literal False conclusion: N/A(refutation), B1 (ii)),
  V3FULL[probe] (refutation only), examined[full], V6FULL (printed; a FLAG on a refutation is a flag in the column,
  e-1). same_telescope: when p = m, V3FULL (or V3FULL[probe]) must equal S3's V3 and V6FULL S3's V6 (sheet section 4).
- A composite TELE needs a same-subject S3 (Q-1: S3 only); PROBE and S3 treat a tagged `TELE ` line as foreign.
  Plans without TELE render byte-identically (md5s taken at 9543b45 before any source edit).
- The rendered text has its own byte fixture (tests/fixtures/k3_render), re-written in K3-2's commit (Q-B); from
  K3-2's end a difference is a STOP to bb, never a fixture update. The text has never met Lean: first contact is in
  the K-3 block, where a registered row off its registration is a STOP (c-K3-0-2)."""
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
MANIFEST_MD5 = "4578a5d6ecabf9a6965e48e571cf85b4"   # G7-8i; G7-8d 345fba11; G7-7d 49fa7443; G7-7c 0c9ae04a
CASES = {"tele_t_partial": lambda: T.render_tele_section("S3Zoo_t_partial.t_partial", "Tele_1")}

TAG = "TR0123456789abcdef0123456789abcdef"
CLOSURE = [["TpK", "olean", "c" * 64]]
SPEC = ProbeSpec("TpK", "TpK.t")


def _md5(b: bytes) -> str:
    return hashlib.md5(b).hexdigest()


def _view(lines, status="OK"):
    return ReplayResult(status, "d", list(lines), "", ["propext"], [], "d" * 64, CLOSURE, "e" * 64)


def _s3_lines(premises=2, false="FALSE FAILED linarith failed", triv="TRIV NONE", head="HEAD OK Eq",
              v5="V5 DONE empty= unknown= skipped="):
    return [f"PREMISES {premises}", false, "NEGATION SUCCESS", "ELAB PASS", triv, head, "V8 PASS", v5]


def _s3(premises=2, **kw):
    return vacuity_sections.columns(_s3_lines(premises, **kw), False)


V5_NONE = "DONE self= hyp= unknown= skipped="
INNER_NONE = "TELE INNER TpK.t 0 0 0 0 NONE"          # G7-2: TeleSection.parse (the live path) requires INNER


def _tele(p, k, n, m, false="FAILED", triv="NONE", name="TpK.t", v5=V5_NONE):
    return [f"TELE COUNTS {name} {p} {k} {n} {m}", f"TELE FALSE {name} {false}", f"TELE TRIV {name} {triv}",
            f"TELE V5 {name} {v5}"]


def _counts(p, k, n, m, false="FAILED", triv="NONE", v5=V5_NONE):
    return T.TeleResult("COUNTS", p, k, n, m, false, triv, v5)


# ---------------------------------------------------------------- render (a-1; Q-C; conditions 2 and 3)
def _callback_part(src: str) -> str:
    return src.split("def TelperionProbe.targetStr", 1)[1]


def test_render_includes_the_probe_helper_block_verbatim_and_premises_once():
    src = T.render_tele_section("TpK.t", "Tele_1")
    helpers = negation_probe._HELPERS_TEMPLATE.replace("__HEARTBEATS__", str(negation_probe.HEARTBEATS))
    assert src.count(helpers) == 1
    assert src.count("partial def premises") == 1 and src.count("def premises") == 1
    assert "TelperionProbe.unfoldHeads (← getEnv) 1000 info.type" in src
    assert "let p := TelperionProbe.premises ty" in src


def test_render_includes_s3s_helper_block_verbatim_and_calls_it():
    """Q-C: S3's helper block is the same Python object, included once; TELE calls trivGoal/trivOne/check/clean."""
    src = T.render_tele_section("TpK.t", "Tele_1")
    assert src.count(vacuity_sections._HELPERS) == 1
    assert src.count("def trivGoal") == 1 and src.count("def trivOne") == 1 and src.count("def check ") == 1
    cb = _callback_part(src)
    for call in ("TelperionS3.trivGoal ty m", "TelperionS3.trivBattery", "TelperionS3.trivOne", "TelperionS3.check",
                 "TelperionS3.clean"):
        assert call in cb, call
    assert f"`(tactic| {negation_probe.FALSE_TACTIC})" in cb
    assert "`_telperion_tele_false" in cb and "_telperion_s3_" not in cb


def test_render_uses_the_probe_target_expression_and_a_checked_name_string():
    src = T.render_tele_section("TpK.t", "Tele_1")
    assert f"def TelperionProbe.target : Lean.Name := {negation_probe._lean_name_expr('TpK.t')}" in src
    assert 'def TelperionProbe.targetStr : String := "TpK.t"' in src
    assert src.startswith("namespace TelperionK.Tele_1\n") and src.rstrip().endswith("end TelperionK.Tele_1")


def test_render_callback_prints_no_module_text():
    cb = _callback_part(T.render_tele_section("TpK.t", "Tele_1"))
    assert "TelperionProbe.budget" not in cb and "toMessageData" not in cb and "{msg}" not in cb
    assert "axs.toList" not in cb and "{axs}" not in cb                  # FALSE prints CLEAN/UNCLEAN, never names
    printed = re.findall(r'TelperionReplay\.line\s+\(?(s!"[^"\n]*"|\S+)', T.render_tele_section("TpK.t", "Tele_1"))
    tele = [p for p in printed if "TELE" in p]
    assert tele and all(p.startswith('s!"TELE ') for p in tele), tele
    assert "forallBoundedTelescope ty (some p)" in cb and cb.count("forallTelescope ty") == 3   # COUNTS, FALSE, V5
    assert "userName" not in cb                                         # K3-3c: V5 prints positions, never names
    assert cb.count("isProp (← inferType x)") == 1


def test_render_each_kind_has_its_own_budget():
    src = T.render_tele_section("TpK.t", "Tele_1")
    sig = "def kind {α : Type} (k tgt : String)"              # TelperionTele.kind (TelperionProbe.kind is another)
    assert src.count(sig) == 1 and "maxHeartbeats := " in src.split(sig, 1)[1].split("\n\n", 1)[0]
    cb = _callback_part(src)
    assert [m.group(1) for m in re.finditer(r'TelperionTele\.kind "(\w+)"', cb)] == ["COUNTS", "FALSE", "TRIV", "V5",
                                                                           "INNER"]   # G7-2


@pytest.mark.parametrize("bad", ["", "TpK..t", "TpK.t x", "TpK.«t»", "TpK.def", "1t", "TpK.t\nend"])
def test_render_refuses_a_name_the_trust_rule_refuses(bad):
    with pytest.raises(ValueError):
        T.render_tele_section(bad, "Tele_1")


def test_the_s3_text_is_unchanged_by_tele():
    """Q-C: the S3 callback stays byte-identical (its K-1 fixture pins the bytes; here: TELE takes nothing from it)."""
    s3 = vacuity_sections.render_s3_section("TpK.t", "S3_0")
    assert "TELE" not in s3 and "TelperionTele" not in s3


def test_render_is_byte_identical_to_the_fixture():
    man = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert MANIFEST_MD5 is not None, "pin MANIFEST_MD5 after the K3-2 rewrite"
    assert _md5(MANIFEST.read_bytes()) == MANIFEST_MD5
    assert set(man["files"]) == set(CASES)
    for name, fn in CASES.items():
        data = (FIX / f"{name}.lean").read_bytes()
        assert _md5(data) == man["files"][name], name
        assert fn().encode("utf-8") == data, f"{name}: a difference is a STOP to bb, never a fixture update"


# ---------------------------------------------------------------- parse (the TIE pattern; e-2)
def test_parse_four_lines():
    r = T.parse_tele(_view(_tele(2, 1, 2, 3, "PROVED CLEAN", "FLAG 3", v5="DONE self=2 hyp= unknown= skipped=")),
                     "TpK.t")
    assert (r.status, r.p, r.k, r.n, r.m, r.false, r.triv, r.v5) == \
        ("COUNTS", 2, 1, 2, 3, "PROVED CLEAN", "FLAG 3", "DONE self=2 hyp= unknown= skipped=")


@pytest.mark.parametrize("false", ["PROVED CLEAN", "PROVED UNCLEAN", "INCOMPLETE", "FAILED", "TIMEOUT", "RUNTIME"])
def test_parse_each_false_status(false):
    assert T.parse_tele(_view(_tele(0, 0, 0, 0, false)), "TpK.t").false == false


@pytest.mark.parametrize("triv", ["FLAG 0", "FLAG 7", "NONE", "NA nohyp", "NA depends", "FAILED", "TIMEOUT",
                                  "RUNTIME"])
def test_parse_each_triv_status(triv):
    assert T.parse_tele(_view(_tele(0, 0, 0, 0, triv=triv)), "TpK.t").triv == triv


@pytest.mark.parametrize("line,status", [
    ("TELE MISSING TpK.t", "MISSING"),
    ("TELE NOTTHEOREM TpK.t", "NOTTHEOREM"),
    ("TELE UNFOLD_EXHAUSTED TpK.t", "UNFOLD_EXHAUSTED"),
    ("TELE COUNTS TpK.t FAILED", "COUNTS FAILED"),
    ("TELE COUNTS TpK.t TIMEOUT", "COUNTS TIMEOUT"),
    ("TELE COUNTS TpK.t RUNTIME", "COUNTS RUNTIME"),
])
def test_parse_each_line_alone(line, status):
    """e-2: a refusal or a failed COUNTS (m unknown, so no TRIV) is the slice's one line."""
    r = T.parse_tele(_view([line]), "TpK.t")
    assert (r.status, r.p, r.m, r.false, r.triv) == (status, None, None, None, None)


@pytest.mark.parametrize("lines,why", [
    ([], "0 tagged lines"),
    (["TELE COUNTS TpK.t 2 1 2 3"], "COUNTS without FALSE and TRIV"),
    (_tele(2, 1, 2, 3)[:2], "2 tagged lines"),
    (_tele(2, 1, 2, 3)[:3], "3 tagged lines"),                         # K3-3c: COUNTS, FALSE, TRIV and V5
    (_tele(2, 1, 2, 3) + ["TELE TRIV TpK.t NONE"], "5 tagged lines"),
    ([_tele(2, 1, 2, 3)[i] for i in (1, 0, 2, 3)], "out of order"),
    ([_tele(2, 1, 2, 3)[i] for i in (0, 2, 1, 3)], "out of order"),
    ([_tele(2, 1, 2, 3)[i] for i in (0, 1, 3, 2)], "out of order"),
    (["TELE COUNTS TpK.t FAILED", "TELE FALSE TpK.t FAILED", "TELE TRIV TpK.t NONE", f"TELE V5 TpK.t {V5_NONE}"],
     "out of order"),
    (["TELE MISSING TpK.t", "TELE FALSE TpK.t FAILED", "TELE TRIV TpK.t NONE", f"TELE V5 TpK.t {V5_NONE}"],
     "out of order"),
    (["TELE MISSING TpK.t", "TELE MISSING TpK.t"], "2 tagged lines"),
    (["TELE FALSE TpK.t FAILED"], "cannot stand alone"),
    (["TELE TRIV TpK.t NONE"], "cannot stand alone"),
    (["TELE COUNTS TpK.t 2 1 2"], "malformed"),
    (["TELE COUNTS TpK.t 2 1 2 3 4"] + _tele(2, 1, 2, 3)[1:], "malformed"),
    (["TELE COUNTS TpK.t +2 1 2 3"] + _tele(2, 1, 2, 3)[1:], "malformed"),
    (["TELE COUNTS TpK.t 02 1 2 3"] + _tele(2, 1, 2, 3)[1:], "malformed"),
    (["TELE COUNTS TpK.t  2 1 2 3"] + _tele(2, 1, 2, 3)[1:], "malformed"),
    (_tele(2, 1, 2, 3, false="PROVED axioms=[propext]"), "malformed"),
    (_tele(2, 1, 2, 3, false="FAILED deterministic timeout"), "malformed"),
    (_tele(2, 1, 2, 3, triv="FLAG 8"), "battery index"),
    (_tele(2, 1, 2, 3, triv="FLAG 03"), "malformed"),
    (_tele(2, 1, 2, 3, triv="NA because"), "malformed"),
    (["TELE COUNTS TpK.t TIMEOUT x"], "malformed"),
    (["TELE SOMETHING TpK.t"], "malformed"),
    (_tele(2, 1, 2, 3, name="TpK.u"), "name"),
    ([_tele(2, 1, 2, 3)[0], "TELE FALSE TpK.u FAILED", *_tele(2, 1, 2, 3)[2:]], "name"),
    (_tele(2, 1, 2, 3)[:3] + ["TELE V5 TpK.u FAILED"], "name"),
    (["TELE V5 TpK.t FAILED"], "cannot stand alone"),
    (_tele(2, 1, 2, 3, v5="DONE self=1"), "malformed"),
    (_tele(2, 1, 2, 3, v5="DONE self=x hyp= unknown= skipped="), "malformed"),
    (_tele(2, 1, 2, 3, v5="DONE self= hyp=2 unknown= skipped="), "malformed"),          # a hyp entry names its source
    (_tele(2, 1, 2, 3, v5="DONE self= hyp=2: unknown= skipped="), "malformed"),
    (_tele(2, 1, 2, 3, v5="DONE self=01 hyp= unknown= skipped="), "malformed"),
    (_tele(2, 1, 2, 3, v5="FAILED x"), "malformed"),
    (_tele(2, 1, 2, 3, v5="DONE self=3 hyp= unknown= skipped="), "position"),          # 3 is not below m = 3
    (_tele(2, 1, 2, 3, v5="DONE self= hyp=1:3 unknown= skipped="), "position"),
    (_tele(2, 1, 2, 3, v5="DONE self=1 hyp=1:0 unknown= skipped="), "position"),       # 1 listed twice
    (_tele(2, 1, 2, 3, v5="DONE self=1,1 hyp= unknown= skipped="), "position"),
    (_tele(2, 1, 2, 3, v5="DONE self= hyp=2:2 unknown= skipped="), "position"),        # its own source
    (["TELE COUNTS TpK.u FAILED"], "name"),
])
def test_parse_errors(lines, why):
    r = T.parse_tele(_view(lines), "TpK.t")
    assert r.status == "ERROR" and why in r.detail and r.p is None, r
    assert T.examined_of(r, _s3(2)).startswith("ERROR(")


def test_parse_a_refused_replay_is_error():
    r = T.parse_tele(_view(_tele(2, 1, 2, 3), status="FAILED"), "TpK.t")
    assert r.status == "ERROR" and "replay FAILED" in r.detail


# ---------------------------------------------------------------- examined_of (a-2; d-4: one test per bound)
@pytest.mark.parametrize("pknm,prem,want", [
    ((2, 1, 2, 3), 2, "PARTIAL(1 of 2)"),
    ((2, 1, 1, 2), 2, "1/1"),
    ((1, 0, 3, 5), 1, "UNEXAMINED(0 of 3)"),
    ((2, 0, 2, 4), 2, "UNEXAMINED(0 of 2)"),
    ((0, 0, 0, 0), 0, "N/A(no hypotheses)"),
    ((3, 0, 0, 3), 3, "N/A(no hypotheses)"),
    ((3, 3, 3, 3), 3, "3/3"),
    ((4, 2, 4, 6), 4, "PARTIAL(2 of 4)"),
])
def test_examined_forms(pknm, prem, want):
    assert T.examined_of(_counts(*pknm), _s3(prem)) == want


def test_bound_p_equals_s3_premises():
    assert T.examined_of(_counts(3, 1, 2, 4), _s3(2)) == "ERROR(p=3 differs from S3 PREMISES 2)"


def test_bound_k_at_most_n():
    assert T.examined_of(_counts(2, 2, 1, 3), _s3(2)) == "ERROR(k=2 exceeds n=1)"


def test_bound_k_at_most_p():
    assert T.examined_of(_counts(1, 2, 3, 4), _s3(1)) == "ERROR(k=2 exceeds p=1)"


def test_bound_p_at_most_m():
    assert T.examined_of(_counts(3, 1, 1, 2), _s3(3)) == "ERROR(p=3 exceeds m=2)"


def test_bound_n_at_most_m():
    assert T.examined_of(_counts(1, 0, 3, 2), _s3(1)) == "ERROR(n=3 exceeds m=2)"


def test_bound_arrow_hypotheses_fit_the_arrow_binders():
    """n - k Prop binders lie beyond the old split, which has m - p binders."""
    assert T.examined_of(_counts(2, 0, 2, 3), _s3(2)) == "ERROR(n-k=2 exceeds m-p=1)"


def test_bound_counts_are_naturals():
    for p, k, n, m in ((-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1), (True, 0, 0, 1),
                       (1.0, 0, 0, 1), (None, 0, 0, 0), (0, 0, 0, None)):
        assert T.examined_of(T.TeleResult("COUNTS", p, k, n, m, "FAILED", "NONE"), _s3(0)).startswith("ERROR("), \
            (p, k, n, m)


def test_s3_without_premises_is_error():
    cols = vacuity_sections.columns(["MISSING"], False)
    assert cols.PREMISES is None
    assert T.examined_of(_counts(2, 1, 2, 3), cols) == "ERROR(S3 printed no PREMISES count)"


def test_tele_without_its_s3_is_error():
    assert T.examined_of(_counts(2, 1, 2, 3), None) == "ERROR(no S3 section for the same theorem)"


@pytest.mark.parametrize("status", ["MISSING", "NOTTHEOREM", "UNFOLD_EXHAUSTED", "COUNTS TIMEOUT", "COUNTS FAILED",
                                    "COUNTS RUNTIME", "ERROR"])
def test_tele_not_counts_is_error(status):
    got = T.examined_of(T.TeleResult(status, detail="x"), _s3(2))
    assert got.startswith(f"ERROR(TELE {status}")


def test_the_non_composite_text():
    assert T.EXAMINED_NONCOMPOSITE == "examined: not available (non-composite run)"
    assert T.examined_of(None, _s3(2)) == T.EXAMINED_NONCOMPOSITE
    assert T.examined_of(None, None) == T.EXAMINED_NONCOMPOSITE


def test_no_error_value_reads_like_an_examined_form():
    errs = [T.examined_of(_counts(3, 1, 2, 4), _s3(2)), T.examined_of(_counts(2, 2, 1, 3), _s3(2)),
            T.examined_of(T.TeleResult("COUNTS FAILED"), _s3(2)), T.examined_of(_counts(3, 1, 1, 2), _s3(3))]
    for e in errs:
        assert re.fullmatch(r"ERROR\([^()]*\)", e) and not re.search(r"\d+/\d+|of \d+\)$", e), e


# ---------------------------------------------------------------- full_columns (B1 (i), B1 (ii), e-1)
@pytest.mark.parametrize("false,want", [
    ("PROVED CLEAN", "VACUOUS"),
    ("PROVED UNCLEAN", "inconclusive(False proved with unclean axioms)"),
    ("INCOMPLETE", "PROBE_ONLY"),
    ("FAILED", "PROBE_ONLY"),
    ("TIMEOUT", "inconclusive"),
    ("RUNTIME", "inconclusive"),
])
def test_v3full_on_an_ordinary_shape(false, want):
    c = T.full_columns(_counts(2, 1, 2, 3, false=false), _s3(2))
    assert (c.V3FULL, c.V3FULL_probe, c.examined_full) == (want, "-", "2/2")


@pytest.mark.parametrize("false,want", [("PROVED CLEAN", "VACUOUS"), ("FAILED", "PROBE_ONLY"),
                                        ("TIMEOUT", "inconclusive")])
def test_v3full_on_a_literal_false_conclusion_takes_the_refutation_route(false, want):
    """B1 (ii): V3FULL N/A(refutation), the probe printed as V3FULL[probe], never gating."""
    c = T.full_columns(_counts(1, 0, 2, 3, false=false), _s3(1, head="HEAD OK False"))
    assert (c.V3FULL, c.V3FULL_probe) == ("N/A(refutation)", want)


def test_a_not_form_is_not_routed_at_k3_2():
    """Q-A is decided at K3-3: on HEAD Not, V3FULL is the FALSE mapping, computed and printed, not routed."""
    c = T.full_columns(_counts(1, 0, 1, 2, false="PROVED CLEAN"), _s3(1, head="HEAD OK Not"))
    assert (c.V3FULL, c.V3FULL_probe) == ("VACUOUS", "-")


@pytest.mark.parametrize("triv,want", [
    ("FLAG 3", "FLAG(conclusion provable without hypotheses: omega)"),
    ("FLAG 0", "FLAG(conclusion provable without hypotheses: trivial)"),
    ("NONE", "-"),
    ("NA nohyp", "N/A(no hypotheses)"),
    ("NA depends", "N/A(conclusion depends on a hypothesis)"),
    ("TIMEOUT", "N/A(battery inconclusive: TIMEOUT)"),
    ("RUNTIME", "N/A(battery inconclusive: RUNTIME)"),
    ("FAILED", "N/A(battery did not run: FAILED)"),
])
def test_v6full_mapping(triv, want):
    assert T.full_columns(_counts(2, 1, 2, 3, triv=triv), _s3(2)).V6FULL == want


def test_a_flag_on_a_refutations_v6full_is_a_printed_flag():
    """e-1: in the column rule a FLAG on a refutation is printed, not a DISCREPANCY (an empty-type binder makes the
    cleared `False` provable); the DISCREPANCY is a rule of the registered rows only."""
    c = T.full_columns(_counts(1, 0, 1, 2, triv="FLAG 2"), _s3(1, head="HEAD OK False"))
    assert c.V6FULL == "FLAG(conclusion provable without hypotheses: decide)"


def test_examined_full_forms():
    assert T.full_columns(_counts(0, 0, 0, 0), _s3(0)).examined_full == "N/A(no hypotheses)"
    assert T.full_columns(_counts(1, 0, 3, 5), _s3(1)).examined_full == "3/3"


@pytest.mark.parametrize("tele,s3", [(T.TeleResult("COUNTS TIMEOUT"), "ok"), (T.TeleResult("ERROR", detail="x"), "ok"),
                                     ("counts", "premises 1"), ("counts", None)])
def test_any_error_makes_every_full_column_that_error(tele, s3):
    t = _counts(2, 1, 2, 3, false="PROVED CLEAN", triv="FLAG 3") if tele == "counts" else tele
    s = {"ok": _s3(2), "premises 1": _s3(1), None: None}[s3]
    c = T.full_columns(t, s)
    e = T.examined_of(t, s)
    assert e.startswith("ERROR(") and c.V3FULL == c.V3FULL_probe == c.examined_full == c.V6FULL == c.V5FULL == e


def test_full_columns_non_composite():
    c = T.full_columns(None, _s3(2))
    assert c.V3FULL == c.V3FULL_probe == c.examined_full == c.V6FULL == c.V5FULL == T.FULL_NONCOMPOSITE
    assert T.FULL_NONCOMPOSITE == "not available (non-composite run)"


# ---------------------------------------------------------------- K3-3: g-2 (one source) and h-4 (HEAD not read)
@pytest.mark.parametrize("head,route", [("False", True), ("Not", False), ("Eq", False), ("LE.le", False),
                                        ("True", False), ("Ne", False), ("(non-constant:fvar)", False)])
def test_the_refutation_route_reads_elab_shape(head, route):
    """g-2: full_columns routes as vacuity_battery._elab_shape(HEAD), the function decide_shape starts from (the
    kernel layer may not import vacuity_battery, so the two are shown alike, here and on every registered row in
    test_k3_label_v3)."""
    from telperion import vacuity_battery as vb
    assert T._refutation(_s3(1, head=f"HEAD OK {head}")) is route
    assert route == vb._elab_shape(head).startswith("refutation(False-form)")


@pytest.mark.parametrize("head_line", [None, "HEAD FAILED x", "HEAD TIMEOUT x", "HEAD RUNTIME x"])
def test_an_unread_s3_head_makes_every_full_column_error(head_line):
    """h-4: S3's HEAD absent (all-ERROR columns) or not read (UNREAD(...)) makes every full column ERROR: never an
    exception, never the ordinary route."""
    s3 = vacuity_sections.columns(["MISSING"], False) if head_line is None else _s3(1, head=head_line)
    if head_line is not None:
        assert s3.HEAD.startswith("UNREAD(")
    else:
        s3.PREMISES = 1                                                   # isolate the HEAD rule from the tie
    c = T.full_columns(_counts(1, 0, 2, 3, false="PROVED CLEAN"), s3)
    assert c.V3FULL == c.V3FULL_probe == c.examined_full == c.V6FULL == c.V5FULL == "ERROR(S3 HEAD not read)"


# ---------------------------------------------------------------- section 4: p = m, the same telescope
def test_same_telescope_agreement_is_none():
    s3 = _s3(2, false="FALSE FAILED x", triv="TRIV NONE")
    t = _counts(2, 1, 1, 2, false="FAILED", triv="NONE")
    assert T.same_telescope(t, s3) is None


def test_same_telescope_v3_disagreement():
    s3 = _s3(2, false="FALSE FAILED x")
    t = _counts(2, 1, 1, 2, false="PROVED CLEAN")
    assert T.same_telescope(t, s3) == "DISCREPANCY(p = m: V3FULL VACUOUS, S3 V3 PROBE_ONLY)"


def test_same_telescope_v6_disagreement():
    s3 = _s3(2, triv="TRIV NONE")
    t = _counts(2, 1, 1, 2, triv="FLAG 3")
    assert T.same_telescope(t, s3) == ("DISCREPANCY(p = m: V6FULL FLAG(conclusion provable without hypotheses: "
                                       "omega), S3 V6 -)")


def test_same_telescope_on_a_refutation_compares_the_probe():
    s3 = _s3(1, false="FALSE PROVED axioms=[propext]", head="HEAD OK False")
    assert T.same_telescope(_counts(1, 0, 0, 1, false="PROVED CLEAN"), s3) is None
    assert T.same_telescope(_counts(1, 0, 0, 1, false="FAILED"), s3).startswith("DISCREPANCY(p = m: V3FULL[probe]")


def test_same_telescope_names_a_budget_difference():
    """e-3: a TIMEOUT or RUNTIME side is a budget difference, not a logic one; the report says so."""
    s3 = _s3(2, false="FALSE FAILED x")
    got = T.same_telescope(_counts(2, 1, 1, 2, false="TIMEOUT"), s3)
    assert got.startswith("DISCREPANCY(p = m: V3FULL inconclusive, S3 V3 PROBE_ONLY") and "budget" in got


# K3-2b (bb g-1 on bcda42f): compare by status class. S3's values carry axiom names and messages that TELE's never
# carry, so the same status must agree; the budget note is added only when a side is in the budget class.
V3_CLASSES = {                       # class: (S3 FALSE line, TELE FALSE status)
    "vacuous": ("FALSE PROVED axioms=[propext]", "PROVED CLEAN"),
    "probe_only": ("FALSE FAILED linarith failed", "FAILED"),
    "budget": ("FALSE TIMEOUT (deterministic) timeout at whnf", "TIMEOUT"),
    "unclean": ("FALSE PROVED axioms=[propext, Foo.ax]", "PROVED UNCLEAN"),
}
V3_OTHER = {"vacuous": "FAILED", "probe_only": "PROVED CLEAN", "budget": "FAILED", "unclean": "PROVED CLEAN"}
V6_CLASSES = {                       # class: (S3 TRIV line, TELE TRIV status)
    "flag omega": ("TRIV FLAG 3 axioms=[propext]", "FLAG 3"),
    "none": ("TRIV NONE", "NONE"),
    "na nohyp": ("TRIV NA nohyp", "NA nohyp"),
    "na depends": ("TRIV NA depends", "NA depends"),
    "budget timeout": ("TRIV TIMEOUT (deterministic) timeout at isDefEq", "TIMEOUT"),
    "budget runtime": ("TRIV RUNTIME maximum recursion depth has been reached", "RUNTIME"),
    "did not run": ("TRIV FAILED unknown constant", "FAILED"),
}
V6_OTHER = {"flag omega": "FLAG 4", "none": "FLAG 3", "na nohyp": "NA depends", "na depends": "NA nohyp",
            "budget timeout": "NONE", "budget runtime": "NONE", "did not run": "NONE"}


@pytest.mark.parametrize("cls", sorted(V3_CLASSES))
def test_same_telescope_v3_class_agrees(cls):
    s3_line, tele = V3_CLASSES[cls]
    assert T.same_telescope(_counts(2, 1, 1, 2, false=tele), _s3(2, false=s3_line)) is None


@pytest.mark.parametrize("cls", sorted(V3_CLASSES))
def test_same_telescope_v3_class_disagrees(cls):
    s3_line, _ = V3_CLASSES[cls]
    got = T.same_telescope(_counts(2, 1, 1, 2, false=V3_OTHER[cls]), _s3(2, false=s3_line))
    assert got is not None and got.startswith("DISCREPANCY(p = m: V3FULL ")
    assert ("budget difference" in got) == (cls == "budget"), got


@pytest.mark.parametrize("cls", sorted(V6_CLASSES))
def test_same_telescope_v6_class_agrees(cls):
    s3_line, tele = V6_CLASSES[cls]
    assert T.same_telescope(_counts(2, 1, 1, 2, triv=tele), _s3(2, triv=s3_line)) is None


@pytest.mark.parametrize("cls", sorted(V6_CLASSES))
def test_same_telescope_v6_class_disagrees(cls):
    s3_line, _ = V6_CLASSES[cls]
    got = T.same_telescope(_counts(2, 1, 1, 2, triv=V6_OTHER[cls]), _s3(2, triv=s3_line))
    assert got is not None and got.startswith("DISCREPANCY(p = m: V6FULL ")
    assert ("budget difference" in got) == cls.startswith("budget"), got


def test_same_telescope_an_unclean_s3_flag_is_its_own_class():
    """S3 FLAG with unclean axioms reads N/A(battery inconclusive: <axiom problem>): not a budget class, and TELE (whose
    trivOne keeps clean hits only) can never print it, so any TELE value disagrees without the budget note."""
    got = T.same_telescope(_counts(2, 1, 1, 2, triv="NONE"), _s3(2, triv="TRIV FLAG 3 axioms=[Foo.ax]"))
    assert got is not None and got.startswith("DISCREPANCY(p = m: V6FULL -") and "budget" not in got


def test_same_telescope_only_when_p_equals_m():
    s3 = _s3(2, false="FALSE FAILED x")
    assert T.same_telescope(_counts(2, 1, 2, 3, false="PROVED CLEAN"), s3) is None
    assert T.same_telescope(T.TeleResult("COUNTS FAILED"), s3) is None
    assert T.same_telescope(None, s3) is None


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


# md5 of render_composite for each plan, taken at 9543b45 (tree = f74c8d8's src) BEFORE any K3-0 source edit;
# G7-7c moved k1, s3 and probe_s3 for the probe's atomProblem line (bb ccc13985; were d17215ec, 52d69b8d, fb2bcb79);
# G7-8c moved them again for the F guard (bb 94263bfc; were 73cc1174, ad3b6d09, 29ddca3f)
# G7-8i moved k1, s3 and probe_s3 for the guard's four kinds and its sentence (bb ca878532 P2; were b17cfb75,
# 1744616c, 71330ae1)
BEFORE = {"k1": "24780dbb2ffb2b3e4d9ad30aadab05c6", "s3": "bafe6b053806917847849e552871f4cb",
          "probe_s3": "47843273993abf5f2d14a0a95d601eef", "k2": "c89f3f7bfee55f120771ee638825f5ce"}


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


def _run(s3_body, tele_body):
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    out = _out(_sec("S3", 0, s3_body) + _sec("TELE", 1, [*tele_body, INNER_NONE]))     # G7-2: the live path's INNER
    return secs, K.section_results(secs, _replay(out))


def test_a_tele_line_in_an_s3_slice_is_foreign():
    secs, res = _run(_s3_lines(2) + ["TELE COUNTS TpK.t 2 1 2 3"], _tele(2, 1, 2, 3))
    assert "foreign protocol line" in res[0].detail and res[0].V3 == "ERROR"
    assert T.tele_examined(secs, res) == {"TpK.t": "ERROR(S3 printed no PREMISES count)"}


def test_a_tele_line_in_a_probe_slice_is_foreign():
    out = _out(_sec("PROBE", 0, ["PREMISES 0", "FALSE FAILED x", "NEGATION SUCCESS", "TELE FALSE TpK.t FAILED"]))
    (got,) = K.section_results([ProbeSection(SPEC)], _replay(out))
    assert got.verdict == "ERROR" and "foreign protocol line" in got.detail


def test_tie_already_treats_a_tele_line_as_foreign():
    assert TieSection("0123456789abcdef").foreign("TELE TRIV TpK.t NONE", True)


@pytest.mark.parametrize("extra,tagged", [("PREMISES 2", True), ("@@" + "a" * 32 + "\tverdict\tPASS", True),
                                          ("FP-BEGIN " + "f" * 32 + " TpK.t", False)])
def test_other_protocol_lines_in_a_tele_slice_are_foreign(extra, tagged):
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    body = [(t, True) for t in _tele(2, 1, 2, 3)] + [(extra, tagged)]
    out = _out(_sec("S3", 0, _s3_lines(2)) + [("SEC TELE 1 BEGIN", True), *body, ("SEC TELE 1 END", True)])
    res = K.section_results(secs, _replay(out))
    assert res[1].status == "ERROR" and "foreign protocol line" in res[1].detail
    assert T.tele_examined(secs, res)["TpK.t"].startswith("ERROR(TELE ERROR")


def test_an_untagged_raw_line_in_a_tele_slice_is_not_foreign():
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    body = [(t, True) for t in [*_tele(2, 1, 2, 3), INNER_NONE]] + [("some elaborator noise", False)]   # G7-2
    out = _out(_sec("S3", 0, _s3_lines(2)) + [("SEC TELE 1 BEGIN", True), *body, ("SEC TELE 1 END", True)])
    assert K.section_results(secs, _replay(out))[1].status == "COUNTS"


# ---------------------------------------------------------------- end to end (synthetic), through section_results
def test_end_to_end_the_tie_gives_examined_and_full_columns():
    secs, res = _run(_s3_lines(2), _tele(2, 1, 2, 3, "PROVED CLEAN", "NONE"))
    assert res[0].PREMISES == 2 and res[1].status == "COUNTS"
    assert T.tele_examined(secs, res) == {"TpK.t": "PARTIAL(1 of 2)"}
    c = T.tele_full_columns(secs, res)["TpK.t"]
    assert (c.V3FULL, c.V3FULL_probe, c.examined_full, c.V6FULL) == ("VACUOUS", "-", "2/2", "-")


def test_end_to_end_a_disagreement_is_error_not_repaired():
    secs, res = _run(_s3_lines(1), _tele(2, 1, 2, 3))
    assert T.tele_examined(secs, res) == {"TpK.t": "ERROR(p=2 differs from S3 PREMISES 1)"}
    assert T.tele_full_columns(secs, res)["TpK.t"].V3FULL == "ERROR(p=2 differs from S3 PREMISES 1)"


def test_end_to_end_a_raised_tele_section_is_error():
    secs = [S3Section(SPEC), T.TeleSection(SPEC)]
    out = _out(_sec("S3", 0, _s3_lines(2)) + [("SEC TELE 1 BEGIN", True), ("SEC TELE 1 RAISED boom", True),
                                               ("SEC TELE 1 END", True)])
    res = K.section_results(secs, _replay(out))
    assert res[1].status == "ERROR" and T.tele_examined(secs, res)["TpK.t"].startswith("ERROR(TELE ERROR")


def test_tele_examined_lists_only_tele_subjects():
    secs, res = _run(_s3_lines(2), _tele(2, 1, 2, 3))
    assert set(T.tele_examined(secs, res)) == set(T.tele_full_columns(secs, res)) == {"TpK.t"}
    assert T.tele_examined([S3Section(SPEC)], [_s3(2)]) == {}


# ---------------------------------------------------------------- the zoo v3 rows through the column rule
# The Lean statuses each zoo v3 row is expected to print (sheet v0.4 section 5; derived, not measured). A row whose
# kind is MEASURED there (t_v6_arrow's FLAG index, t_inst's V6; K3-8 g-3, g-4: t_fin0_after's and t_empty_mixed's TRIV,
# measured FLAG at the K-3 block and re-registered from its record) is left out of that kind.
ZOO_RAW = {
    "t_contra_arrow": ("PROVED CLEAN", "NONE", "Eq"),
    "t_neg_arrow": ("PROVED CLEAN", "NONE", "False"),
    "t_v6_arrow": ("FAILED", None, "LE.le"),
    "t_ne_arrow": ("FAILED", "NONE", "Ne"),
    "t_false_arrow": ("FAILED", "NONE", "False"),
    "t_partial": ("PROVED CLEAN", "NONE", "Eq"),
    "t_after_arrow": ("PROVED CLEAN", "NONE", "Eq"),
    "t_r2": ("FAILED", "NONE", "LE.le"),
    "t_inst": ("FAILED", None, "LE.le"),
    "t_not_contra": ("PROVED CLEAN", "NONE", "Not"),
    "t_not_sat": ("FAILED", "NONE", "Not"),
    # K3-3c: the empty-domain rows (their V5 lines below; FALSE FAILED is the k-2 prediction)
    "t_fin0_after": ("FAILED", None, "Eq"),
    "t_isempty_inst": ("FAILED", "NONE", "Eq"),
    "t_isempty_hyp": ("FAILED", "NONE", "Eq"),
    "t_empty_mixed": ("FAILED", None, "Eq"),
    # K3-9: FAILED gives the registered PROBE_ONLY; EITHER's VACUOUS is test_k3_9_false_real's column-rule test
    "t_false_real": ("FAILED", "NONE", "False"),
}
# S3's V5 line on the K3-3c rows (names, local instances in scope); every other row reads no empty binder
ZOO_S3V5 = {"t_fin0_after": "V5 DONE empty=i unknown= skipped=",
            "t_isempty_inst": "V5 DONE empty=x;y unknown= skipped=α",
            "t_isempty_hyp": "V5 DONE empty=x;y unknown= skipped=α",
            "t_empty_mixed": "V5 DONE empty=x;i unknown= skipped=α"}


@pytest.mark.parametrize("row", sorted(ZOO_RAW))
def test_zoo_v3_rows_through_the_column_rule(row):
    exp = z3.REG[row]["expected"]
    p, k, n, m = exp["pkm"]
    false, triv, head = ZOO_RAW[row]
    s3 = _s3(p, head=f"HEAD OK {head}", v5=ZOO_S3V5.get(row, "V5 DONE empty= unknown= skipped="))
    c = T.full_columns(_counts(p, k, n, m, false=false, triv=triv or "NONE", v5=exp.get("V5raw", V5_NONE)), s3)
    assert (c.V3FULL, c.V3FULL_probe, c.examined_full) == (exp["V3FULL"], exp["V3FULL[probe]"], exp["examined"])
    assert c.V5FULL == exp["V5FULL"] and c.V5_note == exp.get("V5note", "")
    if triv is not None:
        assert c.V6FULL == exp["V6FULL"]
    assert T.examined_of(_counts(p, k, n, m), _s3(p)) == z3.REG[row]["today"]["examined"]


# ---------------------------------------------------------------- c-6: the two SOSRefutation rows (sheet section 3)
# Equal to S3b (s3/s3b/out/b5_tables.out 7bed9dc5e011be2191fa966358e007ca rows 91-92), string-equal, both rows:
SOSREF_S3B = {"HEAD": "False", "PREMISES": 1, "shape": "refutation(False-form)",
              "F": "UNSEARCHED(no Testable instance)", "V3": "OPEN(no kernel record)", "V3[probe]": "PROBE_ONLY",
              "V4": "N/A(refutation)", "V5": "PASS[elab]", "V8": "PASS[elab]", "V1[text]": "PASS[text]",
              "V1[elab]": "N/A", "V6": "N/A(no hypotheses)"}
SOSREF_SOURCES = {"S3bCorpus_SOSRefutation.lean": "9301895a15a7088198a2eaf12ee09294",
                  "b5_tables.out": "7bed9dc5e011be2191fa966358e007ca"}
# New fields. x2_plus_1's V3FULL[probe] is "PROBE_ONLY or VACUOUS, recorded, never gating; any other value recorded
# with its status" (bb, c-6); x_nonneg's is registered VACUOUS (linear: linarith).
SOSREF = {
    "G1.SOSRef.sos_ref_x2_plus_1": {"pkm": (1, 0, 1, 2), "examined": "UNEXAMINED(0 of 1)", "examined[full]": "1/1",
                                    "V3FULL": "N/A(refutation)", "V3FULL[probe]": ("PROBE_ONLY", "VACUOUS"),
                                    "V6FULL": "-"},
    "G1.SOSRef.sos_ref_x_nonneg_and_x_plus_1": {"pkm": (1, 0, 2, 3), "examined": "UNEXAMINED(0 of 2)",
                                                "examined[full]": "2/2", "V3FULL": "N/A(refutation)",
                                                "V3FULL[probe]": ("VACUOUS",), "V6FULL": "-"},
}


@pytest.mark.parametrize("thm", sorted(SOSREF))
@pytest.mark.parametrize("false", ["PROVED CLEAN", "FAILED"])
def test_sosref_rows_through_the_column_rule(thm, false):
    reg = SOSREF[thm]
    p, k, n, m = reg["pkm"]
    s3 = _s3(p, head="HEAD OK False")
    assert s3.PREMISES == SOSREF_S3B["PREMISES"] == p
    c = T.full_columns(_counts(p, k, n, m, false=false, triv="NONE"), s3)
    assert (c.V3FULL, c.examined_full, c.V6FULL) == (reg["V3FULL"], reg["examined[full]"], reg["V6FULL"])
    assert T.examined_of(_counts(p, k, n, m), s3) == reg["examined"]
    assert (c.V3FULL_probe in reg["V3FULL[probe]"]) == (false == "PROVED CLEAN" or thm.endswith("x2_plus_1"))


# ---------------------------------------------------------------- the block line (condition 4; d-2; Q-B), registered
# p/k/n/m per theorem: bb's values (rulings 61c11897, ead3d383, f3e86a7b). None is measured. Any row that is not COUNTS
# with these numbers at first contact is a STOP, not a text fix inside the block (c-K3-0-2).
BLOCK_PKN = {
    "S3Zoo_t_partial.t_partial": ((2, 1, 2, 3), "PARTIAL(1 of 2)"),
    "S3Zoo_t_inst.t_inst": ((2, 1, 1, 2), "1/1"),
    "S3Zoo_t_after_arrow.t_after_arrow": ((1, 0, 3, 5), "UNEXAMINED(0 of 3)"),
    "S3Zoo_t_r2.t_r2": ((2, 0, 2, 4), "UNEXAMINED(0 of 2)"),         # through t_r2_stmt (unfoldHeads): Door A
    "S3bCorpus_Bernoulli.bernoulli_k2": ((2, 1, 1, 2), "1/1"),
    "S3bCorpus_PadicValuation.v23_root_num": ((0, 0, 0, 0), "N/A(no hypotheses)"),
}
# d-2: the corpus rows' source files (s3/s3b/corpus/src, the frozen S3b corpus), by md5. The K3-7 runner compares
# them to the files before the block (c-K3-0-1); this test checks only their form.
BLOCK_SOURCES = {"S3bCorpus_Bernoulli.lean": "f6a6b60c2ef94e9abfc6ce434646b46d",
                 "S3bCorpus_PadicValuation.lean": "46ae7e0a4dedeb4510e80e824a79ef55"}


@pytest.mark.parametrize("thm", sorted(BLOCK_PKN))
def test_block_rows_examined(thm):
    (p, k, n, m), want = BLOCK_PKN[thm]
    assert T.examined_of(_counts(p, k, n, m), _s3(p)) == want


@pytest.mark.parametrize("row", ["t_partial", "t_inst", "t_after_arrow", "t_r2"])
def test_block_rows_agree_with_the_zoo_registration(row):
    pknm, want = BLOCK_PKN[f"S3Zoo_{row}.{row}"]
    assert z3.REG[row]["today"]["examined"] == want and z3.REG[row]["expected"]["pkm"] == pknm
    assert next(r for r in z3.ZOO_V3 if r.name == row).module == f"S3Zoo_{row}"


def test_block_sources_are_named_by_md5():
    assert all(re.fullmatch(r"[0-9a-f]{32}", v) for v in (*BLOCK_SOURCES.values(), *SOSREF_SOURCES.values()))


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


# ---------------------------------------------------------------- K3-3c: the V5 line, the tie and V5FULL
# (note v0.2 sections 2-4; bb REVIEW_K3_3c_NOTE_v0.2 k-1..k-6)
@pytest.mark.parametrize("v5", ["DONE self= hyp= unknown= skipped=", "DONE self=0,2 hyp=1:0+3 unknown=4 skipped=5",
                                "FAILED", "TIMEOUT", "RUNTIME"])
def test_parse_each_v5_status(v5):
    assert T.parse_tele(_view(_tele(0, 0, 0, 6, v5=v5)), "TpK.t").v5 == v5


def _v5s3(empty="", unknown="", skipped=""):
    return f"V5 DONE empty={empty} unknown={unknown} skipped={skipped}"


@pytest.mark.parametrize("v5,s3v5,want", [
    ("DONE self= hyp= unknown= skipped=", _v5s3(), "PASS[elab]"),
    ("DONE self=0 hyp= unknown= skipped=", _v5s3("i"), "VACUOUS[elab]"),
    ("DONE self= hyp=2:1,3:1 unknown= skipped=0", _v5s3("x;y", "", "α"),
     "EMPTY_BY_HYPOTHESIS[elab](binders 3, 4 of 4)"),
    ("DONE self= hyp=2:1 unknown= skipped=0", _v5s3("x", "", "α"), "EMPTY_BY_HYPOTHESIS[elab](binder 3 of 4)"),
    ("DONE self=3 hyp=2:1 unknown= skipped=0", _v5s3("x;i", "", "α"), "VACUOUS[elab]"),
    ("DONE self= hyp= unknown=1 skipped=", _v5s3("", "i"), "UNCHECKED[elab](binder 2 of 4)"),
    ("FAILED", _v5s3(), "UNCHECKED[elab](V5 check did not finish: FAILED)"),
    ("TIMEOUT", _v5s3(), "UNCHECKED[elab](V5 check did not finish: TIMEOUT)"),
])
def test_v5full_mapping(v5, s3v5, want):
    c = T.full_columns(_counts(4, 1, 1, 4, v5=v5), _s3(4, v5=s3v5))
    assert c.V5FULL == want


def test_the_note_names_binder_and_source_one_based():
    """k-6: the line's 0-based positions print 1-based in the note (the mixed row: x at 2 from the instance at 1)."""
    c = T.full_columns(_counts(4, 1, 1, 4, v5="DONE self=3 hyp=2:1 unknown= skipped=0"), _s3(4, v5=_v5s3("x;i", "",
                                                                                                           "α")))
    assert c.V5FULL == "VACUOUS[elab]"
    assert c.V5_note == ("note: binder 3 of 4 is empty only under the statement's own hypothesis (an instance from "
                         "binder 2); not marked vacuous by that binder")


def test_the_note_plural_sources():
    c = T.full_columns(_counts(5, 2, 2, 5, v5="DONE self= hyp=3:1+2,4:2 unknown= skipped=0"),
                       _s3(5, v5=_v5s3("x;y", "", "α")))
    assert c.V5_note == ("note: binders 4, 5 of 5 are empty only under the statement's own hypothesis (an instance "
                         "from binders 2, 3); not marked vacuous by those binders")


def test_no_note_without_hyp():
    assert T.full_columns(_counts(1, 0, 0, 1, v5="DONE self=0 hyp= unknown= skipped="), _s3(1, v5=_v5s3("i"))
                          ).V5_note == ""


@pytest.mark.parametrize("v5,s3v5,why", [
    ("DONE self= hyp= unknown= skipped=", _v5s3("i"), "S3 V5"),                   # S3 empty, TELE none
    ("DONE self=0 hyp= unknown= skipped=", _v5s3(), "S3 V5"),                     # TELE empty, S3 none
    ("DONE self=0 hyp= unknown= skipped=", _v5s3("i;j"), "count"),                # 2 names, 1 position
    ("DONE self= hyp= unknown=0,1 skipped=", _v5s3("", "i"), "count"),            # k-3: UNCHECKED names vs unknown
    ("FAILED", _v5s3("i"), "did not finish"),                                     # failed while S3 says VACUOUS
    ("TIMEOUT", _v5s3("i"), "did not finish"),
])
def test_a_failed_tie_makes_every_full_column_error(v5, s3v5, why):
    """k-3, k-6: the tie reads S3's own V5elab and notes; any failure is ERROR in every full column, V5FULL too."""
    c = T.full_columns(_counts(2, 0, 0, 2, v5=v5), _s3(2, v5=s3v5))
    assert c.V5FULL.startswith("ERROR(") and why in c.V5FULL, c.V5FULL
    assert c.V3FULL == c.V3FULL_probe == c.examined_full == c.V6FULL == c.V5FULL and c.V5_note == ""


def test_the_tie_reads_s3s_notes_not_the_row():
    """k-3: an S3 VACUOUS[elab] whose note is missing cannot be counted: ERROR."""
    s3 = _s3(2, v5=_v5s3("i"))
    s3.notes = [n for n in s3.notes if not n.startswith("V5[elab] empty binder(s): ")]
    c = T.full_columns(_counts(2, 0, 0, 2, v5="DONE self=1 hyp= unknown= skipped="), s3)
    assert c.V5FULL.startswith("ERROR(") and "note" in c.V5FULL


def test_s3_v5_not_finished_keeps_s3s_value():
    """Note v0.2 section 3: neither side makes a VACUOUS without the other; S3 unfinished keeps the label open."""
    c = T.full_columns(_counts(2, 0, 0, 2, v5="DONE self=1 hyp= unknown= skipped="), _s3(2, v5="V5 TIMEOUT x"))
    assert c.V5FULL == "UNCHECKED[elab](V5 check did not finish: TIMEOUT)"


def test_render_v5_helper_sits_in_teles_block_and_s3s_are_unchanged():
    """k-5: the instance-term helper is TELE's own; S3's helper block is included unchanged; both search IsEmpty
    before Nonempty with the same text."""
    src = T.render_tele_section("TpK.t", "Tele_1")
    assert src.count(vacuity_sections._HELPERS) == 1
    tele_block = src.split("namespace TelperionTele", 1)[1].split("end TelperionTele", 1)[0]
    s3_block = vacuity_sections._HELPERS
    for block in (tele_block, s3_block):
        a = block.index("synthInstance? (← mkAppM ``IsEmpty #[t])")
        b = block.index("synthInstance? (← mkAppM ``Nonempty #[t])")
        assert a < b
    assert "def emptiness" in tele_block and "instantiateMVars" in tele_block and "containsFVar" in tele_block
    assert "def emptiness" not in s3_block
    cb = _callback_part(src)
    assert "TelperionTele.emptiness" in cb and "isClass?" in cb and "TelperionS3.domain" not in cb
