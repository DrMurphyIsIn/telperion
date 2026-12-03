"""K-2 K2-6 (K2_SHEET v0.3 §2.5, §7, n-8, U-5, T-7): the TIE section, the `prove --kernel` composite plan (AUDIT on
main only, TIE, FP of stmt in value mode) and `attributed`, all with no Lean (synthetic replay output, as K-1).

TIE prints exactly one TAGGED line: `TIE MATCH` iff main exists, is a theorem from TpK_<r>_Tie, stmt exists, is a
definition of type Prop from TpK_<r>_Stmt, and main's type is syntactically `Expr.const TpK_<r>.stmt []`;
`TIE MISMATCH <what>` otherwise; `TIE MISSING <main|stmt>` if one is absent. Its verdict is read ONLY from its own
slice, which must hold exactly one `TIE ` line; any other section's protocol inside it, or a `TIE ` line inside
another section, is foreign (that section ERROR), so a forged MATCH is never read as one."""
from __future__ import annotations

import re

import pytest

from telperion.checks.audit import AuditResult, AuditSpec, PROTOCOL_VERSION
from telperion.checks.fingerprint import Fingerprints
from telperion.checks.lean_replay import ReplayResult
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel.prove_plan import attributed, prove_sections
from telperion.kernel.sections import (AuditSection, FingerprintSection, ProbeSection, S3Section, TieResult,
                                       TieSection)

R = "0123456789abcdef"
TAG = "TR0123456789abcdef0123456789abcdef"
ANONCE, FNONCE = "a" * 32, "f" * 32
MAIN, STMT = f"TpK_{R}.main", f"TpK_{R}.stmt"
CERT_THM = "TelperionK.goal.goal"
CLOSURE = [[f"TpK_{R}_Tie", "olean", "c" * 64]]
CAUSES = ("main is not a theorem", "main's module is", "stmt is not a definition", "stmt's type is not Prop",
          "stmt's module is", "main's type is not the constant stmt")


def plan_sections(extra=()):
    a, t, f = prove_sections(R, audit_nonce=ANONCE, fp_nonce=FNONCE)
    return [a, t, f, *extra]


def audit_lines(verdict="PASS", cert_const=True, cert_module=f"TpK_{R}_Cert"):
    rows = [("protocol", PROTOCOL_VERSION), ("lean_version", "4.35.0"), ("include_recursors", "true"),
            ("target", MAIN, "theorem", "stmt"), ("closure_size", "9"), ("per_root", "TelperionK", "1"),
            ("nonlib_module", f"TpK_{R}_Stmt"), ("nonlib_const", f"TpK_{R}_Stmt", STMT),
            ("nonlib_module", cert_module)]
    if cert_const:
        rows.append(("nonlib_const", cert_module, CERT_THM))
    rows += [("nonlib_module", f"TpK_{R}_Tie"), ("nonlib_const", f"TpK_{R}_Tie", MAIN),
             ("absent_const", "sorryAx", "false"), ("closure_axioms", "propext"), ("axioms", MAIN, "propext"),
             ("axioms_consistent", "true"), ("verdict", verdict)]
    return ["@@" + ANONCE + "\t" + "\t".join(r) for r in rows]


FP_RAW = [f"FP-BEGIN {FNONCE} {STMT}", "(stmt)", f"FP-END {FNONCE} {STMT}", f"FP-DONE {FNONCE}"]


def out(items):
    rows = [f"{TAG}-REPLAY OK modules=[TpK] constants=9 declared=[] axioms=[propext]"]
    rows += [(f"{TAG}-{t}" if tagged else t) for t, tagged in items] + [f"{TAG}-DONE"]
    return "\n".join(rows) + "\n"


def sec(key, i, body, tagged=True):
    return [(f"SEC {key} {i} BEGIN", True), *[(t, tagged) for t in body], (f"SEC {key} {i} END", True)]


def replay(output, status="OK"):
    lines = [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", output)][1:-1]
    r = ReplayResult(status, "modules=[TpK] constants=9 declared=[] axioms=[propext]", lines, output, ["propext"],
                     [], "d" * 64, CLOSURE, "e" * 64)
    r.tag = TAG
    return r


def good(tie=("TIE MATCH",), audit=None):
    return (sec("AUDIT", 0, audit or audit_lines()) + sec("TIE", 1, list(tie))
            + sec("FP", 2, FP_RAW, tagged=False))


PLAN = [("AUDIT", 0), ("TIE", 1), ("FP", 2)]


# ---------------------------------------------------------------- the TIE section's Lean text
def test_tie_render_text():
    src = TieSection(R).render("Tie")
    assert src.startswith("namespace TelperionK.Tie\n") and src.rstrip().endswith("end TelperionK.Tie")
    assert src.count("def run (c : TelperionReplay.Closure) : TermElabM Unit") == 1
    for data in (f'"TpK_{R}"', '"main"', '"stmt"', f'"TpK_{R}_Tie"', f'"TpK_{R}_Stmt"'):
        assert data in src, data                                     # names only as data (string literals)
    for must in (".thmInfo", ".defnInfo", "Expr.sort Level.zero", "Expr.const stmtN []", "c.moduleOf.get? mainN",
                 "c.moduleOf.get? stmtN", "env.find? mainN", "env.find? stmtN", '"TIE MATCH"', "TIE MISMATCH",
                 '"TIE MISSING main"', '"TIE MISSING stmt"', ".take 500", *CAUSES):
        assert must in src, must
    assert "IO.println" not in src and src.count("TelperionReplay.line") == 4     # tagged lines only
    assert "isDefEq" not in src                                      # syntactic equality, not defeq


@pytest.mark.parametrize("bad", ["", "0123", "0123456789ABCDEF", "0123456789abcdeg"])
def test_tie_section_needs_a_rand(bad):
    with pytest.raises(ValueError):
        TieSection(bad)


# ---------------------------------------------------------------- the --kernel plan
def test_prove_sections_plan():
    a, t, f = prove_sections(R)
    assert [s.key for s in (a, t, f)] == ["AUDIT", "TIE", "FP"]
    assert isinstance(a, AuditSection) and a.spec.targets == (MAIN,)
    assert a.spec.imports == (f"TpK_{R}_Stmt", f"TpK_{R}_Cert", f"TpK_{R}_Tie")
    assert isinstance(t, TieSection) and t.rand == R and t.takes_closure
    assert isinstance(f, FingerprintSection) and f.targets == [STMT] and f.mode == "value"
    assert K.plan_of([a, t, f]) == PLAN


def test_composite_render_runs_tie_with_the_closure():
    src = K.render_composite(plan_sections())
    assert src.count("namespace TelperionK.Tie\n") == 1
    calls = src[src.index("def TelperionReplay.callback (c"):]
    assert calls.index('"AUDIT" 0') < calls.index('"TIE" 1 (TelperionK.Tie.run c)') < calls.index('"FP" 2')


def test_composite_order_with_tie():
    a, t, f = plan_sections()
    for bad in ([t, a, f], [a, f, t], [a, t, t, f]):
        with pytest.raises(ValueError):
            K.render_composite(bad)
    p = ProbeSection(ProbeSpec(f"TpK_{R}_Tie", MAIN))
    assert K.plan_of([a, t, f, p])[-1] == ("PROBE", 3)                # probes still last
    with pytest.raises(ValueError):
        K.render_composite([a, p, t, f])


# ---------------------------------------------------------------- demux and the three results
def test_a_good_composite_gives_audit_tie_and_fp():
    o = out(good())
    slices, why = K.split_sections(o, TAG, PLAN, plan_sections())
    assert why is None and all(sl.foreign is None for sl in slices.values())
    audit, tie, fps = K.section_results(plan_sections(), replay(o))
    assert isinstance(audit, AuditResult) and audit.verdict == "PASS" and [x.name for x in audit.targets] == [MAIN]
    assert tie == TieResult("MATCH", "")
    assert isinstance(fps, Fingerprints) and STMT in fps


@pytest.mark.parametrize("cause", CAUSES)
def test_each_mismatch_cause(cause):
    line = f"TIE MISMATCH {cause} x"
    _a, tie, _f = K.section_results(plan_sections(), replay(out(good(tie=(line,)))))
    assert tie == TieResult("MISMATCH", f"{cause} x")


@pytest.mark.parametrize("which", ["main", "stmt"])
def test_missing(which):
    _a, tie, _f = K.section_results(plan_sections(), replay(out(good(tie=(f"TIE MISSING {which}",)))))
    assert tie == TieResult("MISSING", which)


@pytest.mark.parametrize("body", [(), ("TIE MATCH", "TIE MATCH"), ("TIE MATCHED",), ("TIE MISSING other",),
                                  ("TIE MISMATCH",), ("TIE",), ("TIE  MATCH",), ("TIE MATCH x",)])
def test_malformed_tie_slice_is_error_never_match(body):
    _a, tie, _f = K.section_results(plan_sections(), replay(out(good(tie=body))))
    assert tie.status == "ERROR"


def test_an_untagged_tie_line_is_not_read():
    items = sec("AUDIT", 0, audit_lines()) + [("SEC TIE 1 BEGIN", True), ("TIE MATCH", False),
                                               ("SEC TIE 1 END", True)] + sec("FP", 2, FP_RAW, tagged=False)
    _a, tie, _f = K.section_results(plan_sections(), replay(out(items)))
    assert tie.status == "ERROR"


def test_a_failed_replay_is_error_for_tie():
    r = replay(out(good()), status="FAILED")
    _a, tie, _f = K.section_results(plan_sections(), r)
    assert tie.status == "ERROR"


# ---------------------------------------------------------------- U-5: foreign rules both ways, forged TIE lines
@pytest.mark.parametrize("line,tagged", [
    ("@@" + ANONCE + "\tverdict\tPASS", True),      # an audit line in the TIE slice
    (f"FP-DONE {FNONCE}", False),                    # a fingerprint line in the TIE slice
    ("NEGATION SUCCESS", True),                      # a probe line in the TIE slice
])
def test_another_protocol_in_the_tie_slice_errors_tie(line, tagged):
    items = sec("AUDIT", 0, audit_lines()) + [("SEC TIE 1 BEGIN", True), ("TIE MATCH", True), (line, tagged),
                                               ("SEC TIE 1 END", True)] + sec("FP", 2, FP_RAW, tagged=False)
    o = out(items)
    slices, why = K.split_sections(o, TAG, PLAN, plan_sections())
    assert why is None and slices[1].foreign
    _a, tie, _f = K.section_results(plan_sections(), replay(o))
    assert tie.status == "ERROR" and "foreign" in tie.detail


def test_a_forged_tie_match_in_the_audit_slice():
    items = (sec("AUDIT", 0, audit_lines()[:-1] + ["TIE MATCH"] + audit_lines()[-1:])
             + sec("TIE", 1, ["TIE MISMATCH main is not a theorem"]) + sec("FP", 2, FP_RAW, tagged=False))
    audit, tie, _f = K.section_results(plan_sections(), replay(out(items)))
    assert audit.verdict == "" and any("foreign" in f for f in audit.failures)
    assert tie.status == "MISMATCH"                                   # read only from its own slice


def test_a_forged_tie_match_in_the_fp_slice():
    items = (sec("AUDIT", 0, audit_lines()) + sec("TIE", 1, ["TIE MISSING main"])
             + [("SEC FP 2 BEGIN", True), *[(t, False) for t in FP_RAW], ("TIE MATCH", True), ("SEC FP 2 END", True)])
    _a, tie, fps = K.section_results(plan_sections(), replay(out(items)))
    assert isinstance(fps, ValueError) and "foreign" in str(fps)
    assert tie.status == "MISSING"


@pytest.mark.parametrize("cls", [ProbeSection, S3Section])
def test_a_forged_tie_match_in_a_probe_slice(cls):
    p = cls(ProbeSpec(f"TpK_{R}_Tie", MAIN))
    secs = plan_sections([p])
    body = ["PREMISES 0", "TIE MATCH"]
    items = good(tie=("TIE MISMATCH stmt's type is not Prop",)) + sec(p.key, 3, body)
    o = out(items)
    slices, why = K.split_sections(o, TAG, K.plan_of(secs), secs)
    assert why is None and slices[3].foreign == "TIE MATCH"
    res = K.section_results(secs, replay(o))
    assert res[1].status == "MISMATCH"


@pytest.mark.parametrize("cls,args", [(AuditSection, (AuditSpec(imports=("M",), targets=("M.t",)),)),
                                      (FingerprintSection, (["M.t"],)), (ProbeSection, (ProbeSpec("M", "M.t"),)),
                                      (S3Section, (ProbeSpec("M", "M.t"),))])
def test_every_other_section_treats_a_tagged_tie_line_as_foreign(cls, args):
    assert cls(*args).foreign("TIE MATCH", True)


def test_tie_foreign_rule():
    t = TieSection(R)
    assert not t.foreign("TIE MATCH", True)
    assert t.foreign("@@x\tverdict\tPASS", True) and t.foreign("FP-BEGIN x y", False)
    assert t.foreign("NEGATION SUCCESS", True) and t.foreign("TIEMATCH", True)
    assert not t.foreign("some lean warning", False)


def test_a_complete_extra_tie_section_is_protocol():
    items = good() + sec("TIE", 3, ["TIE MATCH"])
    o = out(items)
    slices, why = K.split_sections(o, TAG, PLAN, plan_sections())
    assert slices is None and why
    res = K.section_results(plan_sections(), replay(o))
    assert res[1].status == "ERROR" and "PROTOCOL" in res[1].detail


def test_a_tie_section_replacing_audit_is_protocol():
    items = sec("TIE", 0, ["TIE MATCH"]) + sec("TIE", 1, ["TIE MATCH"]) + sec("FP", 2, FP_RAW, tagged=False)
    _slices, why = K.split_sections(out(items), TAG, PLAN, plan_sections())
    assert why


# ---------------------------------------------------------------- attributed (T-7), from AuditResult.nonlib_modules
def _audit(**kw) -> AuditResult:
    audit, _t, _f = K.section_results(plan_sections(), replay(out(good(audit=audit_lines(**kw)))))
    assert isinstance(audit, AuditResult) and audit.verdict == "PASS"
    return audit


def test_attributed_true_when_the_cert_theorem_is_in_mains_closure():
    assert attributed(_audit(), R, CERT_THM) is True


def test_attributed_false_without_it():
    assert attributed(_audit(cert_const=False), R, CERT_THM) is False


def test_attributed_reads_only_the_cert_module():
    assert attributed(_audit(cert_module=f"TpK_{R}_Tie"), R, CERT_THM) is False
    assert attributed(_audit(), R, "TelperionK.goal.other") is False
    assert attributed(_audit(), "f" * 16, CERT_THM) is False


def test_attributed_needs_an_audit_result():
    with pytest.raises(ValueError):
        attributed(ValueError("x"), R, CERT_THM)
