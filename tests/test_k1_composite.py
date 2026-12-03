"""K-1 K1-4 (sheet v0.3 Q-1, Q-5, Q-8, Q-9): the composite replay callback and its demux, with no Lean.

- `render_composite(sections)` makes ONE `TelperionReplay.callback (c : TelperionReplay.Closure)` that runs each
  section through `TelperionK.runSection key i`. The wrapper prints `SEC key i BEGIN`, gives the body a fresh
  heartbeat budget under `tryCatchRuntimeEx` (`SEC key i RAISED <msg, 500 chars>`), restores Core, Meta and Term state
  in a `finally`, prints `SEC key i END` and flushes stdout. Fixed order: AUDIT, FP, then probes; no witness; no
  duplicate (key, subject); at least one section.
- `split_sections(output, tag, plan)` is fail closed: any marker out of plan, unpaired, nested, duplicated, of an
  unknown key or an index past N, any tagged non-marker line outside a pair, or a missing section makes the whole
  composite PROTOCOL (every section ERROR). A forged SEC line without the tag is an ordinary untagged line. RAISED
  makes only its section ERROR. A line of another section's protocol inside a slice makes that section ERROR (Q-9).
- Each section's result is computed by the SAME parser as its separate run (replayed_audit_result,
  fingerprints_from_replay, classify_replay, columns_from_replay) on a view that carries only its slice."""
from __future__ import annotations

import re

import pytest

from telperion.checks import fingerprint, negation_probe, vacuity_sections
from telperion.checks.audit import AuditSpec, PROTOCOL_VERSION, replayed_audit_result
from telperion.checks.lean_replay import ReplayResult
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel.sections import AuditSection, FingerprintSection, ProbeSection, S3Section
from telperion.trust.policy import DEFAULT_HEARTBEATS

TAG = "TR0123456789abcdef0123456789abcdef"
ANONCE, FNONCE = "a" * 32, "f" * 32
CLOSURE = [["TpK", "olean", "c" * 64]]


def _sections():
    return [AuditSection(AuditSpec(imports=("TpK",), targets=("TpK.t",)), nonce=ANONCE),
            FingerprintSection(["TpK.t"], nonce=FNONCE),
            ProbeSection(ProbeSpec("TpK", "TpK.t"))]


def _audit_lines(verdict="PASS"):
    rows = [("protocol", PROTOCOL_VERSION), ("lean_version", "4.35.0"), ("include_recursors", "true"),
            ("target", "TpK.t", "theorem", "1 = 1"), ("closure_size", "3"), ("per_root", "TpK", "1"),
            ("absent_const", "sorryAx", "false"), ("closure_axioms", "propext"), ("axioms", "TpK.t", "propext"),
            ("axioms_consistent", "true"), ("verdict", verdict)]
    return ["@@" + ANONCE + "\t" + "\t".join(r) for r in rows]


FP_RAW = [f"FP-BEGIN {FNONCE} TpK.t", "(stmt)", f"FP-END {FNONCE} TpK.t", f"FP-DONE {FNONCE}"]
PROBE_LINES = ["PREMISES 0", "FALSE FAILED x", "NEGATION SUCCESS"]


def _out(items, done=True, ok=True):
    """Raw replay output: `items` are (text, tagged) pairs, between a tagged REPLAY OK line and a tagged DONE."""
    rows = [f"{TAG}-REPLAY OK modules=[TpK] constants=3 declared=[] axioms=[propext]"] if ok else []
    rows += [(f"{TAG}-{t}" if tagged else t) for t, tagged in items]
    if done:
        rows.append(f"{TAG}-DONE")
    return "\n".join(rows) + "\n"


def _sec(key, i, body, tagged=True):
    """One well-formed section: BEGIN, the body rows (text, tagged), END."""
    return [(f"SEC {key} {i} BEGIN", True), *[(t, tagged) for t in body], (f"SEC {key} {i} END", True)]


GOOD = (_sec("AUDIT", 0, _audit_lines()) + _sec("FP", 1, FP_RAW, tagged=False) + _sec("PROBE", 2, PROBE_LINES))
PLAN = [("AUDIT", 0), ("FP", 1), ("PROBE", 2)]


def _replay(output, status="OK"):
    lines = [m.group(1) for m in re.finditer(rf"(?m)^{TAG}-(.*)$", output)][1:-1]
    r = ReplayResult(status, "modules=[TpK] constants=3 declared=[] axioms=[propext]", lines, output, ["propext"],
                     [], "d" * 64, CLOSURE, "e" * 64)
    r.tag = TAG
    return r


# ---------------------------------------------------------------- render
def test_render_runs_each_section_once_in_order_with_its_namespace():
    src = K.render_composite(_sections())
    assert src.count("namespace TelperionK.Audit\n") == 1 and src.count("namespace TelperionK.Fingerprint\n") == 1
    assert src.count("namespace TelperionK.Probe2\n") == 1
    calls = re.findall(r'TelperionK\.runSection "(\w+)" (\d+) \(TelperionK\.(\w+)\.run( c)?\)', src)
    assert calls == [("AUDIT", "0", "Audit", " c"), ("FP", "1", "Fingerprint", ""), ("PROBE", "2", "Probe2", "")]
    assert src.count("def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit") == 1
    assert K.plan_of(_sections()) == PLAN


def test_the_wrapper_restores_state_budgets_caps_and_flushes():
    src = K.render_composite(_sections())
    w = src[src.index("def runSection"):src.index("end TelperionK\n", src.index("def runSection"))]
    for needed in ('TelperionReplay.line s!"SEC {key} {i} BEGIN"', "let sCore ← getThe Core.State",
                   "let sMeta ← getThe Meta.State", "let sTerm ← getThe Term.State",
                   f"maxHeartbeats := {DEFAULT_HEARTBEATS} * 1000", "withCurrHeartbeats do",
                   "tryCatchRuntimeEx body fun ex => do", ".take 500", "finally",
                   "modifyThe Core.State fun _ => sCore", "modifyThe Meta.State fun _ => sMeta",
                   "modifyThe Term.State fun _ => sTerm", 'TelperionReplay.line s!"SEC {key} {i} END"',
                   "(← IO.getStdout).flush"):
        assert needed in w, needed
    assert w.index("finally") < w.index("modifyThe Core.State") < w.index('"SEC {key} {i} END"') < w.index("flush")


def test_render_refuses_a_witness_a_bad_order_a_duplicate_and_nothing():
    with pytest.raises(ValueError, match="witness"):
        ProbeSection(ProbeSpec("TpK", "TpK.t", witness="⟨4, rfl⟩"))
    with pytest.raises(ValueError, match="witness"):
        S3Section(ProbeSpec("TpK", "TpK.t", witness="⟨4, rfl⟩"))
    a, f, p = _sections()
    with pytest.raises(ValueError, match="order"):
        K.render_composite([f, a, p])
    with pytest.raises(ValueError, match="order"):
        K.render_composite([p, a])
    with pytest.raises(ValueError, match="duplicate"):
        K.render_composite([a, f, p, ProbeSection(ProbeSpec("TpK", "TpK.t"))])
    with pytest.raises(ValueError, match="at least one"):
        K.render_composite([])


# ---------------------------------------------------------------- demux: the good case and the parsers
def test_a_good_composite_splits_and_each_section_parses_as_its_separate_run():
    out = _out(GOOD)
    slices, why = K.split_sections(out, TAG, PLAN)
    assert why is None and sorted(slices) == [0, 1, 2]
    res = K.section_results(_sections(), _replay(out))
    a = replayed_audit_result(ReplayResult("OK", "d", _audit_lines(), "", ["propext"], [], "d" * 64, CLOSURE,
                                           "e" * 64), ANONCE)
    assert res[0].verdict == a.verdict == "PASS" and [t.name for t in res[0].targets] == ["TpK.t"]
    assert res[0].olean_sha256 == "d" * 64 and res[0].olean_closure == CLOSURE
    sep_fp = fingerprint.fingerprints_from_replay(
        ReplayResult("OK", "d", [], "\n".join(FP_RAW) + "\n", ["propext"], [], "d" * 64, CLOSURE, "e" * 64),
        FNONCE, ["TpK.t"], "type")
    assert dict(res[1]) == dict(sep_fp) and res[1].trusted_env_sha256 == "e" * 64
    sep_probe = negation_probe.classify_replay(
        ReplayResult("OK", "d", PROBE_LINES, "", ["propext"], [], "d" * 64, CLOSURE, "e" * 64), ProbeSpec("TpK", "TpK.t"))
    assert res[2] == sep_probe


def test_an_s3_section_parses_as_run_s3():
    spec = ProbeSpec("TpK", "TpK.t")
    out = _out(_sec("S3", 0, PROBE_LINES))
    (got,) = K.section_results([S3Section(spec)], _replay(out))
    sep = vacuity_sections.columns_from_replay(
        ReplayResult("OK", "d", PROBE_LINES, "", ["propext"], [], "d" * 64, CLOSURE, "e" * 64), spec)
    assert got == sep


def test_a_failed_replay_reaches_every_section_unchanged():
    r = ReplayResult("FAILED", "the target module uses sorryAx (axioms=[sorryAx])", [], "", None)
    res = K.section_results(_sections(), r)
    sep = replayed_audit_result(r, ANONCE)
    assert (res[0].verdict, res[0].failures) == (sep.verdict, sep.failures) and sep.verdict == "FAIL"
    assert isinstance(res[1], ValueError) and "replay refused" in str(res[1])
    assert res[2] == negation_probe.classify_replay(r, ProbeSpec("TpK", "TpK.t"))


# ---------------------------------------------------------------- demux controls (Q-8): each is PROTOCOL
def _protocol(items, plan=PLAN, **kw):
    slices, why = K.split_sections(_out(items, **kw), TAG, plan)
    assert slices is None and why, why
    return why


@pytest.mark.parametrize("name,items", [
    ("stray tagged line between sections", GOOD[:len(_sec("AUDIT", 0, _audit_lines()))] + [("STRAY", True)]
     + GOOD[len(_sec("AUDIT", 0, _audit_lines())):]),
    ("duplicated BEGIN", [("SEC AUDIT 0 BEGIN", True)] + GOOD),
    ("missing END", [x for x in GOOD if x[0] != "SEC FP 1 END"]),
    ("END with no BEGIN", [("SEC AUDIT 0 END", True)] + GOOD),
    ("nested section", _sec("AUDIT", 0, [])[:1] + _sec("FP", 1, FP_RAW, tagged=False) + _sec("AUDIT", 0, [])[1:]
     + _sec("PROBE", 2, PROBE_LINES)),
    ("out-of-order index", _sec("AUDIT", 0, _audit_lines()) + _sec("PROBE", 2, PROBE_LINES)
     + _sec("FP", 1, FP_RAW, tagged=False)),
    ("unknown key", GOOD[:-len(_sec("PROBE", 2, PROBE_LINES))] + _sec("BOGUS", 2, PROBE_LINES)),
    ("index past N", GOOD + _sec("PROBE", 3, PROBE_LINES)),
    ("extra complete section after the last", GOOD + _sec("PROBE", 2, PROBE_LINES)),
    ("zero sections", []),
    ("a malformed tagged SEC line", GOOD[:1] + [("SEC AUDIT zero RAISED x", True)] + GOOD[1:]),
    ("a forged complete AUDIT after the last section", GOOD + _sec("AUDIT", 0, _audit_lines())),
])
def test_demux_control_gives_protocol(name, items):
    _protocol(items)


def test_output_cut_off_mid_section_is_protocol():
    _protocol(GOOD[:5], done=False)


def test_protocol_makes_every_section_error():
    out = _out([("SEC AUDIT 0 BEGIN", True)] + GOOD)
    res = K.section_results(_sections(), _replay(out))
    assert res[0].verdict == "" and any("PROTOCOL" in f for f in res[0].failures)
    assert isinstance(res[1], ValueError) and "PROTOCOL" in str(res[1])
    assert res[2].verdict == "ERROR" and "PROTOCOL" in res[2].detail


def test_a_nonzero_exit_with_complete_markers_is_error_everywhere():
    r = ReplayResult("ERROR", "lean exited 137: killed", [], _out(GOOD), None)
    res = K.section_results(_sections(), r)
    assert res[0].verdict == "" and isinstance(res[1], ValueError) and res[2].verdict == "ERROR"


def test_a_forged_sec_line_without_the_tag_is_untagged_and_ignored():
    items = GOOD[:1] + [("SEC AUDIT 0 END", False), ("SEC FP 1 BEGIN", False)] + GOOD[1:]
    slices, why = K.split_sections(_out(items), TAG, PLAN, _sections())
    assert why is None and "SEC AUDIT 0 END" in slices[0].raw and slices[0].foreign is None


def test_raised_isolates_one_section():
    items = _sec("AUDIT", 0, _audit_lines()) + [("SEC FP 1 BEGIN", True), ("SEC FP 1 RAISED " + "x" * 10, True),
                                                ("SEC FP 1 END", True)] + _sec("PROBE", 2, PROBE_LINES)
    out = _out(items)
    slices, why = K.split_sections(out, TAG, PLAN)
    assert why is None and slices[1].raised == "x" * 10
    res = K.section_results(_sections(), _replay(out))
    assert res[0].verdict == "PASS" and isinstance(res[1], ValueError) and "RAISED" in str(res[1])
    assert res[2] == negation_probe.classify_replay(
        ReplayResult("OK", "d", PROBE_LINES, "", ["propext"], [], "d" * 64, CLOSURE, "e" * 64), ProbeSpec("TpK", "TpK.t"))


def test_raised_after_end_or_twice_is_protocol():
    _protocol(GOOD[:-1] + [("SEC PROBE 2 RAISED late", True)] + GOOD[-1:] + [("SEC PROBE 2 RAISED x", True)])
    _protocol(_sec("AUDIT", 0, []) [:1] + [("SEC AUDIT 0 RAISED a", True), ("SEC AUDIT 0 RAISED b", True)]
              + _sec("AUDIT", 0, [])[1:] + GOOD[len(_sec("AUDIT", 0, _audit_lines())):])


# ---------------------------------------------------------------- slices (Q-9)
@pytest.mark.parametrize("where,line,tagged", [
    (0, f"FP-BEGIN {FNONCE} TpK.t", False),       # a fingerprint line inside the AUDIT slice
    (0, "FALSE PROVED axioms=[]", True),           # a probe line inside the AUDIT slice
    (1, "@@" + ANONCE + "\tverdict\tPASS", True),  # an audit line inside the FP slice
    (2, "@@" + ANONCE + "\tverdict\tPASS", True),  # an audit line inside a probe slice
    (2, f"FP-DONE {FNONCE}", False),               # a fingerprint line inside a probe slice
])
def test_another_sections_protocol_inside_a_slice_errors_that_section(where, line, tagged):
    parts = [_sec("AUDIT", 0, _audit_lines()), _sec("FP", 1, FP_RAW, tagged=False), _sec("PROBE", 2, PROBE_LINES)]
    parts[where] = parts[where][:-1] + [(line, tagged)] + parts[where][-1:]
    out = _out([x for p in parts for x in p])
    slices, why = K.split_sections(out, TAG, PLAN, _sections())
    assert why is None and slices[where].foreign
    assert all(slices[k].foreign is None for k in range(3) if k != where)
    res = K.section_results(_sections(), _replay(out))
    bad = res[where]
    if where == 0:
        assert bad.verdict == "" and any("foreign" in f for f in bad.failures)
    elif where == 1:
        assert isinstance(bad, ValueError) and "foreign" in str(bad)
    else:
        assert bad.verdict == "ERROR" and "foreign" in bad.detail


def test_each_slice_holds_only_its_own_lines():
    slices, _ = K.split_sections(_out(GOOD), TAG, PLAN)
    assert slices[0].lines == tuple(_audit_lines()) and slices[2].lines == tuple(PROBE_LINES)
    assert slices[1].lines == () and slices[1].raw.splitlines() == FP_RAW
