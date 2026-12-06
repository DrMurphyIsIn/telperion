"""K-3 K3-3: label v3 (K3_SHEET v0.5 37c647fb; bb REVIEW_K3_SHEET_v0.5 4855e340, h-1..h-5, Q-1, Q-2), with no Lean.

label_v3(LabelV3Input) is appended to vacuity_battery; `label` and `_label_refutation` (the v2 rule S3b's labels were
computed with) stay byte-unchanged, and every caller but `prove --kernel` (K3-5) keeps v2 (c-5). Outcomes, first match
wins:
1. ERROR (non-passing; F printed when REFUTED, n-1): a full column or examined is ERROR(...) (the tie, h-4), the p = m
   cross-check found two readings (e-3), or author R2 on a row that is not ordinary with HEAD LE.le (h-5);
2. FALSE (refuted), as v2;
3. INCONSISTENT: V8 = INCONSISTENT(proved False) (Q-2), its own outcome, non-passing;
4. VACUOUS, on any shape and before the refutation route (h-2), by kind: hypotheses contradictory (kernel-checked):
   V3FULL or the old split's V3 = VACUOUS on an ordinary shape (h-1), V3[premises] = VACUOUS on the Not-form; the
   conclusion trivially true by its text (V1); the statement literally True or False after unfolding (V8);
5. the refutation shapes: `_label_refutation` on the row with V6 := V6FULL and, on the Not-form, V3[premises] from
   V3FULL (Q-A), then V3FULL[probe];
6. the ordinary rule of v2 with V3FULL in place of V3, then ` | V3=<old V3> examined <count>`.
` | V6[split]=<S3's V6>` closes the label when exactly one of V6FULL and S3's V6 is a FLAG (n-2)."""
from __future__ import annotations

import hashlib
import inspect
from dataclasses import replace

import pytest
import sympy as sp

import k3_zoo_v3 as z3
import s3b_registry as reg
from telperion import statement_authors as SA
from telperion import vacuity_battery as vb
from telperion import vacuity_probes as vp
from telperion.checks import vacuity_sections
from telperion.kernel import telescope as T
from telperion.kernel.render_ref import render_stmt
from telperion.trust import claims

NH = "N/A(no hypotheses)"
NA2 = "NOT_APPLICABLE(no certificate)"
UNS = "UNSEARCHED(no Testable instance)"


def _full(v3full="PROBE_ONLY", probe="-", ex="1/1", v6="-", v5="PASS[elab]", note=""):
    return T.FullColumns(v3full, probe, ex, v6, v5, note)


def _row(**kw):
    base = dict(F="NOT_REFUTED[plausible, seed=271828]", V1="PASS[text]", V2=NA2, V3="PROBE_ONLY", V4="WITNESSED",
                V5="PASS[elab]", V8="PASS[elab]", V9="UNCONDITIONAL")
    base.update(kw)
    return vb.Row("t", **base)


def _in(row=None, full=None, examined="1/1", same=None, head="LE.le", author=None):
    return vb.LabelV3Input(row=row or _row(), examined=examined, full=full or _full(), same=same, head=head,
                           author=author)


# ---------------------------------------------------------------- c-5: v2 is byte-unchanged; versions
# md5 of inspect.getsource at 97f6dbe, taken before any K3-3 edit
V2_SOURCES = {"label": "b939c578551f4779901b115bb449bf74", "_label_refutation": "c39d83ca543d0724ebe763f694d50d2f"}


@pytest.mark.parametrize("name", sorted(V2_SOURCES))
def test_the_v2_rule_is_byte_unchanged(name):
    src = inspect.getsource(getattr(vb, name)).encode("utf-8")
    assert hashlib.md5(src).hexdigest() == V2_SOURCES[name]


def test_label_versions():
    assert vb.LABEL_VERSIONS == ("v2", "v3")


def test_s3b_v2_labels_still_reproduce():
    """c-5: s3_label (v2) on R reproduces LABELS_V4; the existing registry test pins the same bytes."""
    out = []
    for name in reg.R:
        lean, head, prem, F, V3, V4, V1e, V6, verdict, V5e, V8e = reg.R[name]
        c = vp.S3Columns(F=F, V3=V3, V4=V4, V1elab=V1e, V6=V6, verdict=verdict, HEAD=head, PREMISES=prem,
                         V5elab=V5e, V8elab=V8e)
        h, lab = vp.report_lines(name, c, lean + "\n", V2=NA2, V9="UNCONDITIONAL")
        out += [h + "\n", lab + "\n"]
    assert "".join(out) == reg.LABELS_V4_TEXT


# ---------------------------------------------------------------- Q-1: the pending exit (the user's word at K3-5)
def test_the_pending_exit_constants():
    """Label ERROR, K3-c's REFUTED and INCONSISTENT are all 11 (GATE_ERROR) with different stage names."""
    # K3-5: the user's word is given; the table is real (LABEL_V3_EXIT) and its stages are public
    e, r, i = (vb.LABEL_V3_EXIT[k] for k in ("ERROR", "REFUTED", "INCONSISTENT"))
    assert e[0] == r[0] == i[0] == claims.KERNEL_EXIT[claims.Status.GATE_ERROR] == 11
    assert (e[1], r[1], i[1]) == ("vacuity", "refuted", "inconsistent")
    assert {e[1], r[1], i[1]} <= set(claims.GATE_STAGES)


# ---------------------------------------------------------------- outcome 1: ERROR
@pytest.mark.parametrize("field", ["examined", "V3FULL", "V3FULL_probe", "examined_full", "V6FULL"])
def test_error_when_a_tie_column_is_error(field):
    full, ex = _full(), "1/1"
    if field == "examined":
        ex = "ERROR(p=2 differs from S3 PREMISES 1)"
    else:
        full = replace(full, **{field: "ERROR(p=2 differs from S3 PREMISES 1)"})
    assert vb.label_v3(_in(full=full, examined=ex)) == "ERROR | ERROR(p=2 differs from S3 PREMISES 1) | UNCONDITIONAL"


def test_error_on_two_readings_of_one_telescope():
    """e-3: never a choice between the two sides."""
    d = "DISCREPANCY(p = m: V3FULL VACUOUS, S3 V3 PROBE_ONLY)"
    assert vb.label_v3(_in(same=d)) == f"ERROR | same telescope, two readings: {d} | UNCONDITIONAL"


def test_error_prints_a_refuted_f():
    """n-1: a tie error outranks REFUTED; the label still prints F."""
    got = vb.label_v3(_in(row=_row(F="REFUTED(kernel-checked)"), examined="ERROR(x)"))
    assert got == "ERROR | ERROR(x) | F: REFUTED(kernel-checked) | UNCONDITIONAL"


def test_error_on_an_unread_head():
    """h-4, through full_columns: an unread S3 HEAD is ERROR in every full column, so outcome 1."""
    s3 = vacuity_sections.columns(["PREMISES 1", "FALSE FAILED x", "NEGATION SUCCESS", "ELAB PASS", "TRIV NONE",
                                   "HEAD FAILED x", "V8 PASS", "V5 DONE empty= unknown= skipped="], False)
    full = T.full_columns(T.TeleResult("COUNTS", 1, 0, 1, 2, "PROVED CLEAN", "NONE"), s3)
    assert vb.label_v3(_in(full=full, examined="UNEXAMINED(0 of 1)", head=s3.HEAD)) == \
        "ERROR | ERROR(S3 HEAD not read) | UNCONDITIONAL"


# ---------------------------------------------------------------- outcomes 2-4
def test_refuted_as_v2():
    r = _row(F="REFUTED(evaluated)")
    assert vb.label_v3(_in(row=r)) == vb.label(r) == "FALSE (refuted) | F: REFUTED(evaluated) | UNCONDITIONAL"


def test_inconsistent_is_its_own_outcome():
    """Q-2: V8 INCONSISTENT(proved False) is a proved False, not a vacuous statement."""
    got = vb.label_v3(_in(row=_row(V8="INCONSISTENT(proved False)")))
    assert got == ("INCONSISTENT | the statement is False after unfolding and proved without sorryAx: "
                   "V8=INCONSISTENT(proved False) | UNCONDITIONAL")


def test_vacuous_hypotheses_by_v3full():
    assert vb.label_v3(_in(full=_full("VACUOUS"))) == \
        "VACUOUS | hypotheses contradictory (kernel-checked): V3FULL=VACUOUS | UNCONDITIONAL"


def test_vacuous_hypotheses_by_the_old_split_when_v3full_did_not_find_it():
    """h-1: old V3 VACUOUS (a kernel-checked False from SOME hypotheses), V3FULL PROBE_ONLY on the larger context
    (p < m): still VACUOUS."""
    got = vb.label_v3(_in(row=_row(V3="VACUOUS"), full=_full("PROBE_ONLY", ex="2/2"), examined="PARTIAL(1 of 2)"))
    assert got == "VACUOUS | hypotheses contradictory (kernel-checked): V3=VACUOUS | UNCONDITIONAL"


def test_vacuous_hypotheses_on_the_not_form():
    """h-2: on the Not-form, V3[premises] from V3FULL = VACUOUS is the VACUOUS outcome (as t_contra_arrow)."""
    r = _row(shape="refutation(Not-form)[elab only]", V3="OPEN(no kernel record)", V3p="PROBE_ONLY",
             V3prem="PROBE_ONLY", V4="N/A(refutation)")
    got = vb.label_v3(_in(row=r, full=_full("VACUOUS", ex="2/2"), examined="UNEXAMINED(0 of 2)", head="Not"))
    assert got == "VACUOUS | hypotheses contradictory (kernel-checked): V3[premises]=VACUOUS | UNCONDITIONAL"


def test_vacuous_on_the_not_form_by_the_old_split():
    """h-1 on the Not-form: the old split's V3[premises] VACUOUS still counts."""
    r = _row(shape="refutation(Not-form)[elab only]", V3="OPEN(no kernel record)", V3p="VACUOUS", V3prem="VACUOUS",
             V4="N/A(refutation)")
    got = vb.label_v3(_in(row=r, full=_full("PROBE_ONLY", ex="2/2"), examined="PARTIAL(1 of 2)", head="Not"))
    assert got == "VACUOUS | hypotheses contradictory (kernel-checked): V3[premises]=VACUOUS | UNCONDITIONAL"


def test_a_false_form_never_reads_vacuous_hypotheses():
    """B1 (ii): the False-form's full probe is V3FULL[probe], never VACUOUS."""
    r = _row(shape="refutation(False-form)[elab only]", V3="OPEN(no kernel record)", V3p="VACUOUS",
             V4="N/A(refutation)")
    got = vb.label_v3(_in(row=r, full=_full("N/A(refutation)", "VACUOUS"), head="False"))
    assert got.startswith("kernel-checked; open: V3=OPEN(no kernel record)") and got.endswith("V3FULL[probe]=VACUOUS")


@pytest.mark.parametrize("shape,head", [("ordinary", "Eq"), ("refutation(Not-form)[elab only]", "Not"),
                                        ("refutation(False-form)[elab only]", "False")])
def test_v1_and_v8_vacuous_come_before_the_refutation_route(shape, head):
    """h-2: V1 = VACUOUS[text] and V8 = VACUOUS[elab] give VACUOUS on any shape."""
    full = _full("N/A(refutation)" if head == "False" else "PROBE_ONLY")
    for col, kind in (("V1", "conclusion trivially true by its text: V1=VACUOUS[text]"),
                      ("V8", "statement literally True or False after unfolding: V8=VACUOUS[elab]")):
        r = _row(shape=shape, **{col: "VACUOUS[text]" if col == "V1" else "VACUOUS[elab]"})
        assert vb.label_v3(_in(row=r, full=full, head=head)) == f"VACUOUS | {kind} | UNCONDITIONAL"


# ---------------------------------------------------------------- outcomes 5-6, n-2
def test_full_label_with_the_examined_suffix():
    assert vb.label_v3(_in(examined="UNEXAMINED(0 of 2)")) == \
        f"verified, non-vacuous | UNCONDITIONAL | V2={NA2} | V3=PROBE_ONLY examined UNEXAMINED(0 of 2)"


@pytest.mark.parametrize("v3full", ["inconclusive", "inconclusive(False proved with unclean axioms)",
                                    T.FULL_NONCOMPOSITE])
def test_a_v3full_other_than_probe_only_or_vacuous_is_open(v3full):
    got = vb.label_v3(_in(full=_full(v3full), examined=T.EXAMINED_NONCOMPOSITE
                          if v3full == T.FULL_NONCOMPOSITE else "1/1"))
    assert got.startswith(f"kernel-checked; open: V3FULL={v3full} | UNCONDITIONAL")


def test_v3_itself_does_not_gate_under_v3():
    """F-2 (2): the old split's V3 inconclusive is printed, not gating, when V3FULL is PROBE_ONLY."""
    got = vb.label_v3(_in(row=_row(V3="inconclusive")))
    assert got == f"verified, non-vacuous | UNCONDITIONAL | V2={NA2} | V3=inconclusive examined 1/1"


@pytest.mark.parametrize("s3v6,v6full,split", [
    (NH, "FLAG(conclusion provable without hypotheses: omega)", True),
    ("FLAG(conclusion provable without hypotheses: omega)", "-", True),
    ("FLAG(conclusion provable without hypotheses: omega)", "FLAG(conclusion provable without hypotheses: omega)",
     False),
    (NH, "-", False),
])
def test_v6_split_is_printed_when_exactly_one_side_flags(s3v6, v6full, split):
    got = vb.label_v3(_in(row=_row(V6=s3v6), full=_full(v6=v6full)))
    assert got.endswith(f" | V6[split]={s3v6}") is split
    assert (f"flags: V6={v6full}" in got) is (v6full != "-")


# ---------------------------------------------------------------- c-1, c-2, h-5: author R2
R2_TEXT = "NOT_APPLICABLE(statement rendered by R2 from the input; the certificate cannot change it)"


def test_the_statement_authors_table():
    """c-2: a table of its own, outside emitter_sensitivity.REGISTRY."""
    assert set(SA.STATEMENT_AUTHORS) == {"R2"}
    assert SA.STATEMENT_AUTHORS["R2"].v2 == R2_TEXT and SA.STATEMENT_AUTHORS["R2"].v9 == "UNCONDITIONAL"
    from telperion import emitter_sensitivity as es
    assert "R2" not in es.REGISTRY


def test_author_r2_full_label():
    r = _row(V2=R2_TEXT, V9="UNDECLARED", F=UNS)
    got = vb.label_v3(_in(row=r, author="R2", examined="UNEXAMINED(0 of 2)", full=_full(ex="2/2")))
    assert got == (f"verified, non-vacuous | F: {UNS} | UNCONDITIONAL | V2={R2_TEXT} | "
                   "V3=PROBE_ONLY examined UNEXAMINED(0 of 2)")


def test_author_r2_v2_must_be_the_table_text():
    got = vb.label_v3(_in(row=_row(V2=NA2), author="R2"))
    assert got.startswith(f"kernel-checked; open: V2={NA2} | UNCONDITIONAL")


def test_without_author_the_r2_text_is_not_accepted():
    """c-1: no file-based row can carry R2's stance."""
    got = vb.label_v3(_in(row=_row(V2=R2_TEXT)))
    assert got.startswith(f"kernel-checked; open: V2={R2_TEXT} |")
    assert vb.label(_row(V2=R2_TEXT)).startswith(f"kernel-checked; open: V2={R2_TEXT} |")


@pytest.mark.parametrize("author", ["r2", "R3", "DirectPolyaEmitter", ""])
def test_author_is_r2_or_none(author):
    with pytest.raises(ValueError):
        _in(author=author)


@pytest.mark.parametrize("shape,head,emitter", [("refutation(False-form)[elab only]", "False", None),
                                                ("ordinary", "Eq", None),
                                                ("ordinary", "LE.le", "DirectPolyaEmitter")])
def test_author_r2_needs_an_ordinary_le_row(shape, head, emitter):
    """h-5: R2's template is `(0:ℝ) ≤ e` over `0 ≤ s` hypotheses; anything else under author R2 is ERROR."""
    r = _row(shape=shape, emitter=emitter, V2=R2_TEXT)
    got = vb.label_v3(_in(row=r, author="R2", head=head))
    assert got.startswith("ERROR | author R2 needs an ordinary LE.le row with no emitter")


# ---------------------------------------------------------------- c-3: the fact V9 UNCONDITIONAL rests on
U, V, W = (sp.Symbol(n, nonnegative=True) for n in ("u", "v", "w"))


@pytest.mark.parametrize("expr,syms", [
    (sp.Integer(3), ()),
    (U, (U,)),
    (U * V + 1, (U, V)),
    (U ** 2 - 2 * U * V + V ** 2, (U, V)),
    (U * V * W + U / (V + 1), (U, V, W)),
])
def test_r2s_statement_has_exactly_the_domain_hypotheses(expr, syms):
    prop = render_stmt(expr, syms).prop
    names = [str(s) for s in syms]
    if not names:
        assert prop.startswith("(0:ℝ) ≤ ") and "∀" not in prop and "→" not in prop
        return
    head = f"∀ ({' '.join(names)} : ℝ), " + "".join(f"0 ≤ {n} → " for n in names)
    assert prop.startswith(head)
    rest = prop[len(head):]
    assert rest.startswith("(0:ℝ) ≤ ") and "→" not in rest and "∀" not in rest
    assert prop.count("→") == len(names)


# ---------------------------------------------------------------- K3-3b (bb i-1): an ordinary shape with a suffix
# decide_shape("Eq", "FiniteDecideEmitter", "fd_1") (a DATA_DEPENDENT registry row, no per-instance metadata)
DD = "ordinary[elab; registry: data-dependent]"


def test_the_suffixed_ordinary_shape_is_what_decide_shape_gives():
    assert vb.decide_shape("Eq", "FiniteDecideEmitter", "fd_1") == DD


def _dd_row(**kw):
    return _row(shape=DD, emitter="FiniteDecideEmitter", V2="PASS[gateB]", **kw)


@pytest.mark.parametrize("v3,v3full,fired", [("PROBE_ONLY", "VACUOUS", "V3FULL"), ("VACUOUS", "PROBE_ONLY", "V3")])
def test_vacuous_hypotheses_on_a_suffixed_ordinary_shape(v3, v3full, fired):
    """i-1: the ordinary shape with the data-dependent suffix reaches VACUOUS like the plain one (h-1 included)."""
    got = vb.label_v3(_in(row=_dd_row(V3=v3), full=_full(v3full), head="Eq"))
    assert got == f"VACUOUS | hypotheses contradictory (kernel-checked): {fired}=VACUOUS | UNCONDITIONAL"


def test_outcome_6_prints_a_suffixed_shape_as_v2_does():
    got = vb.label_v3(_in(row=_dd_row(), head="Eq"))
    assert got == f"verified, non-vacuous | UNCONDITIONAL | shape={DD} | V3=PROBE_ONLY examined 1/1"
    assert vb.label(_dd_row()) == f"verified, non-vacuous | UNCONDITIONAL | shape={DD}"


def test_a_discrepancy_shape_stays_open_with_its_shape():
    """i-1: a DISCREPANCY shape is not ordinary: it never reads VACUOUS hypotheses and stays open, shape printed."""
    sh = "DISCREPANCY(elab=refutation(False-form), registry=NEVER)"
    got = vb.label_v3(_in(row=_row(shape=sh), full=_full("VACUOUS"), head="False"))
    assert got.startswith(f"kernel-checked; open: shape={sh}") and "VACUOUS |" not in got


# ---------------------------------------------------------------- h-3: the registered label v3 strings
def _s3b_input(name):
    lean, head, prem, F, V3, V4, V1e, V6, verdict, V5e, V8e = reg.R[name]
    c = vp.S3Columns(F=F, V3=V3, V4=V4, V1elab=V1e, V6=V6, verdict=verdict, HEAD=head, PREMISES=prem, V5elab=V5e,
                     V8elab=V8e)
    row = vp.battery_row(name, c, lean + "\n", V2=NA2, V9="UNCONDITIONAL")
    p, k, n, m = z3.S3B_PKNM[name]
    ex = T.examined_of(T.TeleResult("COUNTS", p, k, n, m, "FAILED", "NONE"), c)
    v3full, v6full = z3.S3B_FULL_P_LT_M.get(name, (V3, V6))
    full = T.FullColumns("N/A(refutation)" if head == "False" else v3full, V3 if head == "False" else "-",
                         NH if n == 0 else f"{n}/{n}", v6full, z3.S3B_V5FULL.get(name, V5e), "")
    return vb.LabelV3Input(row=row, examined=ex, full=full, same=None, head=head, author=None)


def _new_input(name):
    today, exp = z3.REG[name]["today"], z3.REG[name]["expected"]
    lean = next(r.lean for r in z3.ZOO_V3 if r.name == name)
    v6 = z3.LABEL_READS.get((name, "V6"), today["V6"])
    c = vp.S3Columns(F=today["F"], V3=today.get("V3[probe]", today["V3"]), V4=today["V4"], V1elab="N/A", V6=v6,
                     HEAD=today["HEAD"], PREMISES=exp["pkm"][0], V5elab=today.get("V5", "PASS[elab]"),
                     V8elab="PASS[elab]")
    row = vp.battery_row(name, c, lean + "\n", V2=NA2, V9="UNCONDITIONAL")
    v6full = z3.LABEL_READS.get((name, "V6FULL"), exp["V6FULL"])
    full = T.FullColumns(exp["V3FULL"], exp["V3FULL[probe]"], exp["examined"], v6full, exp["V5FULL"],
                         exp.get("V5note", ""))
    return vb.LabelV3Input(row=row, examined=today["examined"], full=full, same=None, head=today["HEAD"],
                           author=None)


def _input(name):
    if name == "t_def":
        c = vacuity_sections.columns(["NOTTHEOREM def"], False)
        row = vp.battery_row(name, c, "def t_def : ℕ := 3\n", V2=NA2, V9="UNCONDITIONAL")
        full = T.full_columns(T.TeleResult("NOTTHEOREM"), c)
        return vb.LabelV3Input(row=row, examined=T.examined_of(T.TeleResult("NOTTHEOREM"), c), full=full, same=None,
                               head=c.HEAD, author=None)
    return _s3b_input(name) if name in reg.R else _new_input(name)


def test_every_zoo_row_has_a_registered_v3_label():
    assert set(z3.LABEL_V3) == {r.name for r in z3.ZOO_V3} and len(z3.LABEL_V3) == 35     # K3-9: + t_false_real


@pytest.mark.parametrize("name", [r.name for r in z3.ZOO_V3])
def test_registered_v3_label(name):
    assert vb.label_v3(_input(name)) == z3.LABEL_V3[name]


# the two SOSRefutation rows (sheet v0.4 section 3, c-6's label column): S3b's b5 row (7bed9dc5) fields; x2_plus_1's
# V3FULL[probe] is PROBE_ONLY or VACUOUS (bb c-6), so it has two registered strings
SOSREF_V3 = {
    ("G1.SOSRef.sos_ref_x2_plus_1", "VACUOUS"): "VACUOUS",
    ("G1.SOSRef.sos_ref_x2_plus_1", "PROBE_ONLY"): "PROBE_ONLY",
    ("G1.SOSRef.sos_ref_x_nonneg_and_x_plus_1", "VACUOUS"): "VACUOUS",
}
SOSREF_LABEL = ("kernel-checked; open: V2=OPEN[gateB not run], V3=OPEN(no kernel record), V9=UNDECLARED | "
                f"F: {UNS} | UNDECLARED | shape=refutation(False-form) | V3[probe]=PROBE_ONLY | V3FULL[probe]=")


@pytest.mark.parametrize("thm,probe", sorted(SOSREF_V3))
def test_sosref_v3_label(thm, probe):
    r = vb.Row(thm, F=UNS, V1="PASS[text]", V2="OPEN[gateB not run]", V3="OPEN(no kernel record)",
               V4="N/A(refutation)", V5="PASS[elab]", V6=NH, V8="PASS[elab]", V9="UNDECLARED",
               shape="refutation(False-form)", V3p="PROBE_ONLY", emitter="SOSRefutationEmitter")
    n = 1 if thm.endswith("x2_plus_1") else 2
    x = vb.LabelV3Input(row=r, examined=f"UNEXAMINED(0 of {n})", full=T.FullColumns("N/A(refutation)", probe,
                        f"{n}/{n}", "-", "PASS[elab]", ""), same=None, head="False", author=None)
    assert vb.label_v3(x) == SOSREF_LABEL + SOSREF_V3[(thm, probe)]


# ---------------------------------------------------------------- h-3 / Q-3: the equivalence pin
def _forced(x: vb.LabelV3Input) -> vb.LabelV3Input:
    """Full columns forced to the row's own V3, V6 and (K3-3c, bb k-1) V5 (examined[full] to its own n), no note,
    same None."""
    r = x.row
    return replace(x, full=T.FullColumns(r.V3, "-", x.full.examined_full, r.V6, r.V5, ""), same=None)


def _reaches_5_or_6(name):
    """A registered outcome 5 or 6 whose own V5 is not VACUOUS[elab] (forced to it, kind 4 would fire: the IsEmpty
    rows, which v2 holds open on that V5)."""
    lab = z3.LABEL_V3[name]
    own_v5 = reg.R[name][9] if name in reg.R else z3.REG.get(name, {}).get("today", {}).get("V5", "PASS[elab]")
    return lab.startswith(("verified", "kernel-checked")) and "shape=" not in lab and own_v5 != "VACUOUS[elab]"


PIN_ROWS = [r.name for r in z3.ZOO_V3 if _reaches_5_or_6(r.name)]


def test_the_pin_covers_named_and_arrow_rows():
    assert {"t_gen", "t_alone", "t_unsat", "t_v6_arrow", "t_ne_arrow", "t_r2", "t_inst"} <= set(PIN_ROWS)


@pytest.mark.parametrize("name", PIN_ROWS)
def test_v3_is_v2_plus_the_suffix_where_b1_changes_nothing(name):
    x = _forced(_input(name))
    assert vb.label_v3(x) == f"{vb.label(x.row)} | V3={x.row.V3} examined {x.examined}"


# K3-3b (i-1): the pin on rows with the suffixed ordinary shape, one reaching outcome 5 and one outcome 6
DD_PIN = {"dd_verified": dict(), "dd_open": dict(V4="PROBE_ONLY", F=UNS)}


@pytest.mark.parametrize("case", sorted(DD_PIN))
def test_v3_is_v2_plus_the_suffix_on_a_suffixed_ordinary_shape(case):
    x = _forced(_in(row=_dd_row(**DD_PIN[case]), head="Eq"))
    assert vb.label_v3(x) == f"{vb.label(x.row)} | V3={x.row.V3} examined {x.examined}"
    assert f"shape={DD}" in vb.label_v3(x)


# ---------------------------------------------------------------- g-2: one source, on every registered row
CORPUS_SHAPES = (   # s3/s3b/out/b5_tables.out (7bed9dc5e011be2191fa966358e007ca) rows 63-97: theorem, emitter, HEAD, shape
    ("BernoulliInequality.bernoulli_k2", "DirectPolyaEmitter", "LE.le", "ordinary"),
    ("BernoulliInequality.bernoulli_k3", "DirectPolyaEmitter", "LE.le", "ordinary"),
    ("BernoulliInequality.bernoulli_k4", "DirectPolyaEmitter", "LE.le", "ordinary"),
    ("BernoulliInequality.bernoulli_k5", "DirectPolyaEmitter", "LE.le", "ordinary"),
    ("BernoulliInequality.bernoulli_k6", "DirectPolyaEmitter", "LE.le", "ordinary"),
    ("G1.Handelman.handelman_1_minus_x2", "HandelmanEmitter", "LE.le", "ordinary"),
    ("G1.Handelman.handelman_xy", "HandelmanEmitter", "LE.le", "ordinary"),
    ("G1.Handelman.handelman_found_1mx2", "HandelmanEmitter", "LE.le", "ordinary"),
    ("G1.Handelman.handelman_found_box", "HandelmanEmitter", "LE.le", "ordinary"),
    ("G1.Padic.le_pow_mul_of_le_mul", "PadicValuationEmitter", "LE.le", "ordinary"),
    ("G1.Padic.padicValRat_mul3", "PadicValuationEmitter", "Eq", "ordinary"),
    ("G1.Padic.v23_root_num", "PadicValuationEmitter", "And", "ordinary"),
    ("G1.Padic.v23_root_den", "PadicValuationEmitter", "And", "ordinary"),
    ("G1.Padic.v23_child_num", "PadicValuationEmitter", "And", "ordinary"),
    ("G1.Padic.v23_child_den", "PadicValuationEmitter", "And", "ordinary"),
    ("G1.Padic.v23_tree_denominator", "PadicValuationEmitter", "And", "ordinary"),
    ("G1.PolyaZeros.polya_zeros_cauchy", "PolyaZerosEmitter", "LE.le", "ordinary"),
    ("G1.PolyaZeros.polya_zeros_face_tie", "PolyaZerosEmitter", "LE.le", "ordinary"),
    ("G1.PolyaZeros.polya_zeros_cpr_near_tie", "PolyaZerosEmitter", "LE.le", "ordinary"),
    ("G1.Putinar.putinar_x2y_plus_y", "ConstrainedSOSEmitter", "LE.le", "ordinary"),
    ("G1.Putinar.putinar_x_plus_y", "ConstrainedSOSEmitter", "LE.le", "ordinary"),
    ("G1.RationalIdentity.rational_identity_g1v1", "RationalIdentityEmitter", "Eq", "ordinary"),
    ("G1.RationalIdentity.rational_identity_g2_product", "RationalIdentityEmitter", "Eq", "ordinary"),
    ("G1.RationalSOS.rational_sos_motzkin", "RationalSOSEmitter", "LE.le", "ordinary"),
    ("G1.RealNSS.real_nss_x_zero", "RealNullstellensatzEmitter", "Eq", "ordinary"),
    ("G1.RealNSS.real_nss_y_zero", "RealNullstellensatzEmitter", "Eq", "ordinary"),
    ("G1.RealNSS.real_nss_found_x_zero", "RealNullstellensatzEmitter", "Eq", "ordinary"),
    ("G1.RealNSS.real_nss_found_mult2", "RealNullstellensatzEmitter", "Eq", "ordinary"),
    ("G1.SOSRef.sos_ref_x2_plus_1", "SOSRefutationEmitter", "False", "refutation(False-form)"),
    ("G1.SOSRef.sos_ref_x_nonneg_and_x_plus_1", "SOSRefutationEmitter", "False", "refutation(False-form)"),
    ("G1.SturmPositive.sturm_x2_plus_1", "SturmPositiveEmitter", "LT.lt", "ordinary"),
    ("G1.SturmPositive.sturm_x2_minus_3x_plus_3", "SturmPositiveEmitter", "LT.lt", "ordinary"),
    ("G1.SturmPositive.sturm_shifted_parabola", "SturmPositiveEmitter", "LT.lt", "ordinary"),
    ("G1.WZ.Telperion.wz_row_invariant", "WZEmitter", "Eq", "ordinary"),
    ("G1.WZ.binom_2n_wz", "WZEmitter", "Eq", "ordinary"),
)


def _registered_rows():
    rows = [(t, e, h) for t, e, h, _ in CORPUS_SHAPES]
    rows += [(n, None, reg.R[n][1]) for n in reg.R]
    rows += [(n, None, z3.REG[n]["today"]["HEAD"]) for n in z3.REG]
    return rows


def test_g2_covers_every_registered_row():
    assert len(CORPUS_SHAPES) == 35 and len(_registered_rows()) == 35 + 18 + 16          # K3-9: + t_false_real


@pytest.mark.parametrize("thm,emitter,head", _registered_rows())
def test_g2_full_columns_and_decide_shape_route_alike(thm, emitter, head):
    shape = vb.decide_shape(head, emitter, thm)
    assert not shape.startswith("DISCREPANCY"), shape
    s3 = vp.S3Columns(F="-", V3="PROBE_ONLY", V4="PROBE_ONLY", V1elab="N/A", V6="-", HEAD=head, PREMISES=0)
    assert T._refutation(s3) is shape.startswith("refutation(False-form)")


@pytest.mark.parametrize("thm,emitter,head,shape", CORPUS_SHAPES)
def test_g2_corpus_shapes_as_s3b_printed_them(thm, emitter, head, shape):
    assert vb.decide_shape(head, emitter, thm) == shape


# ---------------------------------------------------------------- K3-3c: kind 4, an empty domain (bb k-1..k-6)
_KIND4 = "VACUOUS | a binder's type is empty by itself: V5=VACUOUS[elab] | UNCONDITIONAL"
_NOTE1 = ("note: binder 3 of 4 is empty only under the statement's own hypothesis (an instance from binder 2); not "
          "marked vacuous by that binder")


def test_kind_4_fires_on_v5full_vacuous_elab():
    assert vb.label_v3(_in(full=_full(v5="VACUOUS[elab]"))) == _KIND4


def test_kind_4_never_fires_on_vacuous_text():
    """c-Q4-2: the row's V5 VACUOUS[text] (and a V5FULL of VACUOUS[text]) never fires it."""
    assert not vb.label_v3(_in(row=_row(V5="VACUOUS[text]"))).startswith("VACUOUS")
    assert not vb.label_v3(_in(full=_full(v5="VACUOUS[text]"))).startswith("VACUOUS")


def test_kind_4_never_fires_by_hypothesis():
    got = vb.label_v3(_in(full=_full(v5="EMPTY_BY_HYPOTHESIS[elab](binder 3 of 4)", note=_NOTE1)))
    assert got.startswith("kernel-checked; open: V5=EMPTY_BY_HYPOTHESIS[elab](binder 3 of 4) |")
    assert got.endswith(" | " + _NOTE1)


def test_kind_4_with_the_note_on_a_mixed_row():
    assert vb.label_v3(_in(full=_full(v5="VACUOUS[elab]", note=_NOTE1))) == f"{_KIND4} | {_NOTE1}"


def test_the_row_v5_does_not_gate_v3():
    """V5 under v3 is V5FULL: the row's S3 V5 (names, or VACUOUS[elab] by hypothesis) is not read."""
    assert vb.label_v3(_in(row=_row(V5="VACUOUS[elab]"), full=_full(v5="PASS[elab]"))).startswith("verified")


@pytest.mark.parametrize("shape,head", [("refutation(False-form)[elab only]", "False"),
                                        ("refutation(Not-form)[elab only]", "Not")])
def test_kind_4_comes_before_the_refutation_route(shape, head):
    """k-4: an empty domain on a refutation shape (e.g. (i : Fin 0) → False) reads VACUOUS (bb n-e)."""
    r = _row(shape=shape, V3="OPEN(no kernel record)", V3p="PROBE_ONLY", V4="N/A(refutation)")
    full = _full("N/A(refutation)" if head == "False" else "PROBE_ONLY", v5="VACUOUS[elab]")
    assert vb.label_v3(_in(row=r, full=full, head=head)) == _KIND4


def test_the_refutation_route_passes_v5full():
    """k-4: _label_refutation reads the row's V5, so route 5 hands it V5FULL."""
    r = _row(shape="refutation(False-form)[elab only]", V3="OPEN(no kernel record)", V3p="PROBE_ONLY",
             V4="N/A(refutation)", V5="PASS[elab]")
    got = vb.label_v3(_in(row=r, full=_full("N/A(refutation)", v5="UNCHECKED[elab](binder 1 of 1)"), head="False"))
    assert got.startswith("kernel-checked; open: V5=UNCHECKED[elab](binder 1 of 1), V3=OPEN(no kernel record)")


def test_a_failed_tie_is_outcome_1():
    """k-6: a failed V5 tie makes every full column ERROR, so label v3 gives ERROR."""
    s3 = vacuity_sections.columns(["PREMISES 2", "FALSE FAILED x", "NEGATION SUCCESS", "ELAB PASS", "TRIV NONE",
                                   "HEAD OK Eq", "V8 PASS", "V5 DONE empty=i unknown= skipped="], False)
    full = T.full_columns(T.TeleResult("COUNTS", 2, 0, 0, 2, "FAILED", "NONE", "DONE self= hyp= unknown= skipped="),
                          s3)
    got = vb.label_v3(_in(full=full, examined="N/A(no hypotheses)", head="Eq"))
    assert got.startswith("ERROR | ERROR(") and "S3 V5" in got


# ---------------------------------------------------------------- K3-5 p-1: V4 ERROR under author R2
_R2_V2 = "NOT_APPLICABLE(statement rendered by R2 from the input; the certificate cannot change it)"


@pytest.mark.parametrize("v4", ["ERROR", "ERROR(witnessed replay: F a vs b)"])
def test_v4_error_under_author_r2_is_outcome_1(v4):
    got = vb.label_v3(_in(row=_row(V2=_R2_V2, V4=v4), author="R2"))
    assert got == f"ERROR | V4={v4} | UNCONDITIONAL"


def test_a_bare_v4_error_without_author_stays_open():
    """p-1: a file-based row keeps v2's open column for a bare V4 ERROR."""
    assert vb.label_v3(_in(row=_row(V4="ERROR"))).startswith("kernel-checked; open: V4=ERROR |")
