"""Vacuity S3b (run sheet VACUITY_S3B_SHEET v0.3 §2): HEAD and PREMISES into the battery, V8[elab], V5[elab], and the
zoo v2's registered labels reproduced byte for byte. Python only, over synthetic callback lines; no Lean.

The registered values and labels_v4.txt are in tests/s3b_registry.py (verbatim copies, the labels md5-pinned). The
lean-marked zoo v2 tests are in tests/test_vacuity_probes.py (B3 runs that file only, with -k zoo).
"""
from __future__ import annotations

import ast
import hashlib
import sys
from pathlib import Path

import pytest

from telperion import vacuity_probes as vp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import s3b_registry as reg  # noqa: E402

# The registration files live outside the repository; the no-lake guard (conftest) points HOME into a sandbox, so the
# real home is taken from the loaded conftest. Absent files skip their cross-check (the embedded copies still bind).
_HOME = Path(getattr(sys.modules.get("conftest"), "REAL_HOME", "") or Path.home())
S3B = _HOME / "rh-team" / "ext" / "telperion_plan" / "s3" / "s3b"
F_OK = reg.F_OK


def lines(head="HEAD OK Eq", premises="PREMISES 1", v8="V8 PASS", v5="V5 DONE empty= unknown= skipped=", **kw):
    base = [premises, "FALSE FAILED linarith failed", kw.get("neg", "NEGATION SUCCESS"), *kw.get("witness", ()),
            kw.get("fplus"), "ELAB PASS", "TRIV NONE", head, v8, v5]
    return [ln for ln in base if ln is not None]


def cols(ls, witness=False):
    return vp.columns(ls, witness)


def row_label(c, text="theorem t (x : ℕ) : x = x + 0 := rfl\n", name="t", **kw):
    kw.setdefault("V2", "NOT_APPLICABLE(no certificate)")
    kw.setdefault("V9", "UNCONDITIONAL")
    return vp.s3_label(vp.battery_row(name, c, text, **kw), c)


# ---------------------------------------------------------------- §2a HEAD and PREMISES

@pytest.mark.parametrize("ln,head", [("HEAD OK Eq", "Eq"), ("HEAD OK LE.le", "LE.le"), ("HEAD OK Not", "Not"),
                                     ("HEAD OK False", "False"), ("HEAD OK True", "True"),
                                     ("HEAD OK (non-constant:fvar)", "(non-constant:fvar)"),
                                     ("HEAD OK (non-constant:lam)", "(non-constant:lam)"),
                                     ("HEAD OK (non-constant:other)", "(non-constant:other)")])
def test_head_is_read_from_its_line(ln, head):
    c = cols(lines(head=ln))
    assert c.HEAD == head and c.discrepancy is None


@pytest.mark.parametrize("head,shape", [("Eq", "ordinary"), ("Not", "refutation(Not-form)[elab only]"),
                                        ("False", "refutation(False-form)[elab only]"), ("True", "ordinary"),
                                        ("(non-constant:fvar)", "ordinary"), ("(non-constant:lam)", "ordinary"),
                                        ("(non-constant:other)", "ordinary")])
def test_head_feeds_decide_shape(head, shape):
    c = cols(lines(head=f"HEAD OK {head}"))
    assert vp.battery_row("t", c, "theorem t : True := trivial\n", V2="NOT_APPLICABLE(no certificate)",
                          V9="UNCONDITIONAL").shape == shape


def test_head_with_an_emitter_is_cross_checked_with_the_registry():
    c = cols(lines(head="HEAD OK Eq"))
    row = vp.battery_row("inf_3", c, "theorem inf_3 : True := trivial\n", emitter="InfeasibilityEmitter",
                         V2="PASS[gateB]", V9="UNCONDITIONAL")
    assert row.shape.startswith("DISCREPANCY(")                     # registered False-form, elaborated head Eq
    assert vp.s3_label(row, c).startswith("kernel-checked; open: shape=DISCREPANCY(")


@pytest.mark.parametrize("st", ["FAILED boom", "TIMEOUT t", "RUNTIME r"])
def test_head_not_read_blocks_on_shape(st):
    c = cols(lines(head=f"HEAD {st}"))
    assert c.HEAD == f"UNREAD({st.split()[0]})"
    row = vp.battery_row("t", c, "theorem t (x : ℕ) : x = x + 0 := rfl\n", V2="NOT_APPLICABLE(no certificate)",
                         V9="UNCONDITIONAL")
    assert row.shape.startswith("DISCREPANCY(HEAD not read")       # fail closed: never silently `ordinary`
    assert vp.s3_label(row, c).startswith("kernel-checked; open: shape=DISCREPANCY(HEAD not read")


def test_premises_is_the_probes_count():
    assert cols(lines(premises="PREMISES 3")).PREMISES == 3
    assert cols(lines(premises="PREMISES 0")).PREMISES == 0


@pytest.mark.parametrize("case", ["no HEAD", "two HEAD", "HEAD MAYBE", "no PREMISES", "two PREMISES", "no V8",
                                  "two V8", "V8 MAYBE", "no V5", "two V5", "V5 DONE malformed"])
def test_new_lines_protocol_errors_make_every_lean_column_error(case):
    ls = {
        "no HEAD": lines(head=None), "two HEAD": lines() + ["HEAD OK Eq"], "HEAD MAYBE": lines(head="HEAD MAYBE x"),
        "no PREMISES": lines(premises=None), "two PREMISES": lines() + ["PREMISES 2"],
        "no V8": lines(v8=None), "two V8": lines() + ["V8 PASS"], "V8 MAYBE": lines(v8="V8 MAYBE"),
        "no V5": lines(v5=None), "two V5": lines() + ["V5 DONE empty= unknown= skipped="],
        "V5 DONE malformed": lines(v5="V5 DONE everything is fine"),
    }[case]
    c = cols(ls)
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6, c.HEAD, c.V5elab, c.V8elab) == ("ERROR",) * 8, case
    assert c.PREMISES is None and c.detail


def test_all_error_rows_carry_error_in_the_new_columns():
    c = cols(["NOTTHEOREM def"])
    assert (c.HEAD, c.V5elab, c.V8elab) == ("ERROR",) * 3 and c.PREMISES is None and c.verdict == "ERROR"


# ---------------------------------------------------------------- §2b V8[elab]

@pytest.mark.parametrize("ln,want", [("V8 PASS", "PASS[elab]"),
                                     ("V8 VACUOUS expanded statement is True", "VACUOUS[elab]"),
                                     ("V8 VACUOUS conclusion is True", "VACUOUS[elab]"),
                                     ("V8 VACUOUS expanded statement is False (the proof uses sorryAx)", "VACUOUS[elab]"),
                                     ("V8 INCONSISTENT expanded statement is False", "INCONSISTENT(proved False)"),
                                     ("V8 FAILED boom", "UNCHECKED[elab]"), ("V8 TIMEOUT t", "UNCHECKED[elab]"),
                                     ("V8 RUNTIME r", "UNCHECKED[elab]")])
def test_v8_elab_values(ln, want):
    c = cols(lines(v8=ln))
    assert c.V8elab == want and c.discrepancy is None


def test_v8_inconsistent_is_top_severity_and_never_vacuous():
    c = cols(lines(v8="V8 INCONSISTENT expanded statement is False"))
    assert "VACUOUS" not in c.V8elab
    assert any(a.startswith("INCONSISTENT(proved False)") and "bb and the user" in a for a in c.alerts)
    assert row_label(c).startswith("kernel-checked; open: V8=INCONSISTENT(proved False)")


def test_v8_elab_replaces_text_in_the_label_and_text_prints_beside():
    c = cols(lines(v8="V8 PASS", witness=["WITNESS NOANTECEDENT"]), witness=True)
    text = "theorem t (x : ℕ) : x = x + 0 := rfl\n"
    row = vp.battery_row("t", c, text, V2="NOT_APPLICABLE(no certificate)", V9="UNCONDITIONAL")
    assert row.V8 == "PASS[elab]"                                    # V8[text] alone would be UNCHECKED[text]
    head, lab = vp.report_lines("t", c, text, V2="NOT_APPLICABLE(no certificate)", V9="UNCONDITIONAL")
    assert "| V8[text] UNCHECKED[text] |" in head and lab.startswith("   LABEL: verified, non-vacuous")


def test_v8_text_vacuous_elab_pass_is_a_blocking_discrepancy():
    text = "def StubQ : Prop := True\ntheorem t_q : StubQ := trivial\n"     # V8[text] VACUOUS[text]
    c = cols(lines(v8="V8 PASS", witness=["WITNESS NOANTECEDENT"]), witness=True)
    v8 = vp.combine_v8(text_value="VACUOUS[text]", elab="PASS[elab]")
    assert v8 == "DISCREPANCY(V8[text]=VACUOUS[text], V8[elab]=PASS[elab])"
    row = vp.battery_row("t_q", c, text, V2="NOT_APPLICABLE(no certificate)", V9="UNCONDITIONAL")
    assert row.V8 == v8
    assert vp.s3_label(row, c).startswith("kernel-checked; open: V8=DISCREPANCY(V8[text]=VACUOUS[text]")


@pytest.mark.parametrize("text_value,elab,want", [
    ("UNCHECKED[text]", "PASS[elab]", "PASS[elab]"), ("VACUOUS[text]", "VACUOUS[elab]", "VACUOUS[elab]"),
    ("UNCHECKED[text]", "VACUOUS[elab]", "VACUOUS[elab]"), ("UNCHECKED[text]", "UNCHECKED[elab]", "UNCHECKED[elab]"),
    ("VACUOUS[text]", "INCONSISTENT(proved False)", "INCONSISTENT(proved False)"),
    ("UNCHECKED[text]", "", "UNCHECKED[text]")])
def test_v8_combine(text_value, elab, want):
    assert vp.combine_v8(text_value=text_value, elab=elab) == want


# ---------------------------------------------------------------- §2c V5[elab]

@pytest.mark.parametrize("ln,want", [
    ("V5 DONE empty= unknown= skipped=", "PASS[elab]"),
    ("V5 DONE empty= unknown= skipped=α;inst", "PASS[elab]"),
    ("V5 DONE empty=i unknown= skipped=", "VACUOUS[elab]"),
    ("V5 DONE empty=i unknown=j skipped=", "VACUOUS[elab]"),
    ("V5 DONE empty= unknown=i skipped=", "UNCHECKED[elab](i)"),
    ("V5 DONE empty= unknown=i;j skipped=α", "UNCHECKED[elab](i, j)"),
    ("V5 FAILED boom", "UNCHECKED[elab](V5 check did not finish: FAILED)"),
    ("V5 TIMEOUT t", "UNCHECKED[elab](V5 check did not finish: TIMEOUT)"),
    ("V5 RUNTIME r", "UNCHECKED[elab](V5 check did not finish: RUNTIME)"),
])
def test_v5_elab_values(ln, want):
    c = cols(lines(v5=ln))
    assert c.V5elab == want and c.discrepancy is None


def test_v5_budget_or_error_is_never_pass():
    for ln in ("V5 FAILED synthInstance failed", "V5 TIMEOUT t", "V5 RUNTIME r", "V5 DONE empty= unknown=x skipped="):
        assert not cols(lines(v5=ln)).V5elab.startswith("PASS"), ln


def test_v5_skipped_binders_are_listed():
    c = cols(lines(v5="V5 DONE empty= unknown= skipped=α;inst"))
    assert any(n == "V5[elab] skipped (instance or Sort binders): α, inst" for n in c.notes), c.notes


def test_v5_elab_replaces_text_and_unchecked_blocks():
    c = cols(lines(v5="V5 DONE empty= unknown=i skipped=", witness=["WITNESS NOANTECEDENT"]), witness=True)
    lab = row_label(c)
    assert lab.startswith("kernel-checked; open: V5=UNCHECKED[elab](i)"), lab


# ---------------------------------------------------------------- the rendered callback

def test_render_has_the_s3b_sections_once():
    src = vp.render_callback("Foo.t", None)
    for kind in ("HEAD", "V8", "V5"):
        assert src.count(f'TelperionProbe.budget "{kind}" "FAILED" do') == 1, kind
    assert src.count("TelperionS3.headOf body") == 1
    assert 'synthInstance? (← mkAppM ``IsEmpty #[t])' in src and 'synthInstance? (← mkAppM ``Nonempty #[t])' in src
    assert "isInstImplicit" in src and "isSort" in src
    assert '"HEAD", "V8", "V5"' in src                                 # their runtime exceptions print RUNTIME
    head = src[src.index('TelperionProbe.budget "HEAD"'):src.index('TelperionProbe.budget "V8"')]
    assert "forallTelescope ty" in head and "whnf" not in head and "Reducing" not in head   # non-reducing, full
    assert src.count('(["Foo", "t"] : List String).foldl Lean.Name.mkStr Lean.Name.anonymous') == 1


# ---------------------------------------------------------------- §4 the zoo v2, byte for byte

def _cols_of(name):
    lean, head, prem, F, V3, V4, V1e, V6, verdict, V5e, V8e = reg.R[name]
    return lean, vp.S3Columns(F=F, V3=V3, V4=V4, V1elab=V1e, V6=V6, verdict=verdict, HEAD=head, PREMISES=prem,
                              V5elab=V5e, V8elab=V8e)


def _report(name, c=None):
    lean, c0 = _cols_of(name)
    return vp.report_lines(name, c or c0, lean + "\n", V2="NOT_APPLICABLE(no certificate)", V9="UNCONDITIONAL")


def test_labels_v4_copy_is_the_registered_file():
    assert hashlib.md5(reg.LABELS_V4_TEXT.encode("utf-8")).hexdigest() == reg.LABELS_V4_MD5
    f = S3B / "labels_v4.txt"
    if not f.is_file():
        pytest.skip("s3/s3b/labels_v4.txt not present")
    assert f.read_bytes() == reg.LABELS_V4_TEXT.encode("utf-8")


def test_registered_values_copy_is_the_registration_script():
    f = S3B / "register_labels_v4.py"
    if not f.is_file():
        pytest.skip("s3/s3b/register_labels_v4.py not present")
    assert hashlib.md5(f.read_bytes()).hexdigest() == "ad7865acf08144efedab22961aba692f"
    tree = ast.parse(f.read_text(encoding="utf-8"))
    head = []
    for node in tree.body:                      # its module-level statements up to the label loop (no printing)
        if isinstance(node, ast.For):
            break
        head.append(node)
    ns: dict = {}
    exec(compile(ast.Module(head, []), str(f), "exec"), ns)
    assert ns["R"] == reg.R and ns["V3P"] == reg.V3P


def test_every_registered_label_line_byte_for_byte():
    out = []
    for name in reg.R:
        head, lab = _report(name)
        out += [head + "\n", lab + "\n"]
    assert "".join(out).encode("utf-8") == reg.LABELS_V4_TEXT.encode("utf-8")
    for got, want in zip(out, reg.LABELS_V4):                        # a per-line diff when the whole differs
        assert got == want


def test_t_gen_and_t_alone_reach_the_full_label():
    assert _report("t_gen")[1].startswith("   LABEL: verified, non-vacuous | UNCONDITIONAL")
    assert _report("t_alone")[1].startswith("   LABEL: verified, non-vacuous | UNCONDITIONAL")


@pytest.mark.parametrize("name,i", [(n, i) for n, alts in reg.OTHER_BRANCH.items() for i in range(len(alts))])
def test_either_or_other_branches_keep_their_pass_condition(name, i):
    over, must, exact = reg.OTHER_BRANCH[name][i]
    lean, c = _cols_of(name)
    for k, v in over.items():
        setattr(c, k, v)
    _, lab = _report(name, c)
    opened = lab[len("   LABEL: kernel-checked; open: "):].split(" | ")[0]
    assert lab.startswith("   LABEL: kernel-checked; open: ") and must in opened.split(", "), (lab, must)
    if exact is not None:
        assert lab == "   LABEL: " + exact, lab


def test_N6_t_false_form_second_branch_line_exactly():
    """bb N-6 (sheet v0.4 §4): F = NOT_REFUTED[plausible, seed=271828], every other value as registered, through the
    same derive_* path."""
    lean, c = _cols_of("t_false_form")
    c.F = F_OK
    _, second = _report("t_false_form", c)
    assert second == ("   LABEL: kernel-checked; open: V3=OPEN(no kernel record) | UNCONDITIONAL | "
                      "shape=refutation(False-form)[elab only] | V3[probe]=VACUOUS | V1[elab]=N/A")
    _, first = _report("t_false_form")
    assert second == first.replace(f"F={reg.GAVE}, ", "")


def test_refutation_rows_go_through_derive():
    """bb ruling 2da1831b R-1, R-2: on the two refutation rows V3 is OPEN(no kernel record) (no K3 record), the false
    probe's result is V3[probe], V4 is N/A(refutation), and t_notform's V3[premises] is N/A(no premises) (PREMISES 0)."""
    for name, probe_v3 in (("t_notform", "PROBE_ONLY"), ("t_false_form", "VACUOUS")):
        lean, c = _cols_of(name)
        row = vp.battery_row(name, c, lean + "\n", V2="NOT_APPLICABLE(no certificate)", V9="UNCONDITIONAL")
        assert (row.V3, row.V3p, row.V4) == ("OPEN(no kernel record)", probe_v3, "N/A(refutation)"), name
    lean, c = _cols_of("t_notform")
    assert vp.battery_row("t_notform", c, lean + "\n").V3prem == "N/A(no premises)"
    from telperion.vacuity_battery import K3Record
    row = vp.battery_row("t_notform", c, lean + "\n", artifact_hash="h1", records=[K3Record("t_notform", "h1", "lean4checker", 0)])
    assert row.V3 == "REFUTATION(kernel-checked)" and row.K3 == "lean4checker exit 0 @ h1"


def test_t_def_all_error_including_the_new_columns():
    c = vp.columns(["NOTTHEOREM def"], False)
    assert (c.F, c.V3, c.V4, c.V1elab, c.V6, c.HEAD, c.V5elab, c.V8elab) == ("ERROR",) * 8
    lab = vp.s3_label(vp.battery_row("t_def", c, "def t_def : ℕ := 3\n", V2="NOT_APPLICABLE(no certificate)",
                                     V9="UNCONDITIONAL"), c)
    assert lab.startswith("kernel-checked; open:")


def test_zoo_table_in_code_has_the_19_rows():
    names = [z.name for z in vp.ZOO]
    assert len(names) == 19 and set(names) == set(reg.R) | {"t_def"}
    by = {z.name: z for z in vp.ZOO}
    for name, (lean, *_rest) in reg.R.items():
        assert by[name].lean == lean, name
        assert by[name].witness == reg.WITNESS.get(name), name
    assert [z.name for z in vp.ZOO if z.allow_sorry] == ["t_false"]
