"""K-0a (sheet K0A_SHEET v0.2, user decision D-1): Door A says what it did. `telperion prove` emits Lean and never
compiles it, so it reports CERTIFICATE_EMITTED, never "kernel-checked". What Door A DOES is unchanged: the same
stdout, the same exit codes, the same ProofResult and v1 wire keys.

T-1 stdout byte-identical against a golden made at ce2402e9 BEFORE any change (tests/fixtures/k0a_prove_golden.json).
T-2 the stderr status line. T-3 --json v1 keys, the new keys and the wire-doc sentence. T-4 exit codes.
T-5 trust.claims. T-6 the docs-claim test over the edited surfaces. (T-7, the planted failures, is in the report.)
"""
from __future__ import annotations

import ast
import json
import re
import sys
from pathlib import Path

import pytest

from telperion import tactic
from telperion.cli import main
from telperion.prove import ProofResult

ROOT = Path(__file__).resolve().parents[1]
GOLDEN = json.loads((ROOT / "tests" / "fixtures" / "k0a_prove_golden.json").read_text(encoding="utf-8"))
GOALS = GOLDEN["goals"]
IDS = [g["id"] for g in GOALS]
LINE = ("telperion: CERTIFICATE_EMITTED via {} - Lean text emitted, NOT kernel-checked "
        "(compile it with Lean to check it)")
V1_KEYS = ("proved", "verdict", "aux_lemma", "emitter", "over_all_reals", "counterexample", "hints", "detail")


def run(capsys, argv):
    rc = main(argv)
    out, err = capsys.readouterr()
    return rc, out, err


def prove_argv(g, *extra):
    return ["prove", g["expression"], "--symbols", g["symbols"], *extra]


# ---------------------------------------------------------------- T-1 stdout byte-identical

def test_golden_was_made_at_ce2402e9():
    assert GOLDEN["generated_at_commit"] == "ce2402e9ded59414a2ae73fe039909c1a51f3544"
    assert len(GOALS) == 7 and {g["prove"]["verdict"] for g in GOALS} == {"PROVED", "FALSE", "NOT_POLYA_IN_THIS_FORM"}


@pytest.mark.parametrize("g", GOALS, ids=IDS)
def test_T1_stdout_byte_identical(capsys, g):
    _, out, _ = run(capsys, prove_argv(g))
    assert out.encode("utf-8") == g["cli_stdout"].encode("utf-8")


@pytest.mark.parametrize("g", GOALS, ids=IDS)
def test_T1_prove_goal_result_unchanged(g):
    import sympy as sp

    from telperion.parsing import safe_parse_expr
    from telperion.prove import prove_goal
    syms = tuple(sp.Symbol(s.strip(), nonnegative=True) for s in g["symbols"].split(","))
    r = prove_goal(safe_parse_expr(g["expression"], syms), syms, name="Goal", namespace=None, trials=400)
    want = g["prove"]
    assert (r.proved, r.verdict, r.lean, r.emitter, r.detail, list(r.hints)) == \
        (want["proved"], want["verdict"], want["lean"], want["emitter"], want["detail"], want["hints"])
    cx = None if r.counterexample is None else {k: str(v) for k, v in r.counterexample.items()}
    assert cx == want["counterexample"]


# ---------------------------------------------------------------- T-2 the stderr status line

@pytest.mark.parametrize("g", GOALS, ids=IDS)
def test_T2_status_line_on_success_only(capsys, g):
    _, out, err = run(capsys, prove_argv(g))
    lines = err.splitlines()
    if g["prove"]["proved"]:
        want = LINE.format(g["prove"]["emitter"])
        assert lines.count(want) == 1, err
        assert want.isascii()
        assert "CERTIFICATE_EMITTED" not in out
    else:
        assert not any("CERTIFICATE_EMITTED" in ln for ln in lines), err
        assert g["cli_stderr_render"] in err                      # the refusal render, unchanged


def test_T2_status_line_text_exactly():
    from telperion.trust.claims import Status, status_line
    assert status_line(Status.CERTIFICATE_EMITTED, emitter="DirectPolyaEmitter") == (
        "telperion: CERTIFICATE_EMITTED via DirectPolyaEmitter - Lean text emitted, NOT kernel-checked "
        "(compile it with Lean to check it)")


# ---------------------------------------------------------------- T-3 --json

@pytest.mark.parametrize("g", GOALS, ids=IDS)
def test_T3_json_v1_keys_and_new_keys(capsys, g):
    _, out, err = run(capsys, prove_argv(g, "--json"))
    resp = json.loads(out)
    gold = g["discharge_v1"]
    for k in V1_KEYS:
        assert resp[k] == gold[k], k                              # verdict "PROVED" included
    proved = gold["proved"]
    assert resp["certificate_emitted"] is proved
    assert resp["kernel_checked"] is False
    assert resp["kernel_stage"] == "not_run"
    assert resp["label"] == ("CERTIFICATE_EMITTED" if proved else gold["verdict"])
    assert set(resp) == set(V1_KEYS) | {"certificate_emitted", "kernel_checked", "kernel_stage", "label",
                                        "refusals", "gate_errors"}          # K-0b C9 added the last two
    assert resp["gate_errors"] == []
    assert json.loads(json.dumps(resp)) == resp
    assert "CERTIFICATE_EMITTED via" not in err                    # the stderr line is for the text form only


def test_T3_discharge_json_round_trip_carries_the_new_keys():
    resp = json.loads(tactic.discharge_json(json.dumps({"target": "1 + u", "symbols": "u", "aux_name": "a"})))
    assert (resp["proved"], resp["verdict"], resp["certificate_emitted"], resp["kernel_checked"],
            resp["kernel_stage"], resp["label"]) == (True, "PROVED", True, False, "not_run", "CERTIFICATE_EMITTED")


WIRE_SENTENCE = ('`proved: true` and `verdict: "PROVED"` both mean that a certificate was emitted as Lean, not that '
                 'the Lean kernel has checked it.')


def test_T3_wire_doc_sentence_is_pinned():
    assert " ".join(tactic.__doc__.split()).count(WIRE_SENTENCE) == 1


# ---------------------------------------------------------------- T-4 exit codes

@pytest.mark.parametrize("g", GOALS, ids=IDS)
def test_T4_exit_codes_unchanged(capsys, g):
    assert run(capsys, prove_argv(g))[0] == g["exit_code"]
    assert run(capsys, prove_argv(g, "--json"))[0] == g["exit_code"]


def test_T4_certifiable_exits_4(capsys, monkeypatch):
    import telperion.prove as prove
    cert = ProofResult(proved=False, verdict="CERTIFIABLE", detail="no wired emitter closed it")
    monkeypatch.setattr(prove, "prove_goal", lambda *a, **k: cert)
    monkeypatch.setattr(tactic, "prove_goal", lambda *a, **k: cert)        # tactic binds it at import
    rc, out, err = run(capsys, ["prove", "1 + u"])
    assert rc == 4 and out == "" and "CERTIFICATE_EMITTED" not in err
    rc, out, _ = run(capsys, ["prove", "1 + u", "--json"])
    resp = json.loads(out)
    assert rc == 4 and resp["label"] == "CERTIFIABLE" and resp["certificate_emitted"] is False


# ---------------------------------------------------------------- T-5 trust.claims

def test_T5_claims_has_exactly_one_status_in_k0a():
    from telperion.trust.claims import SENTENCE, Status
    assert list(Status)[:2] == [Status.CERTIFICATE_EMITTED, Status.GATE_ERROR]   # K-0b C9 added GATE_ERROR
    assert len(Status) == 12                   # K-2 K2-1 added the six --kernel statuses (tests/test_k2_claims.py);
    #                                            K3-5 added VACUOUS and VACUITY_OPEN (tests/test_k3_kernel_vacuity.py);
    #                                            R2-1a a-1 added CONDITIONAL and STATEMENT_UNSIGNED, which no door
    #                                            prints yet, so they have no sentence form (F-3)
    assert Status.CERTIFICATE_EMITTED.value == "CERTIFICATE_EMITTED"
    assert set(SENTENCE) == set(Status) - {Status.CONDITIONAL, Status.STATEMENT_UNSIGNED}
    s = SENTENCE[Status.CERTIFICATE_EMITTED]
    assert "NOT kernel-checked" in s and s.isascii()


def test_T5_trust_is_stdlib_only():
    for f in (ROOT / "src" / "telperion" / "trust").glob("*.py"):
        for node in ast.walk(ast.parse(f.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Import):
                mods = [a.name for a in node.names]
            elif isinstance(node, ast.ImportFrom):
                mods = [] if node.level else [node.module or ""]
            else:
                continue
            for m in mods:
                assert m.split(".")[0] in sys.stdlib_module_names or m == "__future__", (f.name, m)


# ---------------------------------------------------------------- T-6 the docs-claim test (scoped)

# bb review b3d59845 N-1: "sound by construction" claims the same thing for a lemma nobody has built yet.
# B-4 (bb's ruling on R2B5-H1, section 1; review of the B-4 note, Q-3): the three kernel words below join, and the
# files of the RH-program families that B-4 edits join the surfaces.
CLAIM = re.compile(r"kernel-check(?:ed|able)|sound by construction|kernel[- ]?(?:verified|verifiable|valid)",
                   re.IGNORECASE)
SURFACES = ("README.md", "docs/METHODOLOGY.md", "src/telperion/__init__.py", "src/telperion/cli.py",
            "pyproject.toml", "src/telperion/prove.py", "src/telperion/tactic.py", "src/telperion/mcp_server.py",
            *(f"src/telperion/{m}.py" for m in (
                "emit_box_localization", "driver_empty_band", "emit_winding_count", "arb_enclosure",
                "emit_xi_line_zeros", "emit_turing_band", "emit_lehmer_pair", "emit_grid_modulus_nonvanishing",
                "emit_full_argument_principle", "emit_box_residue_sum", "emit_argument_principle",
                "emit_rect_argument_principle", "emit_rect_winding", "emit_slit_loop_winding_zero",
                "emitter_sensitivity", "provenance", "arb_dh", "arb_fakes",
                # B-4b (bb's ruling on R2B5-H1 part 2, section 2; review of the B-4b note, Q-5): its 15 family files
                "emit_zero_free_region", "emit_zero_free_cosine", "emit_mt_cosine", "mt_optimize",
                "emit_li_positivity", "emit_weil_form_enclosure", "emit_window_form_floor", "emit_rayleigh_gram",
                "emit_psd_form", "emit_lfunction_product", "emit_zero_sum_majorant", "emit_robin_growth",
                "emit_baez_duarte", "emit_bagchi_recurrence", "emit_bragg_floor")))
# (file, text the line must contain, reason with its evidence). Each entry must match exactly one line.
ALLOWED = (
    ("README.md", "3. **Kernel-checked Lean 4.** Only a family that certified",
     "the build sentence: it goes on to say the kernel re-proves every theorem when you run `lake build` (sheet C-4)"),
    ("src/telperion/cli.py", "0 = certificate emitted (not kernel-checked)",
     "a negation: cmd_prove's exit-code doc says the check did NOT happen (sheet C-4)"),
    ("src/telperion/emit_rayleigh_gram.py", "input, NOT kernel-checked.",
     "a negation: the emitted comment says the Gram semantics are not checked (B-4b note v0.1 1.3)"),
    ("README.md", "A green run means these 17 goals and the constant goal `0 ≤ 1/2` were kernel-checked at that "
                  "commit",
     "C-7's CI paragraph: the emitter-kernel workflow runs the Lean kernel on these 17 goals and the constant goal "
     "0 ≤ 1/2 in that run, and the sentence limits the claim to them (bb's c7-3; row 90, bb R-623)"),
)
# R2-1a a-1 (v0.2 2.9.2): prove_kernel's docstring now points at `proved` and `verdict` ("the result is an
# unconditional answer only when proved is true"), so its "kernel-checked only when kernel_checked is true" entry
# is gone (its K4_SHEET v0.4 4 words moved with the user's U-4).


def _occurrences():
    for rel in SURFACES:
        for i, line in enumerate((ROOT / rel).read_text(encoding="utf-8").splitlines(), 1):
            if CLAIM.search(line):
                yield rel, i, line


def test_T6_claim_words_only_in_allowed_contexts():
    hits = list(_occurrences())
    stray = [(rel, i, line.strip()[:120]) for rel, i, line in hits
             if not any(rel == f and s in line for f, s, _ in ALLOWED)]
    assert stray == [], stray
    for f, s, _reason in ALLOWED:                                   # no stale entry, none matching twice
        assert sum(1 for rel, _i, line in hits if rel == f and s in line) == 1, (f, s)
