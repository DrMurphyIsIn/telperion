"""K-2 K2-5 (K2_SHEET v0.3 §6, §8 T-6): kernel/assemble.py. The three modules `prove --kernel` builds (Stmt from R2
only, Cert = the emitter's text ALONE, Tie = `main : stmt` by the tie tactic), `<rand>` drawn inside assemble, so
after the rung's emitter text is final (T-7), and the single-file re-assembly shown to the user. assemble does not
validate (the block's RUNNER rows call it with planted texts); the pipeline validates every text it returns."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

import pytest
import sympy as sp

from telperion.kernel import assemble as A
from telperion.kernel.assemble import assemble, draw_rand, reassemble
from telperion.kernel.render_ref import render_stmt
from telperion.kernel.tie_tactics import tie_tactic
from telperion.kernel.validate import require_cert_theorem, validate_module

ROOT = Path(__file__).resolve().parents[1]
R = "0123456789abcdef"
NS = "TelperionK.goal"
CERT = """/- telperion 0.1.6 | family goal | input-hash d202b31cb207ecfd
   DO NOT EDIT BY HAND -/

import Mathlib

namespace TelperionK.goal

theorem goal (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 1 + u := by
  positivity

end TelperionK.goal
"""
PROP = "∀ (u : ℝ), 0 ≤ u → (0:ℝ) ≤ ((1:ℝ) + u)"
TAC = "first\n  | (intro x1 h1; exact TelperionK.goal.goal x1 h1)"


@pytest.fixture
def fixed_rand(monkeypatch):
    calls = []

    def draw():
        calls.append(1)
        return R
    monkeypatch.setattr(A, "draw_rand", draw)
    return calls


def test_draw_rand_is_16_hex_from_secrets():
    seen = {draw_rand() for _ in range(50)}
    assert len(seen) == 50 and all(re.fullmatch(r"[0-9a-f]{16}", r) for r in seen)


def test_the_three_texts_exactly(fixed_rand):
    m = assemble(PROP, CERT, TAC)
    assert fixed_rand == [1]                                         # drawn once, inside assemble
    assert m.rand == R
    assert (m.stmt_module, m.cert_module, m.tie_module) == (f"TpK_{R}_Stmt", f"TpK_{R}_Cert", f"TpK_{R}_Tie")
    assert m.stmt_text == (f"import Mathlib\nnamespace TpK_{R}\ndef stmt : Prop := {PROP}\nend TpK_{R}\n")
    assert m.cert_text == CERT                                       # byte-equal to the emitter text
    assert m.cert_text.encode() == CERT.encode()
    assert m.tie_text == (f"import Mathlib\nimport TpK_{R}_Stmt\nimport TpK_{R}_Cert\nnamespace TpK_{R}\n"
                          f"theorem main : TpK_{R}.stmt := by\n  first\n    | (intro x1 h1; exact "
                          f"TelperionK.goal.goal x1 h1)\nend TpK_{R}\n")
    assert m.texts() == {m.stmt_module: m.stmt_text, m.cert_module: m.cert_text, m.tie_module: m.tie_text}
    assert list(m.texts()) == [m.stmt_module, m.cert_module, m.tie_module]          # the build order


def test_the_stmt_module_contains_no_emitter_text(fixed_rand):
    m = assemble(PROP, CERT, TAC)
    assert "goal" not in m.stmt_text and "TelperionK" not in m.stmt_text


def test_checked_modules_md5(fixed_rand):
    m = assemble(PROP, CERT, TAC)
    assert m.checked_modules() == [
        {"module": f"TpK_{R}_{k}", "md5": hashlib.md5(t.encode("utf-8")).hexdigest()}
        for k, t in (("Stmt", m.stmt_text), ("Cert", CERT), ("Tie", m.tie_text))]


def test_a_rand_already_in_the_cert_text_is_refused(monkeypatch):
    monkeypatch.setattr(A, "draw_rand", lambda: R)
    with pytest.raises(ValueError, match="TpK_"):
        assemble(PROP, CERT.replace("positivity", f"exact TpK_{R}.x"), TAC)


@pytest.mark.parametrize("prop,tac", [("", TAC), (PROP, ""), (PROP + "\nend x", TAC), (PROP, TAC + "\nend x")])
def test_assemble_refuses_empty_or_multiline_parts(fixed_rand, prop, tac):
    """The statement is one line; the tactic may not contain a line that would leave its indentation (an `end`)."""
    with pytest.raises(ValueError):
        assemble(prop, CERT, tac)


def test_assemble_does_not_validate(fixed_rand):
    """RUNNER rows (T-4) assemble planted texts; the product's pipeline validates (K2-8)."""
    planted = CERT.replace("positivity", "native_decide")
    assert assemble(PROP, planted, TAC).cert_text == planted


# ---------------------------------------------------------------- the single-file re-assembly (T-6)
def test_reassembly(fixed_rand):
    m = assemble(PROP, CERT, TAC)
    text, block = reassemble(m, olean_sha256="ab" * 32)
    lines = text.split("\n")
    assert lines[0].startswith("/- ") and "re-assembly" in text.split("-/")[0]
    head = text.split("-/")[0]
    for must in ("NOT", "not itself built", "ab" * 32, f"TpK_{R}_Stmt", f"TpK_{R}_Cert", f"TpK_{R}_Tie",
                 *(c["md5"] for c in m.checked_modules())):
        assert must in head, must
    imports = [ln for ln in lines if ln.startswith("import")]
    assert imports == ["import Mathlib"]                                  # no TpK_*_ imports
    assert not re.search(r"^import TpK_", text, re.M)
    body = text[text.index("import Mathlib\n") + len("import Mathlib\n"):]
    stmt_part = f"namespace TpK_{R}\ndef stmt : Prop := {PROP}\nend TpK_{R}\n"
    cert_part = "namespace TelperionK.goal\n\ntheorem goal (u : ℝ) (hu : 0 ≤ u) :\n    0 ≤ 1 + u := by\n  positivity\n\nend TelperionK.goal\n"
    tie_part = (f"namespace TpK_{R}\ntheorem main : TpK_{R}.stmt := by\n  first\n    | (intro x1 h1; exact "
                f"TelperionK.goal.goal x1 h1)\nend TpK_{R}\n")
    assert body == "\n" + stmt_part + "\n" + cert_part + "\n" + tie_part
    assert "input-hash" not in body and "DO NOT EDIT" not in body                # the Cert's header is dropped
    assert block == text.replace("import Mathlib\n", "", 1)
    assert "import" not in [ln.split(" ")[0] for ln in block.split("\n")]


def test_reassembly_header_cannot_be_closed_early(fixed_rand):
    m = assemble(PROP, CERT, TAC)
    with pytest.raises(ValueError):
        reassemble(m, olean_sha256="ab-/cd")


def test_reassembly_needs_the_cert_header_and_import(fixed_rand):
    m = assemble(PROP, CERT.replace("import Mathlib\n", ""), TAC)
    with pytest.raises(ValueError):
        reassemble(m, olean_sha256="ab" * 32)


# ---------------------------------------------------------------- §5's run-time call on every corpus goal
CORPUS = ROOT / "tests" / "fixtures" / "k0b_c9_ma_corpus.json"


def test_corpus_stmt_cert_and_tie_texts_pass_validate():
    """Deferred from K2-3: for each §9 corpus goal, the Stmt (R2), the Cert (as emitted) and the Tie (that emitter's
    tie tactic) as assembled all pass validate_module, and the Tie's {cert} is a theorem of the Cert."""
    from telperion import prove
    rows = [r for r in json.loads(CORPUS.read_text(encoding="utf-8"))["rows"] if r["verdict"] == "PROVED"]
    assert len(rows) == 17
    for r in rows:
        expr, syms = sp.sympify(r["goal"]), tuple(sp.sympify(s) for s in r["symbols"])
        res = prove.prove_goal(expr, syms, name="goal", namespace=(NS,))
        cert = f"{NS}.goal"
        m = assemble(render_stmt(expr, syms).prop, res.lean, tie_tactic(res.emitter, cert))
        assert validate_module(m.stmt_text, "stmt", rand=m.rand) == ()
        assert validate_module(m.cert_text, "cert", rand=m.rand, namespace=NS) == (cert,)
        assert validate_module(m.tie_text, "tie", rand=m.rand) == (f"TpK_{m.rand}.main",)
        require_cert_theorem(m.cert_text, cert, namespace=NS)
        assert "import TpK_" not in reassemble(m, olean_sha256="0" * 64)[0]
