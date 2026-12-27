"""K-2 K2-9c: found by the K-2 runner's LOGIC dry run (V4), row L16: a Cert text with a comment between its header
comment and `import Mathlib` passes validate (comments may precede the imports), is KERNEL_CHECKED, and then
`reassemble` raised ValueError, so `prove --kernel` crashed with a traceback instead of printing. The re-assembly now
drops EVERY leading comment (the header and any comment before the import), then the import line. B-1: the
re-assembly reads the Cert as validate does (kernel/validate.cert_import_end), so no header comment is required."""
from __future__ import annotations

import pytest

from telperion.kernel import assemble as A
from telperion.kernel.validate import validate_module

R = "0123456789abcdef"
BODY = "namespace TelperionK.goal\n\ntheorem goal (u : ℝ) (hu : 0 ≤ u) :\n    0 ≤ 1 + u := by\n  positivity\n\nend TelperionK.goal\n"
TAC = "first\n  | (intro x1 h1; exact TelperionK.goal.goal x1 h1)"


@pytest.mark.parametrize("lead", [
    "/- header -/\n\n-- native_decide\nimport Mathlib\n\n",
    "/- header -/\n-- one\n-- two\n\nimport Mathlib\n",
    "/- header -/\n\n/-- a doc -/\n/- another -/\nimport Mathlib\n\n",
    "\n\n/- header -/\nimport Mathlib\n",
])
def test_leading_comments_before_the_import(monkeypatch, lead):
    monkeypatch.setattr(A, "draw_rand", lambda: R)
    cert = lead + BODY
    validate_module(cert, "cert", rand=R, namespace="TelperionK.goal")         # validate accepts each
    text, block = A.reassemble(A.assemble("(0:ℝ) ≤ (1:ℝ)", cert, TAC), olean_sha256="a" * 64)
    body = text.split("import Mathlib\n", 1)[1]
    assert body.count("import ") == 0 and "native_decide" not in body and "header" not in body
    assert f"\nnamespace TpK_{R}\n" in body and "\n" + BODY in body


def test_still_refused_without_a_header_or_an_import(monkeypatch):
    monkeypatch.setattr(A, "draw_rand", lambda: R)
    for cert in ("/- header -/\n" + BODY, "/- header -/\nimport Foo\n" + BODY):
        with pytest.raises(ValueError):
            A.reassemble(A.assemble("(0:ℝ) ≤ (1:ℝ)", cert, TAC), olean_sha256="a" * 64)


def test_accepted_without_a_header_comment(monkeypatch):
    """B-1: a Cert that begins with its import line, with no header comment, passes validate and is re-assembled."""
    monkeypatch.setattr(A, "draw_rand", lambda: R)
    cert = "import Mathlib\n" + BODY
    validate_module(cert, "cert", rand=R, namespace="TelperionK.goal")
    text, block = A.reassemble(A.assemble("(0:ℝ) ≤ (1:ℝ)", cert, TAC), olean_sha256="a" * 64)
    body = text.split("import Mathlib\n", 1)[1]
    assert body.count("import ") == 0 and "\n" + BODY in body


def test_the_pipeline_prints_such_a_cert(monkeypatch, tmp_path):
    from test_k2_pipeline_prove import CERT, World, ev, run
    w = World(monkeypatch, tmp_path)
    out = run(w, [ev(lean=CERT.replace("import Mathlib\n", "-- native_decide\nimport Mathlib\n"))])
    assert out.final.exit_code == 0 and out.reassembly is not None
