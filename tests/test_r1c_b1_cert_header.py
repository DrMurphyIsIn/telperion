"""B-1: validate and the re-assembly's reader agree on a Cert's leading comments and its import header.

kernel/validate's fence reads a Cert's imports on trust.scan's blanked code, so any leading comments (line, block,
doc or none) are accepted, as are an indented import line and a comment after the import's name; a second import is
refused. kernel/assemble._cert_body, which reassemble calls after the three builds, must accept and refuse the same
texts, or a Cert that validate passed reaches row 14r ("checked, but the re-assembly cannot be shown"); L3 staging 1
met that with a `--` header. No Lean is needed."""
from __future__ import annotations

import pytest
import sympy as sp

from telperion.kernel.assemble import _cert_body, assemble, reassemble
from telperion.kernel.render_ref import render_stmt
from telperion.kernel.tie_tactics import tie_tactic
from telperion.kernel.validate import ModuleRefused, validate_module
from telperion.trust.lexer import lean_segments

NS = "TelperionK.T"
BODY = f"namespace {NS}\n\ntheorem t : True := trivial\n\nend {NS}\n"


def cert(head: str, imp: str = "import Mathlib") -> str:
    return f"{head}{imp}\n\n{BODY}"


# id: (header, import line, accepted)
CASES = {
    "block": ("/- h -/\n", "import Mathlib", True),
    "doc": ("/-- h -/\n", "import Mathlib", True),
    "block_then_line": ("/- a -/\n-- b\n", "import Mathlib", True),
    "no_import": ("/- h -/\n", "", False),
    "line": ("-- h\n", "import Mathlib", True),
    "none": ("", "import Mathlib", True),
    "line_then_block": ("-- a\n/- b -/\n", "import Mathlib", True),
    "import_trailing_comment": ("/- h -/\n", "import Mathlib -- c", True),
    "import_indented": ("/- h -/\n", "  import Mathlib", True),
    "second_import": ("/- h -/\n", "import Mathlib\nimport Mathlib.Tactic", False),
    "import_then_block_comment": ("/- h -/\n", "import Mathlib /- a\n b -/", True),
}


def _first_code(body: str) -> str:
    """The body from its first code that is not blank, once its leading comments and whitespace are skipped."""
    segs = lean_segments(body)
    i = 0
    while i < len(segs) and (segs[i][0] == "comment" or not segs[i][1].strip()):
        i += 1
    return "".join(t for _, t in segs[i:]).lstrip()


@pytest.mark.parametrize("case", list(CASES), ids=list(CASES))
def test_B1_1_validate_and_the_reassemblys_reader_agree(case):
    head, imp, accepted = CASES[case]
    text = cert(head, imp)
    if accepted:
        validate_module(text, "cert", rand="0" * 16, namespace=NS)
        body = _cert_body(text)
        assert _first_code(body).startswith(f"namespace {NS}"), body
        if case == "import_then_block_comment":
            assert body == " /- a\n b -/\n\n" + BODY
    else:
        with pytest.raises(ModuleRefused):
            validate_module(text, "cert", rand="0" * 16, namespace=NS)
        with pytest.raises(ValueError):
            _cert_body(text)


def test_B1_2_the_reassembly_on_a_line_comment_header():
    """L3 staging 1's 14r: a Cert whose header is a `--` line comment is re-assembled, with one import line."""
    x = sp.Symbol("x", nonnegative=True)
    m = assemble(render_stmt(x**2 + 1, (x,)).prop, cert(*CASES["line"][:2]), tie_tactic("SOSEmitter", f"{NS}.t"))
    text, block = reassemble(m, olean_sha256="0" * 64)
    assert [ln for ln in text.split("\n") if ln.strip() == "import Mathlib"] == ["import Mathlib"]
    assert not [ln for ln in block.split("\n") if ln.strip().startswith("import")]
    assert "theorem t : True := trivial" in text and "theorem t : True := trivial" in block


def test_B1_3_the_standard_form_is_byte_stable():
    """Door A's form (a /- header, then `import Mathlib` alone on its line) gives the same body as before B-1."""
    assert _cert_body(cert(*CASES["block"][:2])) == BODY
