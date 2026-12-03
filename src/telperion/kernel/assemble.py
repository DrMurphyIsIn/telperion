"""assemble (K-2, K2_SHEET v0.3 section 6, section 8 T-6): the three modules `prove --kernel` builds, and the single
file shown to the user.

- Stmt `TpK_<rand>_Stmt`: R2's statement only, `def stmt : Prop := <R2>` in namespace TpK_<rand>. No emitter text.
- Cert `TpK_<rand>_Cert`: the emitter's text ALONE, byte for byte (its header comment, its `import Mathlib`, its
  namespace TelperionK.<name>).
- Tie `TpK_<rand>_Tie`: `theorem main : TpK_<rand>.stmt := by <the tie tactic>`, importing the other two.

`<rand>` (16 hex characters from secrets) is drawn INSIDE assemble, which takes the rung's final emitter text, so the
draw comes after that text exists and the text cannot name anything TpK_<rand>_* (T-7).

assemble does not validate: the block's RUNNER rows call it with planted texts (T-4). The pipeline runs
kernel/validate on every text it returns before any build; the product has no path that builds unvalidated text.

`reassemble` is T-6 choice (i): one file, made of the three checked modules' texts under a header that says it is a
re-assembly and not the checked bytes, with the olean digest and each source's md5. It was not itself built."""
from __future__ import annotations

import hashlib
import re
import secrets
from dataclasses import dataclass

from ..trust.lexer import lean_segments


def draw_rand() -> str:
    return secrets.token_hex(8)


@dataclass(frozen=True)
class Modules:
    rand: str
    stmt_text: str
    cert_text: str
    tie_text: str

    @property
    def stmt_module(self) -> str:
        return f"TpK_{self.rand}_Stmt"

    @property
    def cert_module(self) -> str:
        return f"TpK_{self.rand}_Cert"

    @property
    def tie_module(self) -> str:
        return f"TpK_{self.rand}_Tie"

    def texts(self) -> dict[str, str]:
        """module -> source text, in build order (Stmt, Cert, Tie)."""
        return {self.stmt_module: self.stmt_text, self.cert_module: self.cert_text, self.tie_module: self.tie_text}

    def checked_modules(self) -> list[dict]:
        """JSON kernel.checked_modules: each module with the md5 of its source text."""
        return [{"module": m, "md5": hashlib.md5(t.encode("utf-8")).hexdigest()} for m, t in self.texts().items()]


def assemble(prop: str, cert_text: str, tactic: str) -> Modules:
    """The three module texts for R2's `prop`, the emitter's final `cert_text` and the substituted tie `tactic`."""
    if not prop or "\n" in prop:
        raise ValueError("the statement must be one non-empty line")
    lines = tactic.split("\n")
    if not tactic or any(not ln.strip() or ln.split()[0] == "end" for ln in lines):
        raise ValueError("the tie tactic must be non-empty lines, none an `end`")
    rand = draw_rand()
    if f"TpK_{rand}" in cert_text:
        raise ValueError(f"the certificate text already names TpK_{rand}")
    ns = f"TpK_{rand}"
    stmt = f"import Mathlib\nnamespace {ns}\ndef stmt : Prop := {prop}\nend {ns}\n"
    body = "\n".join("  " + ln for ln in lines)
    tie = (f"import Mathlib\nimport {ns}_Stmt\nimport {ns}_Cert\nnamespace {ns}\n"
           f"theorem main : {ns}.stmt := by\n{body}\nend {ns}\n")
    return Modules(rand, stmt, cert_text, tie)


def _cert_body(cert_text: str) -> str:
    """The Cert text without its leading comments (its header comment and any comment before the import: validate
    lets comments precede the imports; K2-9c) and its `import Mathlib` line."""
    segs = lean_segments(cert_text)
    i = 0
    while i < len(segs) and segs[i][0] == "code" and not segs[i][1].strip():
        i += 1
    if i == len(segs) or segs[i][0] != "comment" or not segs[i][1].startswith("/-"):
        raise ValueError("the certificate text does not begin with its header comment")
    while i < len(segs) and (segs[i][0] == "comment" or (segs[i][0] == "code" and not segs[i][1].strip())):
        i += 1
    rest = "".join(t for _, t in segs[i:]).lstrip("\n")
    if not rest.startswith("import Mathlib\n"):
        raise ValueError("the certificate text's header is not followed by `import Mathlib`")
    return rest[len("import Mathlib\n"):].lstrip("\n")


def reassemble(m: Modules, *, olean_sha256: str) -> tuple[str, str]:
    """(stdout text, JSON lean_block): one file re-assembled from the three checked modules; lean_block is the same
    text without its `import Mathlib` line, to splice after an import of Mathlib."""
    if not re.fullmatch(r"[0-9a-f]{64}", olean_sha256):
        raise ValueError(f"olean digest must be 64 hex characters, not {olean_sha256!r}")
    md5 = ", ".join(f"{c['module']} {c['md5']}" for c in m.checked_modules())
    header = (f"/- Telperion `prove --kernel`: a re-assembly of the three checked modules {m.stmt_module}, "
              f"{m.cert_module} and\n   {m.tie_module} into one file. It is NOT their checked bytes, and it was not "
              f"itself built.\n   olean digest (sha256): {olean_sha256}\n   checked module sources (md5): {md5} -/\n")
    stmt = m.stmt_text[len("import Mathlib\n"):]
    tie = m.tie_text.split("\n", 3)[3]
    text = header + "\nimport Mathlib\n\n" + stmt + "\n" + _cert_body(m.cert_text) + "\n" + tie
    return text, text.replace("import Mathlib\n", "", 1)
