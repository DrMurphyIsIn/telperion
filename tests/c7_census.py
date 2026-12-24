"""Round One C-7 (bb R-301, R-307): the census twins and the frozen examples that emitter-kernel.yml builds, and the
rules it reads them by. No Lean, no lake: texts are made in Python; builds happen in test_c7_census_twins_lean.py.

- census_texts(): every registered negative-control adapter's TRUE and FORGED twin, made exactly as Block 2's phase G
  made them (arch/r2/block2/runner/makers_block2.census): the adapters in sorted order, numbered from 01; each twin is
  `emit_call(make_cert(), name)`, prefixed by its `imports_line` and given its prelude by negative_control's own
  `_splice_prelude`.
- FROZEN: the committed frozen example files (examples/*/frozen/*.lean). Each is built as ONE file in the pinned env.
  They are not their example projects, which pin Lean v4.32.0 and need lake.
- head_import(): an `import` line comes before the first declaration (Block 2b's f-1/f-2 rule). A "/--" docstring or
  a "/-!" module doc ends the head.
- claim_rule(): bb R-309, RULE C. A forged twin's FIRST error is AT its claim when both hold:
  - (c-a WHERE) its line lies inside a top-level declaration whose text differs between the twins (the twins' names
    normalised), or inside one whose text names such a declaration directly (one step);
  - (c-b WHAT) it is a PROOF failure: decided false, goals left unsolved, or a tactic finding no proof. It must not
    be an elaboration failure: a type mismatch, "function expected", an unknown identifier or constant, an instance
    that cannot be synthesized, or syntax.
  A declaration runs from its keyword line to the line before the next one. Rules of earlier records on the same Lean
  output gave 3 (Block 1, a reading), 15 (Block 2, a line) and 8 (rule A). Rule C is the rule of record.
- mask(): a Lean output with every `<path>:<line>:<col>:` prefix's path replaced by `<f>`, so that two runs on two
  machines compare.
"""
from __future__ import annotations

import difflib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAMES = {"true": "negctrl_true_twin", "forged": "negctrl_forged_false"}

#: bb R-307 k-3 option (i), under R-309's rule C: the forged twins that do NOT fail at their claim, read from Block 2's
#: raw records (arch/r2/r1c/c7v3/K2_CLAIM_LIST_v0.2.md): S1T.01 (c-a: a declaration that neither changed nor names one)
#: and S1T.02 (c-b: an elaboration failure). Each is NOT A CONTROL; its module is "sample only". Their repair is its
#: own item.
NOT_A_CONTROL = frozenset({"AffineHullDominanceEmitter", "AnchoredMonotoneExtensionEmitter"})
#: The true twins measured NOT BUILT in Blocks 1 and 2 (recorded as measured; such a module is not at L1).
TRUE_NOT_BUILT = frozenset({"AnchoredMonotoneExtensionEmitter"})
#: The frozen example files, by example; the two measured BUILT at v4.35.0 in Block 2 (S-E) are asserted, the others
#: are recorded only (never built at v4.35.0).
FROZEN_MEASURED_BUILT = frozenset({"bernoulli", "padic_valuation"})
ADAPTERS = 58

_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                   r"(theorem|lemma|def|abbrev|instance|example|structure|inductive|opaque|axiom)\b\s*([^\s:({\[]*)")
#: R-309 c-b: an ELABORATION failure (checked first) is never at the claim; a PROOF failure may be.
_ELAB = re.compile(r"type mismatch|function expected|unknown identifier|unknown constant|unknown namespace|"
                   r"failed to synthesize|unexpected token|expected term|invalid field|application type mismatch")
_PROOF = re.compile(r"proved that the proposition|is false|unsolved goals|linarith failed|nlinarith failed|"
                    r"norm_num failed|positivity failed|omega could not|decide failed|failed to reduce|failed to prove|"
                    r"ring failed|no goals to be solved|made no progress")
_ERR = re.compile(r"^(?P<path>[^\n]*?):(?P<line>\d+):(?P<col>\d+): error")
_POS = re.compile(r"^[^\n]*?(?=:\d+:\d+: )", re.M)


def census_texts(registry=None) -> list[dict]:
    """[{nn, emitter, true, forged}] for every registered adapter, in sorted order (Block 2's numbering). A twin that
    cannot be made has text None and its reason in `note`."""
    from telperion.negative_control import _splice_prelude
    if registry is None:
        import telperion.negctrl_adapters  # noqa: F401
        from telperion.negative_control_harness import registered_adapters as registry
    adapters = registry()
    out = []
    for i, name in enumerate(sorted(adapters), 1):
        ad = adapters[name]
        row = {"nn": f"{i:02d}", "emitter": ad.emitter_name, "note": "-"}
        for kind, make in (("true", ad.make_true_cert), ("forged", ad.make_false_cert)):
            try:
                body = ad.emit_call(make(), NAMES[kind])
                row[kind] = _splice_prelude(f"{ad.imports_line}\n{body}\n", ad.prelude)
            except Exception as exc:                                    # noqa: BLE001 - a NO_TEXT twin
                row[kind] = None
                row["note"] = f"{kind}: {type(exc).__name__}: {' '.join(str(exc).split())[:200]}"
        if row["emitter"] == "IdentityEmitter" and row.get("true"):   # PLANT (k-4, never merged): this forged twin
            row["forged"] = row["true"].replace(NAMES["true"], NAMES["forged"])   # is made TRUE, so it builds
        out.append(row)
    return out


def frozen_examples(root: Path = ROOT) -> list[Path]:
    """The committed frozen example files, sorted."""
    return sorted((root / "examples").glob("*/frozen/*.lean"))


def head_import(text: str) -> bool:
    """True when an `import` line comes before the text's first declaration: before it only blank lines, `--`
    comments and `/- ... -/` comments (nested ones too)."""
    s = text
    while True:
        s = s.lstrip()
        if s.startswith("import ") or s.startswith("import\t"):
            return True
        if s.startswith("--"):
            s = s.split("\n", 1)[1] if "\n" in s else ""
            continue
        if s.startswith("/-") and not s.startswith(("/--", "/-!")):
            depth, j = 0, 0
            while j < len(s):
                if s.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif s.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                    if depth == 0:
                        break
                else:
                    j += 1
            if depth != 0:
                return False
            s = s[j:]
            continue
        return False


def first_error(output: str) -> tuple[int, int] | None:
    """(line, column) of the first positioned error line, or None."""
    for ln in (output or "").splitlines():
        m = _ERR.match(ln)
        if m:
            return int(m.group("line")), int(m.group("col"))
    return None


def first_message(output: str) -> str:
    """The first positioned error's whole message (up to the next positioned line), whitespace collapsed."""
    lines = (output or "").splitlines()
    for i, ln in enumerate(lines):
        m = _ERR.match(ln)
        if m:
            rest = []
            for x in lines[i + 1:]:
                if re.match(r"^[^\n]*?:\d+:\d+: ", x):
                    break
                rest.append(x)
            return " ".join(" ".join([ln[m.end():], *rest]).split())
    return ""


def proof_failure(message: str) -> bool:
    """R-309 c-b: a proof failure, and not an elaboration failure."""
    low = message.lower()
    return not _ELAB.search(low) and bool(_PROOF.search(low))


def _decls(lines: list[str]) -> list[tuple[str, str, int, int]]:
    starts = [(i + 1, _DECL.match(x).group(1), _DECL.match(x).group(2)) for i, x in enumerate(lines) if _DECL.match(x)]
    return [(kind, name, a, (starts[k + 1][0] - 1 if k + 1 < len(starts) else len(lines)))
            for k, (a, kind, name) in enumerate(starts)]


def claim_rule(true_text: str, forged_text: str, forged_output: str) -> tuple[int | None, bool | None, str]:
    """R-309 rule C: (first error line, AT its claim?, why). AT is None when the output has no positioned error."""
    norm = forged_text.replace(NAMES["forged"], NAMES["true"]).splitlines()
    changed = set()
    for tag, _i1, _i2, j1, j2 in difflib.SequenceMatcher(a=true_text.splitlines(), b=norm,
                                                         autojunk=False).get_opcodes():
        if tag != "equal":
            changed.update(range(j1 + 1, max(j2, j1 + 1) + 1))
    fe = first_error(forged_output)
    if fe is None:
        return None, None, "-"
    line = fe[0]
    ds = _decls(norm)
    differing = [d for d in ds if any(d[2] <= c <= d[3] for c in changed)]
    names = {d[1].split(".")[-1] for d in differing if d[1]}
    host = next((d for d in ds if d[2] <= line <= d[3]), None)
    if host is None:
        return line, False, "c-a: outside every declaration"
    kind, name, a, b = host
    if host in differing:
        where = f"{kind}:{a}-{b} differs"
    else:
        body = "\n".join(norm[a - 1:b])
        named = sorted(n for n in names if re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", body))
        if not named:
            return line, False, f"c-a: {kind}:{a}-{b} neither differs nor names a differing declaration"
        where = f"{kind}:{a}-{b} names {named[0]}"
    msg = first_message(forged_output)
    if not proof_failure(msg):
        return line, False, f"c-b: not a proof failure ({msg[:60]}) in {where}"
    return line, True, where


def mask(output: str) -> str:
    """Every `<path>:<line>:<col>: ` prefix's path replaced by `<f>`."""
    return _POS.sub("<f>", output or "")
