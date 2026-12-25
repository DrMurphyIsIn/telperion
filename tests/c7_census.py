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
                    r"ring failed")
#: Backlog row 80 (bb R-396): script-shape errors, neither a proof failure nor an elaboration failure (a tactic
#: ran where no goal was left, or did nothing). When one is a forged twin's first error, the NEXT error in the same
#: declaration is read under c-b; with none after it, the twin is not a control.
_SHAPE = re.compile(r"no goals to be solved|made no progress")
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


def errors(output: str) -> list[tuple[int, int, str]]:
    """Every positioned error: (line, column, its message up to the next positioned line, whitespace collapsed)."""
    lines, out = (output or "").splitlines(), []
    for i, ln in enumerate(lines):
        m = _ERR.match(ln)
        if m:
            rest = []
            for x in lines[i + 1:]:
                if re.match(r"^[^\n]*?:\d+:\d+: ", x):
                    break
                rest.append(x)
            out.append((int(m.group("line")), int(m.group("col")), " ".join(" ".join([ln[m.end():], *rest]).split())))
    return out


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
    if _SHAPE.search(msg.lower()) and not _ELAB.search(msg.lower()):     # row 80: the next error in this decl
        later = [e for e in errors(forged_output)[1:] if a <= e[0] <= b]
        if not later:
            return line, False, f"c-b: a script-shape error ({msg[:40]}) with no later error in the same declaration"
        msg, where = later[0][2], f"{where}; its next error at {later[0][0]}:{later[0][1]}"
    if not proof_failure(msg):
        return line, False, f"c-b: not a proof failure ({msg[:60]}) in {where}"
    return line, True, where


# ---------------------------------------------------------------- L1 staging 1 (bb R-423 f-2, R-385): AXQ and the head
def qualified_name(text: str, short: str) -> str:
    """`short`'s fully qualified name in `text`: the namespaces open at its declaration's line, joined by dots."""
    stack: list[str] = []
    for ln in text.splitlines():
        m = re.match(r"^\s*namespace\s+(\S+)", ln)
        if m:
            stack += m.group(1).split(".")
            continue
        e = re.match(r"^\s*end\s+(\S+)\s*$", ln)
        if e and stack:
            parts = e.group(1).split(".")
            if stack[-len(parts):] == parts:
                del stack[-len(parts):]
            continue
        d = _DECL.match(ln)
        if d and d.group(2) == short:
            return ".".join([*stack, short])
    raise LookupError(f"{short} is not declared in the text")


def axioms_query(text: str, module: str) -> str:
    """AXQ: the second file that asks the axioms of the RECORDED true text's negctrl_true_twin, built against that
    text's module (its own .olean)."""
    return f"import {module}\n\n#print axioms {qualified_name(text, NAMES['true'])}\n"


def query_binds(text: str, module: str, query: str) -> bool:
    """The guard that ties an axioms answer to the recorded text: the query is exactly the one made from it."""
    return query == axioms_query(text, module)


def parse_axioms(output: str) -> list[str] | None:
    """The axiom names of a `#print axioms` answer (Lean wraps a long one), sorted; [] for none; None if absent."""
    flat = " ".join((output or "").split())
    if re.search(r"does not depend on any axioms", flat):
        return []
    m = re.search(r"depends on axioms: \[([^\]]*)\]", flat)
    return sorted(x.strip() for x in m.group(1).split(",") if x.strip()) if m else None


def refusal_list(text: str) -> str:
    """The refused tokens of a text, by trust.scan.refusals over the same bytes: "none" or "<what>@<line>;..."."""
    from telperion.trust.scan import refusals
    found = refusals(text)
    return ";".join(f"{r.what}@{r.line}" for r in found) if found else "none"


def head_line(commit: str, run: str, toolchain: str, digest: str, lean_commit: str) -> str:
    """The census table's first line (R-385: the ENV content digest and the Lean commit in the table itself)."""
    return (f"# C-7 census twins: commit {commit} run {run}; {toolchain} | content digest {digest} | "
            f"lean commit {lean_commit}")


def mask(output: str) -> str:
    """Every `<path>:<line>:<col>: ` prefix's path replaced by `<f>`."""
    return _POS.sub("<f>", output or "")


# ---------------------------------------------------------------- L2 staging 1 (bb R-636, R-638, R-640, R-642)
#: The 11 K1 modules at L1 whose true twins the census also reads for vacuity: the choice of L3_WAVE1_NOTE v0.3
#: (2590e02263f25d5c47b49b28cff63dab, section 1.1). This file cannot read that note;
#: tests/test_c7_census_twins_lean.py's N8 holds what it can: 11 classes, each a registered adapter, each at L1
#: in the record.
L2_WAVE1 = frozenset({
    "ConeFarkasEmitter", "ConstrainedSOSEmitter", "RecursiveDominationRatioEmitter", "EventualThresholdEmitter",
    "HandelmanEmitter", "PreorderingMultiplierEmitter", "RationalSOSEmitter", "SOSEmitter", "SymmetricQuadD2Emitter",
    "TelescopingPotentialEmitter", "ZeroFreeCosineEmitter",
})
#: The probe's vacuous twin (L2_PROBE_SHEET v0.4): contradictory hypotheses, so the reader must say VACUOUS.
L2_PLANT_TEXT = ("import Mathlib\n"
                 "theorem negctrl_true_twin : ∀ x : ℝ, 0 ≤ x → x ≤ -1 → (0:ℝ) ≤ -1 - x ^ 2 := by\n"
                 "  intro x h1 h2\n  linarith\n")
L2_PER_CALL_S = 180          # bb R-640: per check-built call
L2_BUDGET_S = 25 * 60        # bb R-640: all L2 calls of one session
L2_TSV_HEAD = "row\temitter\tmodule\ttext_md5\texit\twall_s\tV3FULL\topen_columns\texamined_full\tnote"


def l2_reading(json_text: str, theorem: str = "negctrl_true_twin") -> dict:
    """The three fields the L2 rule reads, from one check-built --json stdout, by bb's R-636 k-2 and k-3: the entry's
    V3FULL and examined_full as written ("-" when absent); open_columns as its entries joined by "," (None and []
    read as ""); an entry with no "=" makes the reading "not read". Never the label's text. Records only: no rule."""
    import json
    out = {"V3FULL": "-", "open_columns": "-", "examined_full": "-", "note": "-"}
    try:
        entry = json.loads(json_text)["theorems"][theorem]
    except (ValueError, KeyError, TypeError):
        out["note"] = "not read"
        return out
    for k in ("V3FULL", "examined_full"):
        v = entry.get(k)
        if isinstance(v, str):
            out[k] = v
        else:
            out["note"] = "not read"
    cols = entry.get("open_columns")
    if cols is None:
        out["open_columns"] = ""
    elif isinstance(cols, list) and all(isinstance(c, str) and "=" in c for c in cols):
        out["open_columns"] = ",".join(cols)
    else:
        out["note"] = "not read"
    return out


def l2_run(items, call, *, budget_s: float = L2_BUDGET_S, per_call_s: float = L2_PER_CALL_S, clock=None) -> list:
    """Each (row, payload) of `items` in order (the plant first), through `call(payload, timeout)` -> {"exit",
    "stdout", "wall"} or {"timeout": True, "wall"}. Each call's limit is min(per_call_s, the budget left); with no
    budget left a row is not called and reads "TIMEOUT (budget)". A row's failure never stops the rows after it
    (bb R-642). Returns one dict per row: row, exit, wall_s and l2_reading's fields."""
    import time
    clock = clock or time.monotonic
    t0, rows = clock(), []
    for row, payload in items:
        left = budget_s - (clock() - t0)
        if left <= 0:
            rows.append({"row": row, "exit": "-", "wall_s": "-", "V3FULL": "-", "open_columns": "-",
                         "examined_full": "-", "note": "TIMEOUT (budget)"})
            continue
        r = call(payload, min(per_call_s, left))
        if r.get("timeout"):
            rows.append({"row": row, "exit": "-", "wall_s": r.get("wall", "-"), "V3FULL": "-", "open_columns": "-",
                         "examined_full": "-", "note": f"TIMEOUT: wall over {int(min(per_call_s, left))} s"})
            continue
        rows.append({"row": row, "exit": r["exit"], "wall_s": r.get("wall", "-"), **l2_reading(r.get("stdout", ""))})
    return rows
