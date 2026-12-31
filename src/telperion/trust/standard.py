"""The standard v0 (plan v1.2 (b); STDV0_SHEET v0.1, FIT 4350249e): what a result Telperion prints as KERNEL_CHECKED
carries, clause by clause. Each clause is tied to the rows of kernel/verdict.py's judge table that refuse a result
without it, to the functions that enforce it, and to the red rows that test it. The parts not enforced yet are named,
and so are the rows that give no verdict. The standard v0 states its own limits.

docs/STANDARD.md is generated from these tables and never edited by hand. tests/test_standard.py holds it equal to
render(). The same test places every row id of the judge table exactly once, ties each clause to a judge row and a
red row (or a named part not enforced), resolves each named function, and runs the red rows R-1 to R-22 through
their doors without Lean. L0 (trust): stdlib and telperion.trust only.

Regenerate:  python -m telperion.trust.standard > docs/STANDARD.md
"""
from __future__ import annotations

import sys
from dataclasses import dataclass

from . import trust_doc

REGENERATE = "python -m telperion.trust.standard > docs/STANDARD.md"


@dataclass(frozen=True)
class Clause:
    id: str
    sentence: str
    rows: tuple[str, ...]          # ids of kernel/verdict.py's judge table
    sites: tuple[str, ...]         # "module:function" under telperion
    red: tuple[str, ...]           # ids of RED_ROWS


CLAUSES: tuple[Clause, ...] = (
    Clause("C1", "a pinned statement and its provenance", ("1", "1u", "13", "13p"),
           ("kernel.validate:validate_input", "kernel.verdict:judge", "kernel.verdict:_binding_problem",
            "kernel.prove_json:read_prove_json"),
           ("R-1", "R-2", "R-3", "R-19")),
    Clause("C2", "an isolated rebuild: today it runs in a pinned environment, from hashed copies of the untrusted "
                 "files, as a process of the same user; it is not sandboxed until Track B's sandbox lands",
           ("3", "4", "5", "8", "9"),
           ("checks.lean_replay:run_replay", "kernel.pipeline:_build3", "kernel.validate:validate_module"),
           ("R-11", "R-12")),
    Clause("C3", "the tie", ("3t", "6", "10"),
           ("kernel.identity:render_tie_callback", "kernel.identity:parse_tie"),
           ("R-9", "R-10")),
    Clause("C4", "axioms by allow-list", ("11", "11b", "11c", "12"),
           ("trust.policy:classify_axioms", "kernel.verdict:_bad"),
           ("R-7", "R-8")),
    Clause("C5", "vacuity read to the conclusion", ("13v", "14e", "14f", "14i", "14v", "14o"),
           ("kernel.pipeline:_vacuity_stage", "kernel.verdict:judge"),
           ("R-13", "R-14", "R-15", "R-16")),
    Clause("C6", "hypotheses named, registered and satisfiability-attempted", ("14h", "14c"),
           ("kernel.verdict:_unconditional", "trust.registry:resolve", "trust.registry:load_registry",
            "trust.provenance:conditional_record_ok"),
           ("R-4", "R-5", "R-6", "R-17", "R-20", "R-21", "R-22")),
    Clause("C7", "the record", (),
           ("kernel.prove_json:read_prove_json", "kernel.verdict:ledger_entry", "kernel.verdict:append_ledger"),
           ("R-18",)),
)

#: name -> (clause, what is not enforced yet)
NOT_ENFORCED: dict[str, tuple[str, str]] = {
    "C6s": ("C6", "the satisfiability attempt is not a gate: only a guard's recorded witness at sign "
                  "(trust.registry:_complete_problem), and row 14h's refusal of FULL with hypotheses"),
    "C7r": ("C7", "the run record is registered and not runnable until the first code that writes one"),
    "C7j": ("C7", "no judge row: the strict reader's refusal (R-18) is its red row"),
}

#: judge rows that give no verdict: the door gave no answer
NO_VERDICT: dict[str, str] = {
    "2": "an exception at the emit stage",
    "3b": "the set-up, a build or the replay did not finish (INFRA)",
    "3w": "the witnessed replay did not finish (INFRA)",
    "14r": "checked, but the re-assembly cannot be shown",
}

#: the judge row of a result that carries every clause
PASS: dict[str, str] = {
    "14": "every row passed: KERNEL_CHECKED",
}

#: the closed list of doors a red row may name
DOORS: tuple[str, ...] = ("judge", "reader", "card", "conditional_record", "resolve", "load_registry")

#: red row -> (clause, doors, judge row or None); each row's expected outcome is written in tests/test_standard.py
RED_ROWS: dict[str, tuple[str, tuple[str, ...], str | None]] = {
    "R-1": ("C1", ("judge",), "1"),
    "R-2": ("C1", ("judge",), "1u"),
    "R-3": ("C1", ("judge",), "13p"),
    "R-4": ("C6", ("judge",), "14h"),
    "R-5": ("C6", ("judge",), "14c"),
    "R-6": ("C6", ("judge",), "14h"),
    "R-7": ("C4", ("judge",), "11"),
    "R-8": ("C4", ("judge",), "11b"),
    "R-9": ("C3", ("judge",), "10"),
    "R-10": ("C3", ("judge",), "6"),
    "R-11": ("C2", ("judge",), "5"),
    "R-12": ("C2", ("judge",), "8"),
    "R-13": ("C5", ("judge",), "14v"),
    "R-14": ("C5", ("judge",), "14f"),
    "R-15": ("C5", ("judge",), "14i"),
    "R-16": ("C5", ("judge",), "14o"),
    "R-17": ("C6", ("judge",), "14h"),
    "R-18": ("C7", ("reader",), None),
    "R-19": ("C1", ("card", "reader"), None),
    "R-20": ("C6", ("conditional_record",), None),
    "R-21": ("C6", ("resolve",), None),
    "R-22": ("C6", ("load_registry",), None),
}

#: (id, limit, source): the standard v0's limits, in the plan's words
LIMITS: tuple[tuple[str, str, str], ...] = (
    ("L-1", "some true statements have no proof in Lean's logic, and for those the honest output is a refusal",
     "plan v1.2 (b)"),
    ("L-2", '"all mathematical questions" means "attempt any, never say proved falsely", not "settle all"',
     "plan v1.2 (b)"),
    ("L-3", "the consistency of the foundations is assumed, not proved", "plan v1.2 (b)"),
    ("L-4", "a false but consistent hypothesis", "plan v1.1 section 4"),
    ("L-5", "a kernel bug with no second kernel", "plan v1.1 section 4"),
    ("L-6", "a statement that is formally right and means something other than intended", "plan v1.1 section 4"),
)


def _code(values) -> str:
    return ", ".join(f"`{v}`" for v in values) or "none"


def render() -> str:
    """The text of docs/STANDARD.md, from the tables as they stand."""
    L = ["# The standard v0: what a result printed as KERNEL_CHECKED carries", "",
         f"<!-- GENERATED by `{REGENERATE}` from telperion.trust.standard. Do not edit by hand. -->", "",
         "Each clause names the rows of the judge table (kernel/verdict.py) that refuse a result without it, the "
         "functions that enforce it, and the red rows that test it.", "",
         "## Clauses", "", "| clause | what the result carries | judge rows | enforced by | red rows |",
         "|---|---|---|---|---|"]
    L += [f"| {c.id} | {c.sentence} | {_code(c.rows)} | {_code(c.sites)} | {', '.join(c.red)} |" for c in CLAUSES]
    L += ["", "## Not enforced yet", "", "| name | clause | what |", "|---|---|---|"]
    L += [f"| {n} | {c} | {why} |" for n, (c, why) in NOT_ENFORCED.items()]
    L += ["", "## Judge rows that give no verdict", "", "| row | what |", "|---|---|"]
    L += [f"| `{r}` | {why} |" for r, why in NO_VERDICT.items()]
    L += ["", "## The passing row", "", "| row | what |", "|---|---|"]
    L += [f"| `{r}` | {why} |" for r, why in PASS.items()]
    L += ["", "## Red rows", "",
          "Each red row is a planted fault with one expected refusal. R-1 to R-22 run without Lean "
          "(tests/test_standard.py).", "",
          "| row | clause | door | judge row |", "|---|---|---|---|"]
    L += [f"| {r} | {c} | {', '.join(d)} | {f'`{j}`' if j else 'none'} |" for r, (c, d, j) in RED_ROWS.items()]
    L += ["", "## Limits", "", "| id | limit | source |", "|---|---|---|"]
    L += [f"| {i} | {words} | {source} |" for i, words, source in LIMITS]
    text = "\n".join(L) + "\n"
    bad = [ln for ln in text.splitlines()
           if any(not trust_doc._NOT_BEFORE.search(ln[:m.start()]) for m in trust_doc._WORD.finditer(ln))]
    if bad:
        raise ValueError(f"docs/STANDARD.md would hold an unbounded word (B-2): {bad[0]}")
    return text


def main() -> None:
    sys.stdout.write(render())


if __name__ == "__main__":
    main()
