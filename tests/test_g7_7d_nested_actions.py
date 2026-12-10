"""G7-7d (G7_7b_7c_NOTE v0.1 3494ffeb part 2; bb ruling ccc13985 point 4, review 110d815c): no nested action in a
boolean operand anywhere in the Lean text the product renders, except an allow-list of exactly the existing lines, each
harmless for the reason given beside it. Lean's do-notation lifts a nested action `(← e)` out of the term it sits in
and runs it before the statement, so `a && (← b)` runs `b` whatever `a` is: G7-7b (telescope.py's walk) and G7-7c (the
probe's atomProblem) were that.

A flagged line holds an arrow, `←` or `<-`, with or without its own `(`, in the text after its first `&&`, `||` or
`<|>`; or it ends in one of the three and the next line holds an arrow anywhere (flagged as the two lines). So
`(← x)`, `{← x}` in an `s!` string, `[← x]`, `#[← x, ..]` and `, ← x` all count; G7-8b (G7_CLOSE_NOTE v0.1 section
2.2) added the forms without their own `(`. Two scans: every .py file under src/telperion, flagged texts and their
counts equal to the allow-list's; and the rendered texts of the K-1 renderers, the TELE callback and section, and a
composite of every section kind, the SET of flagged texts equal to the allow-list's (a composite repeats its sections'
lines, so counts there say nothing).

What this does NOT prove: it reads the words of the text, not what Lean runs; only Lean shows that (the run's TpG7q,
W335t and W335n rows). The window it reads has two limits:
- one line: an arrow is seen on its operator's own line, or on the next line when the operator ends its line. An
  operand that goes on past a line break with no operator at the line's end (`a && f b`, then `(← c)` on the next
  line), or an arrow two or more lines after its operator, is not seen;
- the first operator: only the text after a line's first operator is searched, and an arrow before it is not seen.
  That is right when the arrow sits in the leftmost operand, which always runs, but the scan does not check that it
  does: a line that goes on with an operand begun on the line before can hold one there (`a && f b`, then
  `(← c) || d`).
It does not see a nested action in the branch of a term-level `if` or `match`, one under an operator not listed here,
or one hidden by a Python string split inside a Lean line; the rendered scan covers only the renderers it calls. The
other way, it flags an arrow after an operator that is not a nested action in an operand (`a && b; let c ← d` on one
line, a tactic `rw [← h]` after `<|>`, the `<-` of `<->`): a false alarm is named and ruled like any flagged line; none
stands today."""
from __future__ import annotations

import re
from collections import Counter
from pathlib import Path

import telperion
from telperion import closure_audit, vacuity_probes
from telperion.checks import fingerprint, lean_replay, negation_probe
from telperion.checks.audit import AuditSpec
from telperion.checks.negation_probe import ProbeSpec
from telperion.kernel import composite as K
from telperion.kernel import telescope as T
from telperion.kernel.sections import AuditSection, FingerprintSection, ProbeSection, S3Section, TieSection

_V5_QUERY = ("a query that always runs; `||` throws its result away, so it costs one call; an exception there ends the "
             "V5 kind as FAILED, which reads UNCHECKED (fail closed)")
_FP_OR = ("fingerprint.py's tpOffense: `<|>` keeps the left `some`, so the offense reported and the yes/no are the "
          "same; the right-hand call runs anyway and only adds terms to the visited set: cost only")
#: text -> (its count in the sources, why it is harmless)
ALLOW = {
    "if (← isProp d.type) || (← isClass? d.type).isSome then":
        (1, "TELE's V5 (kernel/telescope.py): isClass? also runs for a Prop binder; " + _V5_QUERY),
    "if d.binderInfo.isInstImplicit || (← whnfR d.type).isSort then":
        (2, "TELE's V5 (kernel/telescope.py) and S3's V5 (checks/vacuity_sections.py), the same line: whnfR also "
            "runs for an instance-implicit binder; " + _V5_QUERY),
    "| .app f a => return (← tpOffense env f) <|> (← tpOffense env a)": (1, _FP_OR),
    "| .lam _ t b _ => return (← tpOffense env t) <|> (← tpOffense env b)": (1, _FP_OR),
    "| .forallE _ t b _ => return (← tpOffense env t) <|> (← tpOffense env b)": (1, _FP_OR),
    "| .letE _ t v b _ => return (← tpOffense env t) <|> (← tpOffense env v) <|> (← tpOffense env b)":
        (1, _FP_OR),
}
_OP = re.compile(r"&&|\|\||<\|>")
_ACTION = re.compile(r"←|<-")      # G7-8b: with or without its own "(" (was r"\((?:←|<-)")
_ENDS = re.compile(r"(?:&&|\|\||<\|>)\s*$")
NONCE = "0123456789abcdef0123456789abcdef"
WITNESS = "⟨4, by norm_num, trivial⟩"


def flagged(text: str) -> list[str]:
    lines, out = text.splitlines(), []
    for i, ln in enumerate(lines):
        m = _OP.search(ln)
        if m and _ACTION.search(ln, m.end()):
            out.append(ln.strip())
        elif _ENDS.search(ln) and i + 1 < len(lines) and _ACTION.search(lines[i + 1]):
            out.append(f"{ln.strip()} / {lines[i + 1].strip()}")
    return out


def _allowed(line: str) -> str | None:
    """The allow-list text a flagged line holds (a source line may hold it inside a Python string), or None."""
    return next((a for a in ALLOW if a in line), None)


def _renders() -> dict[str, str]:
    spec = ProbeSpec("TpK", "TpK.t")
    probe = negation_probe.render_callback("TpK.t", None)
    return {
        "fingerprint type": fingerprint.render_fingerprint_callback(["TpK.t"], NONCE, mode="type",
                                                                    list_declared=True),
        "fingerprint value": fingerprint.render_fingerprint_callback(["TpK.t"], NONCE, mode="value"),
        "audit": closure_audit.render_audit_callback(closure_audit.AuditSpec(imports=("TpK",), targets=("TpK.t",)),
                                                     NONCE),
        "probe": probe,
        "probe witnessed": negation_probe.render_callback("TpK.t", WITNESS),
        "S3": vacuity_probes.render_callback("TpK.t", None),
        "S3 witnessed": vacuity_probes.render_callback("TpK.t", WITNESS),
        "replay": lean_replay.render_replay_script(["Mathlib"], ["TpK"], ["/trusted/lib/lean"], probe, NONCE,
                                                   ["/trusted/lib/lean", "/untrusted/build/lib/lean"],
                                                   allow_sorry=True, callback_takes_closure=True),
        "TELE callback": T.render_tele_callback("TpK.t"),
        "TELE section": T.render_tele_section("TpK.t", "Tele_1"),
        "composite": K.render_composite([AuditSection(AuditSpec(imports=("TpK",), targets=("TpK.t",)),
                                                      nonce="a" * 32),
                                         TieSection("0123456789abcdef"), FingerprintSection(["TpK.t"], nonce="f" * 32),
                                         ProbeSection(spec), S3Section(spec), T.TeleSection(spec)]),
    }


def test_the_source_scan_flags_exactly_the_allow_list():
    root = Path(telperion.__file__).resolve().parent
    got, stray = Counter(), []
    for p in sorted(root.rglob("*.py")):
        for line in flagged(p.read_text(encoding="utf-8")):
            a = _allowed(line)
            if a is None:
                stray.append(f"{p.relative_to(root)}: {line}")
            else:
                got[a] += 1
    assert not stray, stray
    assert dict(got) == {a: n for a, (n, _why) in ALLOW.items()}


def test_the_rendered_scan_flags_exactly_the_allow_list():
    seen, stray = set(), []
    for name, text in _renders().items():
        for line in flagged(text):
            if line in ALLOW:
                seen.add(line)
            else:
                stray.append(f"{name}: {line}")
    assert not stray, stray
    assert seen == set(ALLOW)


def test_every_allowed_line_says_why():
    assert all(len(why) > 40 for _n, why in ALLOW.values())


def test_the_scan_flags_the_lifted_forms():
    for bad in ("if !p && (← emptyData t bi) then", "if a || !(← b) then", "x <|> (← y)",
                "if a &&\n    (← b) then",
                "if a && f (← b) then", "if a || (<- b) then",
                # G7-8b: an arrow without its own parenthesis, on the operator's line or the next
                'a && s!"..{← x}.."', "a || f #[← x]", "x <|> g [← y]", "if a && (f x, ← y).1 then",
                "if a || f [<- b] then", "if a ||\n    f #[← b] then"):
        assert flagged(bad), bad
    for good in ("if (← isProp t) && b.hasLooseBVars then return true", "if ← c then", "let x := a && b",
                 "let y ← f a && b"):
        assert not flagged(good), good
