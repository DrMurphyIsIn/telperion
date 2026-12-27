"""The tie tactics (K-2, K2_SHEET v0.3 section 7, T-5): fixed Lean tactic texts that prove `main : stmt` from the
emitter's certificate, keyed by EMITTER CLASS NAME.

Each text is a `first | ... | ...` block whose only placeholder is `{cert}`, replaced by the validated full name of
the emitter's theorem (TelperionK.<name>.<theorem>, trust.names' rule) and nothing else. Every branch names the
certificate, so a branch that closes the statement uses it, and `attributed` (the certificate in main's closure)
reports what the proof used. A class with no entry cannot be tied: NOT_TIED (6) for that rung.

The branches cover the forms the emitters write today, by arity 0 to 3 (the section 9 corpus has 1 and 2):
- DirectPolya states `theorem t (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ <reduced form>`, so it is applied to the
  introduced symbols and hypotheses, and the reduced form is equated to R2's by `field_simp` then `ring`;
- SOS and RationalSOS state `∀ u v : ℝ, (0:ℝ) ≤ <polynomial>`, stronger than the statement, so they are applied to
  the symbols alone and the polynomials equated by `ring`.
- ConeFarkas states `∀ x : ℝ, (0:ℝ) ≤ <target>`, the SOS form, so it takes SOS's branches;
- ConstrainedSOS states `∀ x y : ℝ, (0:ℝ) ≤ g_1 → ... → (0:ℝ) ≤ p`; its branches apply the certificate to the
  symbols, then pass m = 0 to n hypotheses `(by assumption)`, so a constraint that is a coordinate's
  nonnegativity is met by R2's own `0 ≤ x` and any other is not tied.
These two are TIE_PATH_ONLY: no prove route reaches them; the EK2 L3 rows do.
Whether each closes each emitter's form is the K-2 block's measurement (A-4), reported before any text changes."""
from __future__ import annotations

from ..trust.names import check_name

PLACEHOLDER = "{cert}"


def _branches(args_for: dict[int, str], closers: tuple[str, ...]) -> str:
    lines = ["first"]
    for n in range(4):
        intro = " ".join([f"x{i}" for i in range(1, n + 1)] + [f"h{i}" for i in range(1, n + 1)])
        head = f"intro {intro}; " if n else ""
        cert = f"({PLACEHOLDER} {args_for[n]})" if n else PLACEHOLDER
        lines += [f"  | ({head}exact le_of_le_of_eq {cert} (by {c}))" for c in closers]
    return "\n".join(lines)


def _constrained_branches(closers: tuple[str, ...]) -> str:
    lines = ["first"]
    for n in range(1, 4):
        intro = " ".join([f"x{i}" for i in range(1, n + 1)] + [f"h{i}" for i in range(1, n + 1)])
        for m in range(n + 1):
            args = " ".join([_SYMBOLS[n]] + ["(by assumption)"] * m)
            lines += [f"  | (intro {intro}; exact le_of_le_of_eq ({PLACEHOLDER} {args}) (by {c}))" for c in closers]
    return "\n".join(lines)


_SYMBOLS = {n: " ".join(f"x{i}" for i in range(1, n + 1)) for n in range(4)}
_SYMBOLS_AND_HYPS = {n: " ".join([f"x{i}" for i in range(1, n + 1)] + [f"h{i}" for i in range(1, n + 1)])
                     for n in range(4)}

TIE_TACTICS: dict[str, str] = {
    "DirectPolyaEmitter": _branches(_SYMBOLS_AND_HYPS, ("field_simp <;> ring", "ring")),
    "SOSEmitter": _branches(_SYMBOLS, ("ring", "field_simp <;> ring")),
    "RationalSOSEmitter": _branches(_SYMBOLS, ("ring", "field_simp <;> ring")),
    "ConeFarkasEmitter": _branches(_SYMBOLS, ("ring", "field_simp <;> ring")),
    "ConstrainedSOSEmitter": _constrained_branches(("ring", "field_simp <;> ring")),
}
#: L3 batch 2 (bb f-2): the keys reached only by the EK2 L3 rows' RungEvent, with no prove route (routing.ROUTES).
TIE_PATH_ONLY: tuple[str, ...] = ("ConeFarkasEmitter", "ConstrainedSOSEmitter")


def tie_tactic(emitter_class: str, cert_name: str) -> str | None:
    """The tie tactic for `emitter_class` with `cert_name` substituted, or None when the class has no entry.
    `cert_name` must pass trust.names' rule (ValueError otherwise): it is the only text that enters the tactic."""
    check_name(cert_name)
    t = TIE_TACTICS.get(emitter_class)
    return None if t is None else t.replace(PLACEHOLDER, cert_name)
