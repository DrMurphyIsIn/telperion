"""G7-7c (G7_7b_7c_NOTE v0.1 3494ffeb part 2; bb 110d815c, ruling ccc13985): the witness probe's function-equality
check in TelperionProbe.atomProblem runs its partial accessors and whnf only for an `Eq` with three arguments. In the
one-line form `if n == ``Eq && t.getAppNumArgs == 3 && (← whnf ...).isForall then`, Lean lifted the nested action
before the `if`, so it ran for every atom with an allowed head (`True` and `Nat.le` among them). These tests read the
rendered text; they check the words, and only Lean shows what runs (the run's rows W335t and W335n)."""
from __future__ import annotations

from telperion.checks import negation_probe

LIFTED = "if n == ``Eq && t.getAppNumArgs == 3 && (← whnf t.appFn!.appFn!.appArg!).isForall then"
GUARD = "if n == ``Eq && t.getAppNumArgs == 3 then"
CHECK = "if (← whnf t.appFn!.appFn!.appArg!).isForall then"
MESSAGE = 'return some s!"{what} `{← ppExpr t}` is a function equality (funext can hide an empty domain)"'


def _atom_problem(src: str) -> list[str]:
    i = src.index("def atomProblem (what : String) (t : Expr) : MetaM (Option String) := do")
    return src[i:].split("\n\n", 1)[0].splitlines()


def test_the_function_equality_check_is_two_nested_ifs_in_both_renders():
    for witness in (None, "⟨4, by norm_num⟩"):
        lines = [x.strip() for x in _atom_problem(negation_probe.render_callback("TpK.t", witness))]
        i = lines.index(GUARD)
        assert lines[i + 1:i + 3] == [CHECK, MESSAGE]


def test_the_lifted_form_is_gone():
    for witness in (None, "⟨4, by norm_num⟩"):
        assert LIFTED not in negation_probe.render_callback("TpK.t", witness)
