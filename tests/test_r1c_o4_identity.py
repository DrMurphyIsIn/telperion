"""R1C C-1 (O4; KERNEL_BRIDGE_ARCH v0.3 line 56 and line 125): statement identity collapsed into kernel/identity.py.

The plan is arch/r2/r1c/C1_O4_NOTE_v0.1_scratch.md. kernel/identity.py holds:
- the KERNEL tie, moved verbatim from kernel/sections.py (sections and verdict import it from there);
- the SYNTACTIC CROSS-CHECKS, moved from statement_match.py and signature_gate.py. The three that run Lean take the
  runner as a keyword (`run`, and `splice` for check_signatures), so identity imports neither verify nor
  negative_control.
The old modules stay as aliases. Each pure name is identity's object. Each Lean-running function is a wrapper that
passes the dev-loop runner, read from its own module at call time. The fingerprint and frozen ties are named in
identity's docstring and stay where they are.

Rows I-1 to I-5 run on fakes, with no Lean. The pre-move references are the three files at 2fabd91a, copied into
tests/fixtures/r1c_o4_premove and md5-pinned, as K-1's moves test does. Each row imports the new module inside its
own test, so a missing module fails that row alone."""
from __future__ import annotations

import ast
import hashlib
from dataclasses import dataclass, field
from pathlib import Path

import pytest
from telperion.confine import InputKind  # B-2a: the kind of each call's text (RED v0.4 section 3)

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
PRE = ROOT / "tests" / "fixtures" / "r1c_o4_premove"
PRE_MD5 = {"sections_at_2fabd91a.py": "2d0be8f8763a857d8be9eb066b6bad0a",
           "statement_match_at_2fabd91a.py": "c699c4680421b26e1a2ba0e9c6a92157",
           "signature_gate_at_2fabd91a.py": "ffbc17f653c60906afbfd002d445c667"}
TIE_NAMES = ("_TIE_CALLBACK", "_TIE_RE", "TieResult", "_name_data", "render_tie_callback", "parse_tie")
SM_PURE = ("StatementMatchResult", "statement_match_example", "_safe")
SG_PURE = ("forall_type", "sig_guard_name", "build_sig_guards", "SignatureMatch", "SignatureResult")
RUNNERS = ("statement_match_check", "def_identity_check", "check_signatures")


def _I():
    from telperion.kernel import identity
    return identity


# ---------------------------------------------------------------- fakes: a Lean runner that records its calls
@dataclass
class FakeResult:
    okay: bool
    axioms_clean: bool = True
    errors: list = field(default_factory=list)


class FakeRun:
    """A stand-in for verify_lean: answers by a rule on the body text; records every call."""

    def __init__(self, ok=lambda body, kw: True, clean=True):
        self.ok, self.clean, self.calls = ok, clean, []

    def __call__(self, body, **kw):
        self.calls.append((body, kw))
        good = self.ok(body, kw)
        return FakeResult(okay=good, axioms_clean=self.clean, errors=[] if good else ["type mismatch"])


def _splice(content, prelude):
    return (prelude + "\n" + content) if prelude else content


# ---------------------------------------------------------------- I-1: the API
def test_I1_identity_holds_the_kernel_tie_and_the_cross_checks_by_name():
    I = _I()
    for n in TIE_NAMES + SM_PURE + SG_PURE + RUNNERS:
        assert hasattr(I, n), n


def test_I1_the_docstring_names_the_three_ties_and_the_syntactic_cross_check():
    doc = _I().__doc__ or ""
    for w in ("kernel tie", "fingerprint tie", "frozen tie", "syntactic cross-check", "checks/fingerprint",
              "missions/process"):
        assert w in doc, w


@pytest.mark.parametrize("fn", RUNNERS)
def test_I1_each_lean_running_check_takes_its_runner_as_a_keyword(fn):
    import inspect
    params = inspect.signature(getattr(_I(), fn)).parameters
    assert params["run"].kind is inspect.Parameter.KEYWORD_ONLY and params["run"].default is inspect.Parameter.empty
    if fn == "check_signatures":
        assert params["splice"].kind is inspect.Parameter.KEYWORD_ONLY


# ---------------------------------------------------------------- I-2: the cross-checks with an injected runner
def test_I2_check_signatures_returns_early_when_the_base_does_not_compile():
    run = FakeRun(ok=lambda body, kw: False)
    r = _I().check_signatures("theorem foo : P := by sorry", env_dir="/nonexistent", expected={"foo": "P"},
                              run=run, splice=_splice)
    assert (r.okay, r.all_match, r.matches["foo"].matches, len(run.calls)) == (False, False, None, 1)


def test_I2_check_signatures_all_match_on_the_fast_path():
    run = FakeRun()
    r = _I().check_signatures("theorem foo : P := p", env_dir="/e", expected={"foo": "P", "bar": "Q"}, run=run,
                              splice=_splice, prelude="-- pre")
    assert r.okay and r.all_match and len(run.calls) == 2
    assert run.calls[0][0].startswith("-- pre") and "theorem foo__sig_guard : P := foo" in run.calls[1][0]


def test_I2_check_signatures_attributes_one_mismatch():
    run = FakeRun(ok=lambda body, kw: "bar__sig_guard" not in body)
    r = _I().check_signatures("x", env_dir="/e", expected={"foo": "P", "bar": "Q"}, run=run, splice=_splice)
    assert not r.okay and not r.all_match
    assert r.matches["foo"].matches is True and r.matches["bar"].matches is False
    assert r.detail == "signature MISMATCH on: bar" and len(run.calls) == 4


def test_I2_statement_match_check_batched_then_per_decl():
    I = _I()
    run = FakeRun()
    r = I.statement_match_check({"a.b": "P", "c": "Q"}, env_dir="/e", run=run)
    assert r.all_match and r.matched == ["a.b", "c"] and len(run.calls) == 1
    run2 = FakeRun(ok=lambda body, kw: "@c\n" not in body)
    r2 = I.statement_match_check({"a.b": "P", "c": "Q"}, env_dir="/e", run=run2)
    assert not r2.all_match and r2.matched == ["a.b"] and list(r2.mismatched) == ["c"] and len(run2.calls) == 3
    assert "theorem __sigmatch_0_a_b : P := @a.b" in run2.calls[1][0]


def test_I2_def_identity_check_writes_the_iff_rfl_example():
    run = FakeRun()
    ok, err = _I().def_identity_check("foo", "(x : ℝ)", "0 ≤ x", env_dir="/e", run=run)
    assert ok and err is None
    assert run.calls[0][0].endswith("example (x : ℝ) : foo x ↔ (0 ≤ x) := Iff.rfl\n")


# ---------------------------------------------------------------- I-3: the aliases
@pytest.mark.parametrize("mod,names", [("statement_match", SM_PURE), ("signature_gate", SG_PURE)])
def test_I3_each_pure_old_name_is_identitys_object(mod, names):
    import importlib
    I, m = _I(), importlib.import_module(f"telperion.{mod}")
    for n in names:
        assert getattr(m, n) is getattr(I, n), (mod, n)


def test_I3_kernel_sections_tie_names_are_identitys_objects():
    from telperion.kernel import sections
    I = _I()
    for n in TIE_NAMES:
        assert getattr(sections, n) is getattr(I, n), n


def test_I3_signature_gate_keeps_its_runner_names():
    import telperion.negative_control as nc
    import telperion.verify as v
    from telperion import signature_gate as SG
    assert SG.verify_lean is v.verify_lean and SG.VerifyResult is v.VerifyResult
    assert SG._splice_prelude is nc._splice_prelude
    assert SG.check_signatures is not _I().check_signatures      # a wrapper binding the dev-loop runner


def test_I3_signature_gate_wrapper_reads_its_runner_at_call_time(monkeypatch):
    from telperion import signature_gate as SG
    run = FakeRun()
    monkeypatch.setattr(SG, "verify_lean", run)
    r = SG.check_signatures("theorem foo : P := p", env_dir="/e", expected={"foo": "P"}, input_kind=InputKind.OWN)
    assert r.okay and len(run.calls) == 2


def test_I3_statement_match_wrappers_reach_identity_with_the_dev_loop_runner(monkeypatch):
    import telperion.verify as v
    from telperion import statement_match as SM
    run = FakeRun()
    monkeypatch.setattr(v, "verify_lean", run)
    r = SM.statement_match_check({"x": "P"}, env_dir="/e", input_kind=InputKind.OWN)
    ok, err = SM.def_identity_check("foo", "", "P", env_dir="/e", input_kind=InputKind.OWN)
    assert r.all_match and ok and err is None and len(run.calls) == 2
    assert SM.statement_match_check is not _I().statement_match_check


def test_I3_the_package_exports_are_the_alias_modules_objects():
    import telperion
    from telperion import signature_gate as SG
    from telperion import statement_match as SM
    I = _I()
    for n in ("StatementMatchResult", "statement_match_check", "def_identity_check"):
        assert getattr(telperion, n) is getattr(SM, n), n
    for n in ("SignatureMatch", "SignatureResult", "build_sig_guards", "check_signatures", "forall_type",
              "sig_guard_name"):
        assert getattr(telperion, n) is getattr(SG, n), n
    assert telperion.forall_type is I.forall_type and telperion.StatementMatchResult is I.StatementMatchResult


# ---------------------------------------------------------------- I-4: the moves are verbatim
def test_I4_the_premove_references_are_pinned():
    for name, md5 in PRE_MD5.items():
        assert hashlib.md5((PRE / name).read_bytes()).hexdigest() == md5, name


def _defs(path: Path) -> dict:
    out = {}
    for node in ast.parse(path.read_text(encoding="utf-8")).body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            out[node.name] = node
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            out[node.targets[0].id] = node
    return out


class _Runner(ast.NodeTransformer):
    """The one documented change to a Lean-running check: verify_lean -> run, _splice_prelude -> splice, and the
    function-level `from .verify import verify_lean` gone."""

    def visit_Name(self, node):
        node.id = {"verify_lean": "run", "_splice_prelude": "splice"}.get(node.id, node.id)
        return node

    def visit_ImportFrom(self, node):
        return None if node.module == "verify" else node


def _body(node) -> str:
    return ast.dump(ast.Module(body=node.body, type_ignores=[]), include_attributes=False)


@pytest.mark.parametrize("pre,names", [("sections_at_2fabd91a.py", TIE_NAMES),
                                       ("statement_match_at_2fabd91a.py", SM_PURE),
                                       ("signature_gate_at_2fabd91a.py", SG_PURE)])
def test_I4_each_moved_pure_definition_is_the_premove_one(pre, names):
    old, new = _defs(PRE / pre), _defs(SRC / "kernel" / "identity.py")
    for n in names:
        assert n in new, n
        assert ast.dump(old[n], include_attributes=False) == ast.dump(new[n], include_attributes=False), n


@pytest.mark.parametrize("pre,name", [("statement_match_at_2fabd91a.py", "statement_match_check"),
                                      ("statement_match_at_2fabd91a.py", "def_identity_check"),
                                      ("signature_gate_at_2fabd91a.py", "check_signatures")])
def test_I4_each_lean_running_check_is_the_premove_one_but_for_its_runner(pre, name):
    old, new = _defs(PRE / pre)[name], _defs(SRC / "kernel" / "identity.py")[name]
    assert _body(_Runner().visit(old)) == _body(new), name
    old_args = [a.arg for a in old.args.args + old.args.kwonlyargs]
    new_args = [a.arg for a in new.args.args + new.args.kwonlyargs]
    assert [a for a in new_args if a not in ("run", "splice")] == old_args, name


# ---------------------------------------------------------------- I-5: the layer rows
def _imports(path: Path, mod: str | None = None) -> set:
    """Every module `path` imports (lazy imports included), relative imports resolved; `mod` is its own name."""
    mod = mod or ".".join(path.relative_to(SRC.parent).with_suffix("").parts)
    pkg = mod.rsplit(".", 1)[0]
    out = set()
    for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(node, ast.ImportFrom):
            if node.level:
                base = pkg.split(".")[: len(pkg.split(".")) - (node.level - 1)]
                full = ".".join(base + ([node.module] if node.module else []))
            else:
                full = node.module or ""
            out.add(full)
            out.update(f"{full}.{a.name}" for a in node.names)
        elif isinstance(node, ast.Import):
            out.update(a.name for a in node.names)
    return out


def test_I5_no_kernel_module_imports_the_old_modules():
    bad = {str(p.relative_to(SRC)): sorted(m for m in _imports(p)
                                           if m in ("telperion.statement_match", "telperion.signature_gate"))
           for p in sorted((SRC / "kernel").glob("*.py"))}
    assert {k: v for k, v in bad.items() if v} == {}


def test_I5_sections_and_verdict_take_the_tie_from_identity():
    for f in ("sections.py", "verdict.py"):
        assert "telperion.kernel.identity" in _imports(SRC / "kernel" / f), f


def test_I5_identity_imports_only_the_stdlib_and_checks_trust_kernel():
    mods = {m for m in _imports(SRC / "kernel" / "identity.py") if m.split(".")[0] == "telperion"}
    bad = sorted(m for m in mods if not m.startswith(("telperion.checks", "telperion.trust", "telperion.kernel")))
    assert bad == [], bad
    assert not any(m.startswith(("telperion.verify", "telperion.negative_control")) for m in mods)


@pytest.mark.parametrize("line,old", [("def f():\n    from telperion import signature_gate\n", "telperion.signature_gate"),
                                      ("from ..statement_match import _safe\n", "telperion.statement_match"),
                                      ("import telperion.signature_gate\n", "telperion.signature_gate")],
                         ids=["lazy-absolute", "relative", "plain-import"])
def test_I5_control_the_import_reader_sees_a_planted_old_import(tmp_path, line, old):
    f = tmp_path / "planted.py"
    f.write_text(line, encoding="utf-8")
    assert old in _imports(f, "telperion.kernel.planted")


# ---------------------------------------------------------------- I-6 (bb's review c9728f76, Q-1): the two ties left
# where they are compare checks/fingerprint output by PLAIN equality, with no normalization of their own (a source
# read). identity.py's docstring says so; a later normalization there fails this row.
_NORMALIZERS = {"lower", "upper", "casefold", "strip", "lstrip", "rstrip", "replace", "encode", "decode", "str",
                "int", "bytes", "format"}


def tie_compares(text: str, scope_fn: str | None, words: tuple) -> list:
    """(line, source) of every == or != comparison in `text` (or in its function `scope_fn`) that mentions a word."""
    tree = ast.parse(text)
    scope = tree if scope_fn is None else next(n for n in ast.walk(tree)
                                               if isinstance(n, ast.FunctionDef) and n.name == scope_fn)
    out = []
    for node in ast.walk(scope):
        if isinstance(node, ast.Compare) and any(isinstance(o, (ast.Eq, ast.NotEq)) for o in node.ops):
            seg = ast.get_source_segment(text, node)
            if any(w in seg for w in words):
                out.append((node.lineno, seg, node))
    return out


def normalized(node) -> list:
    """The normalizing calls inside a comparison: a method or builtin of _NORMALIZERS applied to an operand."""
    bad = []
    for sub in ast.walk(node):
        if isinstance(sub, ast.Call):
            f = sub.func
            name = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else None
            if name in _NORMALIZERS:
                bad.append(name)
    return bad


def test_I6_islands_fingerprint_ties_are_plain_equality():
    found = tie_compares((SRC / "islands.py").read_text(encoding="utf-8"), None, ("fingerprint",))
    assert len(found) >= 2, found
    assert [(ln, seg) for ln, seg, node in found if normalized(node)] == []


def test_I6_missions_frozen_tie_is_plain_equality():
    found = tie_compares((SRC / "missions" / "process.py").read_text(encoding="utf-8"),
                         "statement_fingerprint_problem", ("fingerprint", "frozen"))
    assert any("frozen" in seg and "fingerprint" in seg for _ln, seg, _n in found), found
    assert [(ln, seg) for ln, seg, node in found if normalized(node)] == []


@pytest.mark.parametrize("planted", ["a.fingerprint.lower() != b", "str(fingerprint) != frozen",
                                     "fingerprint.strip() == frozen"], ids=["lower", "str", "strip"])
def test_I6_control_the_read_catches_a_planted_normalization(planted):
    found = tie_compares(f"def f(fingerprint, frozen, a, b):\n    return {planted}\n", "f", ("fingerprint",))
    assert len(found) == 1 and normalized(found[0][2])
