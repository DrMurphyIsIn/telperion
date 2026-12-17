"""R1C C-2c: emit_* imports no certify; the certificate types, the construction guard, polya_certify with the cache
item's machinery and the fault count, and _dual_engine_check move from certify.py to a new side module,
certificates.py (O6's second half, the emit -> certify direction).

The note: arch/r2/r1c/C2C_NOTE_v0.1_scratch.md (8dc2dc4f) and its addendum (4fafeefc); bb's FIT (a736f0ba, c2c-1 to
c2c-6); the retake list (4250c573) and bb's ruling on it (e889bd47): Q-1 the parsing import, Q-2 eighteen names in ONE
item, Q-3 both globals in the new module only, and the frame's two reads made loud. Base: C-9's tip 0fb53118 (main
7c8fca3b with C-9). The src change is the GREEN; this file is written first, as the RED.

The rows:
- T-0: the pre-move copy of certify.py (tests/fixtures/r1c_c2c_premove/certify_at_0fb53118.py) and the type-hints
  record are md5-pinned; the copy is read by ast only, never imported or executed.
- I-1 the moved text, a row per name: each of the eighteen, from the first line of its leading comment block to its
  last line, byte-equal in the copy and in certificates.py.
- I-2 one object, two paths, a row per name: telperion.certify.X IS telperion.certificates.X for the fifteen that are
  not rebound globals. certify keeps NO attribute named _ACTIVE_CACHE, _FAULT_COUNT or _SOURCE_DIGEST (bb's Q-3 for
  the first two: a stale copy would be a second truth; the lane adds the third, rebound the same way by
  _certifier_digest). Inside certify(cache_dir=d) the moved polya_certify sees d, and after it (after a raise too)
  None. A planted fault inside certify(), serial and worker paths, is counted in certificates._FAULT_COUNT.
- The digest (bb's Q-2): the cache item's source digest over the moved functions equals the digest over the pinned
  copy's text, so no stored entry becomes a miss by the move alone; a control holds that the copy-slicing equals
  inspect.getsource on today's tree.
- The frame (bb's ruling, the silent risk made loud): with certificates' cache global set by a plant, the frame's
  check reports it; with certificates' count raised by a plant and not declared, the frame's verdict names the test;
  and each module the frame reads from DEFINES the attribute it reads, from that module's source (a standing guard,
  with its planted control), so the next move cannot blind it.
- c2c-1 and Q-1: certificates.py's module-level imports, pinned exactly; it imports neither certify nor any emit
  module, at any depth (the item's first row); from telperion it takes family and parsing at module level, cache and
  lift lazily; parsing imports nothing of the package at module level; typing.get_type_hints of each moved dataclass
  equals the record, through both paths.
- c2c-2, the one behaviour change ([BC]): the moved definitions' __module__ is telperion.certificates (pinned, not set
  by hand); each moved class round-trips through pickle; CertificationError's non-round-trip is pinned as it is.
- The layer rows: no emit* module imports telperion.certify at any depth, in any form, except ONE statement pinned by
  module, guard and names (Q-2 of the note): emit_algebraic_bracket's `from .certify import certify` inside `if
  __name__ == "__main__":`. Planted controls, each CAUGHT, and the exact exception passing. c2c-3: tests/test_layers.py
  names the new module's layer.

LIFETIME (bb's c2b-4 rule): the pinned copy, I-1's copy-reading rows and the digest's copy row retire in the one
retirement commit after C-2, C-2b and C-2c are on main; I-2, the frame rows, c2c-1, c2c-2 and the layer rows stay.

Note: `from telperion import certify` gives the FUNCTION; the modules are importlib.import_module("telperion.certify")
and importlib.import_module("telperion.certificates")."""
from __future__ import annotations

import ast
import hashlib
import importlib
import inspect
import json
import pathlib
import pickle
import sys
from pathlib import Path

import pytest
import sympy as sp

import r1c_c2c_hints as H

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
FIX = ROOT / "tests" / "fixtures" / "r1c_c2c_premove"
COPY = FIX / "certify_at_0fb53118.py"
COPY_MD5 = "e46f8a19db28404f0200bd148292e240"          # git show 0fb53118:src/telperion/certify.py | md5
RECORD = FIX / "type_hints_at_0fb53118.json"
RECORD_MD5 = "be350dd3d71e8535b3c8b8c338bb17f7"          # made at 0fb53118 (09:03:22Z), before the RED run
REBOUND = ("_ACTIVE_CACHE", "_FAULT_COUNT", "_SOURCE_DIGEST")           # module globals rebound by a `global` statement
MOVED_DEFS = ("CertificationError", "CertifierInconsistencyError", "PolyaCertificate", "BilinearDecomposition",
              "CertifiedInstance", "CertifiedFamily", "_Guard", "_construction_guard", "_ACTIVE_CACHE", "_FAULT_COUNT",
              "_SOURCE_DIGEST", "polya_certify", "_dual_engine_check", "polya_pair_certifies", "_polya_normal_form",
              "_is_int", "_stored_answer", "_certifier_digest")
SHARED = tuple(n for n in MOVED_DEFS if n not in REBOUND)              # certify keeps these names, as aliases
HOMED = tuple(n for n in SHARED if n != "_construction_guard")         # objects that carry a __module__
DIGESTED = ("_polya_normal_form", "polya_pair_certifies", "_stored_answer", "polya_certify")   # + lift.polya_lift
CERTIFICATES_TOP_LEVEL = {("__future__", ("annotations",)), ("dataclasses", ("dataclass",)), ("typing", ("Sequence",)),
                          ("sympy", ()), ("telperion.family", ("BoxAxis", "InequalityFamily")),
                          ("telperion.parsing", ("strict_expression", "strict_symbols"))}
CERTIFICATES_FROM_TELPERION = {"telperion.family", "telperion.parsing", "telperion.cache", "telperion.lift"}
EXCEPTION = ("emit_algebraic_bracket", "__main__", ("certify",))      # Q-2: module, guard, names, exactly


def certify_mod():
    return importlib.import_module("telperion.certify")


def certificates_mod():
    return importlib.import_module("telperion.certificates")


def _conftest():
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import conftest
    return conftest


def _family(target, name="C2c"):
    from telperion.family import GridSpec, InequalityFamily
    u = sp.Symbol("u", nonnegative=True)
    return InequalityFamily(name=name, symbols=(u,), grid=GridSpec([("a", [1, 2])]),
                            lean_name=lambda pt: f"{name.lower()}_a{pt['a']}", target=lambda pt: target(u, pt["a"]))


# ---------------------------------------------------------------- T-0 the pinned copy and the record
def test_T0_the_premove_copy_and_the_record_are_pinned():
    assert hashlib.md5(COPY.read_bytes()).hexdigest() == COPY_MD5
    assert hashlib.md5(RECORD.read_bytes()).hexdigest() == RECORD_MD5
    assert json.loads(RECORD.read_text(encoding="utf-8"))["made_at"].startswith("0fb53118")


# ---------------------------------------------------------------- I-1 the moved text, a row per name
def definition_source(text: str, name: str) -> str:
    """The source of the module-level def/class/assignment `name`, from the first line of the comment block directly
    above it (decorators included) to its last line."""
    lines = text.split("\n")
    for n in ast.parse(text).body:
        nm = getattr(n, "name", None)
        if nm is None and isinstance(n, ast.Assign):
            nm = next((t.id for t in n.targets if isinstance(t, ast.Name)), None)
        if nm is None and isinstance(n, ast.AnnAssign) and isinstance(n.target, ast.Name):
            nm = n.target.id
        if nm == name:
            first = (n.decorator_list[0].lineno if getattr(n, "decorator_list", None) else n.lineno) - 1
            while first > 0 and lines[first - 1].lstrip().startswith("#"):
                first -= 1
            return "\n".join(lines[first:n.end_lineno])
    raise LookupError(name)


@pytest.mark.parametrize("name", MOVED_DEFS)
def test_I1_the_moved_definition_is_byte_equal(name):
    want = definition_source(COPY.read_text(encoding="utf-8"), name)
    got = definition_source((SRC / "certificates.py").read_text(encoding="utf-8"), name)
    assert got == want


# ---------------------------------------------------------------- I-2 one object, two paths; the globals
@pytest.mark.parametrize("name", SHARED)
def test_I2_certify_and_certificates_hold_one_object(name):
    assert getattr(certify_mod(), name) is getattr(certificates_mod(), name)


@pytest.mark.parametrize("name", REBOUND)
def test_I2_certify_keeps_no_rebound_global_of_its_own(name):
    """bb's Q-3: the globals live in certificates and nowhere else; an alias in certify would be a stale copy."""
    assert not hasattr(certify_mod(), name), f"certify still has {name}"
    assert hasattr(certificates_mod(), name)


def test_I2_inside_certify_the_moved_polya_certify_sees_the_cache_and_after_it_none(tmp_path, monkeypatch):
    cert = certificates_mod()
    monkeypatch.setattr(cert, "_ACTIVE_CACHE", None)
    seen = []
    real = cert.polya_pair_certifies

    def spy(*a, **k):
        seen.append(getattr(cert._ACTIVE_CACHE, "dir", cert._ACTIVE_CACHE))
        return real(*a, **k)
    monkeypatch.setattr(cert, "polya_pair_certifies", spy)
    certify_mod().certify(_family(lambda u, a: (a + u) / (u + 2)), cache_dir=tmp_path / "c")
    assert seen and all(d is not None and Path(d) == tmp_path / "c" for d in seen), seen
    assert cert._ACTIVE_CACHE is None
    assert list((tmp_path / "c").glob("*.json"))                   # polya_certify wrote through the cache


def test_I2_after_certify_raises_the_cache_is_none(tmp_path, monkeypatch):
    cert = certificates_mod()
    monkeypatch.setattr(cert, "_ACTIVE_CACHE", None)
    with pytest.raises(cert.CertificationError):
        certify_mod().certify(_family(lambda u, a: u - 3, name="C2cRaise"), cache_dir=tmp_path / "c")
    assert cert._ACTIVE_CACHE is None


def test_I2_a_fault_inside_certify_is_counted_in_certificates(monkeypatch, certifier_fault_expected):
    cert = certificates_mod()
    monkeypatch.setattr(cert, "_ACTIVE_CACHE", None)
    monkeypatch.setattr(cert, "polya_pair_certifies", lambda *a, **k: False)
    before = cert._FAULT_COUNT
    with pytest.raises(cert.CertifierInconsistencyError):
        certify_mod().certify(_family(lambda u, a: a + u, name="C2cFault"))
    assert cert._FAULT_COUNT == before + 1


def test_I2_a_worker_s_fault_is_counted_in_certificates_by_the_parent(monkeypatch, certifier_fault_expected):
    import multiprocessing as mp
    try:
        mp.get_context("fork")
    except ValueError:
        pytest.skip("no fork context here: certify's worker path falls back to serial")
    cert = certificates_mod()
    monkeypatch.setattr(cert, "_ACTIVE_CACHE", None)
    monkeypatch.setattr(cert, "polya_pair_certifies", lambda *a, **k: False)   # inherited by the fork workers
    before = cert._FAULT_COUNT
    with pytest.raises(cert.CertifierInconsistencyError):
        certify_mod().certify(_family(lambda u, a: a + u, name="C2cWorker"), workers=2)
    assert cert._FAULT_COUNT >= before + 1


# ---------------------------------------------------------------- the digest (bb's Q-2)
def _getsource_slice(text: str, name: str) -> str:
    """What inspect.getsource gives for the top-level function `name` of `text`: its decorators and def to its last
    line, each line with its newline."""
    lines = text.splitlines(keepends=True)
    for n in ast.parse(text).body:
        if isinstance(n, ast.FunctionDef) and n.name == name:
            first = (n.decorator_list[0].lineno if n.decorator_list else n.lineno) - 1
            return "".join(lines[first:n.end_lineno])
    raise LookupError(name)


def test_digest_control_the_slice_equals_inspect_on_todays_certify():
    """The control for the row below: on today's tree, the slice of the live certify.py equals inspect.getsource of
    each function the digest reads. Read from the module that holds them (certify before the move, certificates
    after)."""
    home = certificates_mod() if (SRC / "certificates.py").exists() else certify_mod()
    text = Path(inspect.getsourcefile(home)).read_text(encoding="utf-8")
    for name in DIGESTED:
        assert _getsource_slice(text, name) == inspect.getsource(getattr(home, name)), name


def test_digest_is_equal_before_and_after_the_move():
    """The cache item's source digest over the MOVED functions equals the digest over the pinned copy's text (with
    lift.polya_lift, unchanged): a stored entry stays a hit through the move."""
    cert = certificates_mod()
    cache, lift = importlib.import_module("telperion.cache"), importlib.import_module("telperion.lift")
    after = cache.source_digest(*(getattr(cert, n) for n in DIGESTED), lift.polya_lift)
    text = COPY.read_text(encoding="utf-8")
    joined = "\x00".join([_getsource_slice(text, n) for n in DIGESTED] + [inspect.getsource(lift.polya_lift)])
    assert after == hashlib.sha256(joined.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------- the frame (bb's ruling: the silent risk made loud)
def test_F1_the_frame_reports_certificates_cache_global_left_set(monkeypatch, tmp_path):
    cf, cert = _conftest(), certificates_mod()
    cache = importlib.import_module("telperion.cache")
    monkeypatch.setattr(cert, "_ACTIVE_CACHE", None)
    assert cf.certify_cache_left_set() is None
    monkeypatch.setattr(cert, "_ACTIVE_CACHE", cache.DiskCache(tmp_path / "planted"))
    said = cf.certify_cache_left_set()
    monkeypatch.undo()                                              # nothing left set for the real frame
    assert said is not None and "certificates" in said and "planted" in said, said


def test_F2_the_frame_names_a_test_that_raised_certificates_count_undeclared(monkeypatch, request):
    cf, cert = _conftest(), certificates_mod()
    before = cf.certify_fault_count()
    monkeypatch.setattr(cert, "_FAULT_COUNT", cert._FAULT_COUNT + 1)
    rose = cf.certify_fault_count() - before
    monkeypatch.undo()                                              # the real frame sees no rise in this test
    assert rose == 1, "the frame's count does not read certificates._FAULT_COUNT"
    said = cf.certify_fault_frame_verdict(rose, cf.certifier_fault_declared(request), request.node.nodeid)
    assert said is not None and request.node.nodeid in said


_FRAME_READERS = ("certify_cache_left_set", "_certify_cache_frame", "certify_fault_count")


def frame_reads(conftest_text: str) -> set:
    """(function, module, attribute): for each of the frame's readers, the telperion module it reads from sys.modules
    and the global it reads there, by ast."""
    out = set()
    for fn in ast.parse(conftest_text).body:
        if isinstance(fn, ast.FunctionDef) and fn.name in _FRAME_READERS:
            consts = [c.value for c in ast.walk(fn) if isinstance(c, ast.Constant) and isinstance(c.value, str)]
            mods = {s for s in consts if s.startswith("telperion.") and " " not in s and "." in s}
            attrs = ({s for s in consts if s in REBOUND}
                     | {a.attr for a in ast.walk(fn) if isinstance(a, ast.Attribute) and a.attr in REBOUND})
            out |= {(fn.name, m, a) for m in mods for a in attrs}
    return out


def module_defines(src_root: Path, module: str, attr: str) -> bool:
    path = src_root / (module.split(".", 1)[1].replace(".", "/") + ".py")
    if not path.is_file():
        return False
    for n in ast.parse(path.read_text(encoding="utf-8")).body:
        tg = n.targets if isinstance(n, ast.Assign) else [n.target] if isinstance(n, ast.AnnAssign) else []
        if any(isinstance(t, ast.Name) and t.id == attr for t in tg):
            return True
    return False


def test_F3_each_module_the_frame_reads_defines_the_attribute_it_reads():
    """A STANDING guard (bb's ruling): it holds today (certify defines both) and after the move (certificates does);
    it fails on a tree where the globals moved and the frame did not."""
    reads = frame_reads((ROOT / "tests" / "conftest.py").read_text(encoding="utf-8"))
    assert {f for f, _, _ in reads} == set(_FRAME_READERS), reads
    assert {a for _, _, a in reads} == {"_ACTIVE_CACHE", "_FAULT_COUNT"}, reads
    bad = sorted(r for r in reads if not module_defines(SRC, r[1], r[2]))
    assert bad == [], bad


def test_F3_control_a_frame_reading_a_module_that_does_not_define_it_is_caught(tmp_path):
    (tmp_path / "telperion").mkdir()
    (tmp_path / "telperion" / "certify.py").write_text("X = 1\n", encoding="utf-8")
    (tmp_path / "telperion" / "certificates.py").write_text("_ACTIVE_CACHE = None\n_FAULT_COUNT = 0\n",
                                                           encoding="utf-8")
    stale = ('def certify_cache_left_set():\n    mod = sys.modules.get("telperion.certify")\n'
             '    return getattr(mod, "_ACTIVE_CACHE", None)\n')
    reads = frame_reads(stale)
    assert reads == {("certify_cache_left_set", "telperion.certify", "_ACTIVE_CACHE")}
    assert [r for r in reads if not module_defines(tmp_path / "telperion", r[1], r[2])] == list(reads)
    moved = stale.replace("telperion.certify", "telperion.certificates")
    assert [r for r in frame_reads(moved) if not module_defines(tmp_path / "telperion", r[1], r[2])] == []


# ---------------------------------------------------------------- c2c-1 and Q-1: the imports and the type hints
def _imports(path: Path, top_level_only: bool):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    nodes = tree.body if top_level_only else list(ast.walk(tree))
    for n in nodes:
        if isinstance(n, ast.ImportFrom):
            full = ("telperion." + (n.module or "")).rstrip(".") if n.level == 1 else (n.module or "")
            yield full, tuple(a.name for a in n.names)
        elif isinstance(n, ast.Import):
            for a in n.names:
                yield a.name, ()


def test_c2c_the_new_module_imports_neither_certify_nor_any_emit_module():
    """The item's first row (bb's ruling, Q-1): at any depth, lazy included, in every form: `from . import certify`
    names the module as an imported NAME (plant P7 of the GREEN found that form unseen), so module.name counts too."""
    mods = set()
    for m, names in _imports(SRC / "certificates.py", False):
        mods |= {m} | {f"{m}.{n}" for n in names}
    bad = sorted(m for m in mods if m == "telperion.certify" or m.startswith("telperion.emit"))
    assert bad == [], bad


def test_c2c1_certificates_module_level_imports_are_pinned():
    assert set(_imports(SRC / "certificates.py", True)) == CERTIFICATES_TOP_LEVEL


def test_c2c1_certificates_imports_from_telperion_only_family_parsing_cache_and_lift():
    tel = {m for m, _ in _imports(SRC / "certificates.py", False) if m.startswith("telperion")}
    assert tel <= CERTIFICATES_FROM_TELPERION, tel


def test_q1_parsing_imports_nothing_of_the_package_at_module_level():
    """A STANDING guard (bb's Q-1): the parsing module, which the new module imports at module level, brings no module
    of the package with it (its trust.names import is lazy). It holds today."""
    tel = sorted(m for m, _ in _imports(SRC / "parsing.py", True) if m.startswith("telperion"))
    assert tel == [], tel


@pytest.mark.parametrize("name", H.DATACLASSES)
def test_c2c1_type_hints_resolve_and_equal_the_record_through_certificates(name):
    rec = json.loads(RECORD.read_text(encoding="utf-8"))["hints"][name]
    assert H.hints(getattr(certificates_mod(), name)) == rec


@pytest.mark.parametrize("name", H.DATACLASSES)
def test_c2c1_type_hints_resolve_and_equal_the_record_through_certify(name):
    rec = json.loads(RECORD.read_text(encoding="utf-8"))["hints"][name]
    assert H.hints(getattr(certify_mod(), name)) == rec


# ---------------------------------------------------------------- c2c-2 the [BC]: the home module; pickle
@pytest.mark.parametrize("name", HOMED)
def test_c2c2_the_moved_definition_lives_in_certificates(name):
    assert getattr(certify_mod(), name).__module__ == "telperion.certificates"


def _instances(c):
    u = sp.Symbol("u", nonnegative=True)
    from telperion.family import BoxAxis
    poly = c.PolyaCertificate(expr=1 + u, numerator=1 + u, denominator=sp.Integer(1))
    box = BoxAxis(symbol=sp.Symbol("q"), lo=sp.Integer(0), hi=sp.Integer(1))
    out = {"CertificationError": c.CertificationError([({"a": 1}, "refused")]),
           "PolyaCertificate": poly,
           "CertifiedInstance": c.CertifiedInstance(point={"a": 1}, lean_name="n", corners=(poly,)),
           "BilinearDecomposition": c.BilinearDecomposition(c1=u, c2=u, c3=u, c4=u, q_axis=box, r_axis=box)}
    guard = c._construction_guard
    guard.open = True
    try:
        out["CertifiedFamily"] = c.CertifiedFamily(family=None, instances=(out["CertifiedInstance"],), checks_passed=1)
    finally:
        guard.open = False
    return out


@pytest.mark.parametrize("name", ["PolyaCertificate", "BilinearDecomposition", "CertifiedInstance",
                                  "CertifiedFamily"])
def test_c2c2_each_moved_class_round_trips_through_pickle(name):
    x = _instances(certify_mod())[name]
    y = pickle.loads(pickle.dumps(x))
    assert type(y) is type(x) and y == x


def test_c2c2_the_inconsistency_error_round_trips_through_pickle():
    x = certify_mod().CertifierInconsistencyError("a fault of the tool")
    y = pickle.loads(pickle.dumps(x))
    assert type(y) is type(x) and y.args == x.args


def test_c2c2_certification_error_does_not_round_trip_today_and_still_does_not():
    """Measured at the first RED (b35a1155): CertificationError passes only its message to Exception.__init__, so
    unpickling calls CertificationError(message) and its loop unpacks a string. Not the move's to fix (a __reduce__ is
    a behaviour change); this row pins that the move leaves it exactly so (bb's Q-A)."""
    x = _instances(certify_mod())["CertificationError"]
    blob = pickle.dumps(x)
    with pytest.raises(ValueError, match="not enough values to unpack"):
        pickle.loads(blob)


# ---------------------------------------------------------------- the layer rows (Q-2 of the note, c2c-3)
def certify_reaches(root: Path) -> list[str]:
    """Every import of telperion.certify from an emit* module under `root` (a src/telperion folder), in any form and
    at any depth, except the ONE pinned statement of Q-2."""
    out = []
    for f in sorted(root.glob("emit*.py")):
        tree = ast.parse(f.read_text(encoding="utf-8"))

        def visit(node, guard):
            for child in ast.iter_child_nodes(node):
                g = guard
                if isinstance(child, ast.If) and "__main__" in ast.unparse(child.test):
                    g = "__main__"
                hit = None
                if isinstance(child, ast.ImportFrom):
                    full = ("telperion." + (child.module or "")).rstrip(".") if child.level == 1 else (child.module or "")
                    names = tuple(a.name for a in child.names)
                    if full == "telperion.certify":
                        hit = names
                    elif full == "telperion" and "certify" in names:
                        hit = ("<module certify>",)
                elif isinstance(child, ast.Import):
                    if any(a.name == "telperion.certify" for a in child.names):
                        hit = ("<import telperion.certify>",)
                if hit is not None and (f.stem, g, hit) != EXCEPTION:
                    out.append(f"{f.name}:{child.lineno} {g or 'any'} {hit}")
                visit(child, g)
        visit(tree, None)
    return out


def test_L_no_emit_module_imports_certify_but_the_pinned_one():
    bad = certify_reaches(SRC)
    assert bad == [], f"{len(bad)} imports of certify from emit modules, e.g. {bad[:3]}"


GOOD = "from .certificates import CertifiedInstance\n"
L_PLANTS = {"module-level": "from .certify import CertifiedInstance\n",
            "lazy": "def f():\n    from .certify import polya_certify\n    return polya_certify\n",
            "try-fallback": "try:\n    from .certificates import CertifiedInstance\nexcept ImportError:\n"
                            "    from telperion.certify import CertifiedInstance\n",
            "main-in-another-module": "if __name__ == '__main__':\n    from .certify import certify\n",
            "package-attribute": "def f():\n    from telperion import certify\n    return certify\n",
            "import-statement": "import telperion.certify\n"}


def test_L_control_the_pinned_exception_alone_passes(tmp_path):
    (tmp_path / "emit_algebraic_bracket.py").write_text(GOOD + "if __name__ == '__main__':\n"
                                                         "    from .certify import certify\n")
    (tmp_path / "emit_x.py").write_text(GOOD)
    assert certify_reaches(tmp_path) == []


@pytest.mark.parametrize("plant", sorted(L_PLANTS))
def test_L_control_a_planted_reach_is_caught(tmp_path, plant):
    (tmp_path / "emit_x.py").write_text(GOOD + L_PLANTS[plant])
    assert certify_reaches(tmp_path) != []


def test_L_control_the_exception_with_another_name_is_caught(tmp_path):
    (tmp_path / "emit_algebraic_bracket.py").write_text("if __name__ == '__main__':\n"
                                                         "    from .certify import certify, CertifiedInstance\n")
    assert certify_reaches(tmp_path) != []


def test_c2c3_test_layers_names_the_new_modules_layer():
    import test_layers
    assert "certificates" in test_layers._BANNED
    assert {"certify", "routing", "checks", "kernel"} <= set(test_layers._BANNED["certificates"])
