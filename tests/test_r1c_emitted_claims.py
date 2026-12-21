"""Claims INSIDE emitted Lean (R1C, an F-1 item, tier 1; bb's ruling e4be50a6, class 7385f079 and review 217b7512;
EMITTED_CLAIMS_NOTE v0.2). bb's rule: an emitted file may say what it IS and how to check it; it may NOT say that it,
or its source, HAS BEEN checked. The honest line is the model: "Lean text emitted, NOT kernel-checked (compile it with
Lean to check it)". v0.2 takes in bb's read of the first RED's STOP (437fc7e4).

The rule, applied to each emitted LINE:
- A KERNEL or CI word (kernel-green, kernel-checked, kernel-proved, in-kernel, axiom-clean, green, CI-compiled, CI job,
  a token ending in -compiles) fails unless it is negated ("NOT kernel-checked"), or the line is an exception with its
  reason. No owner phrase clears it (bb's e-1).
- A GENERATOR word (certified, verified) fails unless it is negated, or the line holds an OWNER phrase that says whose
  check it was ("by the generator", "the generator's", "at certification", "before emission", "pre-emission",
  "in Python", "when this file is built", "a hypothesis here", "a hypothesis of this file"), or the line is an
  exception.
- A PROVENANCE word (copied, ported, adapted, verbatim) fails unless the line is an exception. Where a text came from
  may stay, and each such line is named here with its reason.
- A VERSION (`v4.` and a digit, or "Mathlib" and a commit) fails unless its paragraph holds the line that says the
  version is "not a record of a build". No exception clears a version.
- An exception clears the kernel, generator and provenance words of its line; the three entries for the corrected
  H1-H3 lines (PROVENANCE_ONLY) clear the provenance word only (bb, R-247).

Rows:
- ROW S, the SOURCE strings. It reads every string literal that is not a docstring, in every module that defines an
  Emitter subclass (found by the syntax tree), every module C-9's GATED and ASSEMBLED tables name (read from
  tests/test_r1c_o12_gated_text.py when the test runs), every module with a class method named `lean` (C-9's
  name net counts `lean` as a writer name; bb, D1), negctrl_adapters/, trust/claims.py, lean.py, provenance.py and
  kernel/assemble.py. A walk adds, in every other module, each module-level name ending PRELUDE, PREAMBLE or _CORE,
  and each assigned from gated_text(...). It leaves out missions/ and checks/ (checker-side, by the ruling), kernel/
  but assemble.py, and Python messages: a literal inside a `raise` or an `assert`, or an argument of `_refuse`,
  `print`, a logging call or `warnings.warn`. By rule it also leaves out a negative-control adapter's `label=` (the
  harness's description of the control, never written into Lean; bb, D7), and by name the console text listed in
  CONSOLE_TEXT (bb, D6). Adjacent literals of one expression (an implicit concatenation, or a chain of `+`) are
  joined, then split at their newlines into emitted lines. A finding names the source line where its word stands.
- ROW O, the sample outputs. Each negative-control adapter writes its true and its forged twin in-process (Python
  only, no Lean), as the census corpus made them. The committed example files an emitter writes are read as they are:
  each that starts with an emit() header, and the prelude files named below. The other .lean files under examples/
  are hand-written and outside this item (emitted Lean): closure_audit's seven, hermitian_moment's nine (RHLinalg and
  its guard), the AxiomGuard files of gram_inertia, mobius_tangent_cell and scaled_interval_eval, bernoulli's
  BernoulliChallenge and typed_cavity_induction's TypedCavityInductionRandic. They are the public-claims item's
  (bb), later.
- LIVENESS. Row S reads at least 150 Emitter modules and finds the two model lines as lines that pass; it reads
  matching_free_energy.py by the `lean`-method rule; it finds each exception's words in its own file, and each
  console-text entry's function. Row O writes at least 100 twins, finds the honest line in them, and reads the
  example files.
- CONTROLS on planted strings.

Limits (what the rows cannot see): a claim in words outside the closed lists; a string built at run time from pieces
none of which holds the word; a word split across two literals that are not one expression; Lean a module writes from
data files; a Lean string placed where Python reads it as a docstring; hand-written example files; for Row O, the
branches no adapter exercises (Row S reads those). An exception's words must stand on ONE line of the source and of
every output that holds the line: an emitter that wraps its text can split them (bb, D8/D9). No exception's words
hold a version (bb, R-247): an exception never clears a version, and the row checks that no entry is written as if it
could."""
from __future__ import annotations

import ast
import functools
import io
import re
import tokenize
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "telperion"
C9 = ROOT / "tests" / "test_r1c_o12_gated_text.py"

_W = r"(?<![A-Za-z0-9_])"
_E = r"(?![A-Za-z0-9_])"
KERNEL = re.compile(_W + r"(?:kernel-green|kernel-checked|kernel-proved|in-kernel|axiom[- ]clean|CI-compiled|CI job|"
                    r"green|[a-z0-9]+(?:-[a-z0-9]+)*-compiles)" + _E, re.IGNORECASE)
GENERATOR = re.compile(_W + r"(?:certified|verified)" + _E, re.IGNORECASE)
PROVENANCE = re.compile(_W + r"(?:copied|ported|adapted|verbatim)" + _E, re.IGNORECASE)
VERSION = re.compile(r"(?<![A-Za-z0-9_.])v4\.\d+|" + _W + r"Mathlib\s+(?=[0-9a-f]*\d)(?=[0-9a-f]*[a-f])[0-9a-f]{7,40}"
                     + _E)
NEGATED = re.compile(r"\bnot\s+$", re.IGNORECASE)
OWNERS = ("by the generator", "the generator's", "at certification", "before emission", "pre-emission", "in python",
          "when this file is built", "a hypothesis here", "a hypothesis of this file")
VERSION_LINE = "not a record of a build"

#: The lines that STAY, each with its reason: (id, file under src/telperion, words of the line, reason). An entry
#: clears the kernel, generator and provenance words of a line holding its words (in Row S, a line of its own file);
#: it never clears a version.
_LICENCE = "a licence notice (Apache-2.0): an obligation; it says where the text came from and claims no check (bb (3))"
_PROV = "provenance: where the text came from; it claims no check (bb's class (3))"
EXCEPTIONS = [
    ("E1", "emit_pe_duality.py", "(Copied verbatim from KnapsackSOS.Duality.support_single_add.)", _PROV),
    ("E2", "emit_pe_duality.py", "(Copied from Xor3Duality.oddSet, generalized in N.)", _PROV),
    ("E3", "emit_pe_duality.py", "(Copied from Xor3Duality.oddSet_add.)", _PROV),
    ("E4", "emit_pe_duality.py", "(Copied from Xor3Duality.oddSet_add_two.)", _PROV),
    ("E5", "emit_pe_duality.py", "Copied from Xor3Duality.pe3_bool_kill.", _PROV),
    ("E6", "emit_bohr_mollerup_gamma_ratio.py", "emitter.  Ported from the", _PROV),
    ("E7", "emit_nat_root_bracket_table.py", "Ported from the hand-built CN-1 formalization (", _PROV),
    ("E8", "emit_interval_gram_inertia.py", "Built on the ported RHLinalg block (Apache-2.0,",
     _PROV + "; also " + _LICENCE),
    ("E9", "emit_scaled_interval_eval.py", "math` Lean library (Apache-2.0),", _PROV + "; also " + _LICENCE),
    ("E10", "emit_twofreq_offline.py", "quasicrystal island), VERBATIM", _PROV),
    ("E11", "emit_logderiv_region.py", "ported from `dlvp_core_estimate` with the three", _PROV),
    ("E12", "emit_logderiv_region.py", "Ported verbatim from the", _PROV),
    ("E13", "emit_pe_duality.py", "(Copied verbatim from KnapsackSOS.Duality.SOSRefutation, in a project",
     _PROV + "; H1 as corrected by this item: the provenance word only (bb, R-247)"),
    ("E14", "emit_pe_duality.py", "(Copied verbatim from KnapsackSOS.Duality.no_refutation, in a project",
     _PROV + "; H2 as corrected by this item: the provenance word only (bb, R-247)"),
    ("E15", "emit_quadratic_order_root_table.py", "from the CN-1 formalization of the",
     _PROV + "; H3 as corrected by this item: the provenance word only; its versions are cleared by the inserted "
     "version line (S-3), never by this entry (bb, R-247)"),
    ("L1", "emit_coefficient_mass.py", "-- l1-coefficient sup-envelope, ported from", _LICENCE),
    ("L2", "emit_continuous_barrier.py", "-- Open-closed continuity bootstrap, ported from", _LICENCE),
    ("L3", "emit_finite_prefix_absorption.py", "-- Finite-prefix absorption, ported from", _LICENCE),
    ("L4", "emit_gevrey_majorant.py", "-- Gevrey-2 factorial-majorant calculus, ported from", _LICENCE),
    ("L5", "emit_logconvex_interp.py", "-- Zero-tolerant log-convexity interpolation, ported from", _LICENCE),
    ("L6", "emit_low_order_tail.py", "-- Low-order + geometric-tail hybrid certificate, ported from", _LICENCE),
    ("L7", "emit_regular_word.py", "-- Forbidden-factor word-grammar counting invariant, ported from", _LICENCE),
    ("L8", "emit_twopoint_moment.py", "-- Two-point moment-feasibility calculus, ported from", _LICENCE),
    ("L9", "emit_comparability_envelope.py", "-- Comparability/Lipschitz envelope atoms, ported (genericized) from",
     _LICENCE),
    ("L10", "emit_partition_composition.py", "partition bound, ported verbatim from", _LICENCE),
    ("L11", "emit_discrete_moment.py", "-- Discrete-sum moment atoms, ported (genericized) from", _LICENCE),
    ("L12", "emit_two_row_solve.py", "-- 2x2 solution-entry bound, ported (Rmax-generalized from the fixed e) from",
     _LICENCE),
    ("L13", "emit_ratio_telescope.py", "-- Ratio-recurrence telescoping atoms, ported (genericized from their concrete",
     _LICENCE),
    ("L14", "emit_graded_convolution.py",
     "-- Graded-convolution endpoint calculus, ported (truncation-genericized) from", _LICENCE),
    ("L15", "emit_power_tower.py", "-- Power-tower recurrence closure, ported (capstone genericized to an abstract",
     _LICENCE),
    ("L16", "emit_eventual_threshold.py", "coefficient ratio(s).  Ported/genericized from", _LICENCE),
    ("L17", "emit_poly_exp_absorption.py", "gives the source's 64).  Ported/generalized from", _LICENCE),
    ("L18", "emit_poly_geom_closure.py", "-- Ported/mechanized from NavierStokesAndEuler PacketFieldSobolevBudget.lean",
     _LICENCE),
    ("L19", "emit_multilinear_perturbation.py", "-- Ported/generalized from NavierStokesAndEuler MovingFrameODE.lean",
     _LICENCE),
    ("L20", "emit_log_eps_optimize.py", "-- Ported/generalized from NavierStokesAndEuler", _LICENCE),
    # The sweep's allowed classes (e4c6e980, section B) whose words the per-line rule cannot see: the note's section 8
    # ("the row allows them by its owner phrases or exceptions").
    ("A1", "emit_preordering_multiplier.py", "verified EXACTLY",
     "the sweep's PYTHON CHECK, plain: the check in exact rational arithmetic, said with its residual"),
    ("A2", "emit_complex_re_im_split.py", "Split computed by sympy re/im and re-verified by a symbolic identity",
     "the sweep's PYTHON CHECK, plain: the line names the Python checks (sympy, as_real_imag, a Fraction evaluator)"),
    ("A3", "emit_second_order.py", "C*g(q)=0 (verified exactly",
     "the sweep's PYTHON CHECK, plain: its owner phrase \"at certification\" is on the next line"),
    ("A4", "emit_parametric_holomorphy.py", "Decay gates re-verified",
     "the sweep's PYTHON CHECK, plain: its owner phrase \"before emission\" is on the next line"),
    ("A5", "emit_admissible_tuple.py", "(re-verified in",
     "the sweep's PYTHON CHECK, plain: its owner words \"Python)\" are on the next line"),
    ("A6", "emit_lehmer_pair.py", "turns a certified Lehmer pair into",
     "the sweep's IS: a falsifiability face, conditional; it claims no check"),
    ("A7", "emit_lehmer_pair.py", "the falsifiability face.  RH ⟺ Λ ≤ 0; a certified",
     "the sweep's IS: a falsifiability face, conditional; it claims no check"),
    ("A8", "emit_robin_growth.py", "the falsifiability face.  A certified UPPER bound",
     "the sweep's IS: a falsifiability face, conditional; it claims no check"),
    ("A9", "emit_li_positivity.py", "the falsifiability face of the ladder.  A certified",
     "the sweep's IS: a falsifiability face, conditional; it claims no check"),
    ("A10", "emit_bagchi_recurrence.py", "recurrent; a certified recurrence-FAILURE",
     "the sweep's IS: a falsifiability face, conditional; it claims no check"),
    ("A11", "emit_sqrt_root_elimination.py", "re-proved by ring in-kernel",
     "the sweep's IS: it says how the emitted proof works (`ring`), present tense; not a record of a run"),
    ("A12", "emit_weil_form_enclosure.py", "The falsifiability face of the Weil-form ladder.  A certified STRICTLY",
     "IS, a falsifiability face, conditional (bb, D4); the sentence whole: \"A certified STRICTLY NEGATIVE "
     "autocorrelation pairing refutes RH -- through the explicit, UNDISCHARGED hypothesis `hpos`, the classical Weil "
     "direction (RH implies positivity of the form on autocorrelations), which is NEVER proved here.\""),
    ("A13", "emit_selfinversive_rigidity.py", "The registry-verbatim form",
     "not provenance: \"verbatim\" names the mission registry's spelling, not a copy from elsewhere (bb, D5)"),
]
#: Exceptions bound to their source LINE as well as their file (bb, R-248): the words alone could clear the same words
#: elsewhere. In Row O, where a line has no source line, a bound entry clears only the twins of its file's emitters.
BOUND = {"A1": 1313}
#: Entries that clear the PROVENANCE word only (bb, R-247): the lines of H1-H3 keep "Copied"/"Ported" after their
#: correction; a kernel or generator word there, or a version, is not cleared by them.
PROVENANCE_ONLY = {"E13", "E14", "E15"}
#: Console text named by its holder (bb, D6: named, not a rule leaving out every main; a main may write Lean).
CONSOLE_TEXT = {("gap_fill.py", "_main"): "the gap filler's command-line output: the tag it prints, not Lean"}
#: Lines of the list of record that no sample takes (bb, D2/D3): Row O cannot see them; Row S holds them.
SOURCE_ONLY = {"emit_enclosure_tree.py:1419": "C35", "emit_zero_sum_majorant.py:1103": "C36"}
#: Committed example files an emitter writes that carry no emit() header: each is its emitter's prelude, written by
#: its example's generate.py.
EXAMPLE_PRELUDES = {
    "examples/bohr_mollerup_gamma_ratio/lean/BohrMollerupPrelude.lean": "bohr_mollerup_prelude_lean()",
    "examples/gram_inertia/lean/RHInertia.lean": "the interval_gram_inertia prelude",
    "examples/scaled_interval_eval/lean/ScaledInterval.lean": "scaled_interval_prelude_lean()",
}
HEADERS = ("/- telperion ", "/- Generated by telperion")
LEFT_OUT = ("missions/", "checks/")
ALWAYS_READ = ("trust/claims.py", "lean.py", "provenance.py", "kernel/assemble.py")
MESSAGE_CALLS = {"_refuse", "print", "warn", "warning", "error", "info", "debug", "exception", "critical", "log"}
MODELS = (("trust/claims.py", "Lean text emitted, NOT kernel-checked (compile it with Lean to check it)"),
          ("emit_fwd_telescope.py", "verified exactly at certification"))


# ---------------------------------------------------------------------------------------------- the rule
ALL_KINDS = frozenset({"kernel", "generator", "provenance"})


def offenders(line: str, paragraph: str, excepted) -> list:
    """(index, word) of each word of the line that the rule does not clear. `excepted`: the word kinds an exception
    clears on this line (True: all three; False or empty: none). A version is never among them."""
    kinds = ALL_KINDS if excepted is True else frozenset(excepted or ())
    out = []
    low = line.lower()
    owned = any(o in low for o in OWNERS)
    for pat, kind, clears in ((KERNEL, "kernel", False), (GENERATOR, "generator", True)):
        for m in pat.finditer(line):
            if NEGATED.search(line[:m.start()]) or kind in kinds or (clears and owned):
                continue
            out.append((m.start(), m.group()))
    if "provenance" not in kinds:
        out += [(m.start(), m.group()) for m in PROVENANCE.finditer(line)]
    if VERSION_LINE not in paragraph:
        out += [(m.start(), m.group()) for m in VERSION.finditer(line)]
    return sorted(out)


def paragraphs(lines: list) -> list:
    """For each line, the text of its paragraph (the run of non-blank lines that holds it)."""
    out, start = [None] * len(lines), 0
    for i in range(len(lines) + 1):
        if i == len(lines) or not lines[i].strip():
            para = "\n".join(lines[start:i])
            for k in range(start, i):
                out[k] = para
            start = i + 1
    return [p if p is not None else "" for p in out]


# ---------------------------------------------------------------------------------------------- row S: the reader
def _docstring_ids(tree) -> set:
    ids = set()
    for n in ast.walk(tree):
        if isinstance(n, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.body:
            b = n.body[0]
            if isinstance(b, ast.Expr) and isinstance(b.value, ast.Constant) and isinstance(b.value.value, str):
                ids.add(id(b.value))
    return ids


def _message_ids(tree) -> set:
    """Every node inside a Python message: a raise, an assert, or a message call's arguments."""
    ids = set()
    for n in ast.walk(tree):
        inside = []
        if isinstance(n, (ast.Raise, ast.Assert)):
            inside = [n]
        elif isinstance(n, ast.Call):
            f = n.func
            name = f.id if isinstance(f, ast.Name) else f.attr if isinstance(f, ast.Attribute) else None
            if name in MESSAGE_CALLS:
                inside = list(n.args) + [k.value for k in n.keywords]
        for x in inside:
            ids |= {id(y) for y in ast.walk(x)}
    return ids


def _left_out_ids(tree, rel: str) -> set:
    """By rule, an adapter's `label=` value (negctrl_adapters/); by name, the CONSOLE_TEXT functions."""
    ids = set()
    named = {name for (f, name) in CONSOLE_TEXT if f == rel}
    for n in ast.walk(tree):
        if rel.startswith("negctrl_adapters/") and isinstance(n, ast.Call):
            for k in n.keywords:
                if k.arg == "label":
                    ids |= {id(y) for y in ast.walk(k.value)}
    for n in tree.body:
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in named:
            ids |= {id(y) for y in ast.walk(n)}
    return ids


def _has_lean_method(tree) -> bool:
    return any(isinstance(c, ast.ClassDef) and any(isinstance(m, (ast.FunctionDef, ast.AsyncFunctionDef))
                                                   and m.name == "lean" for m in c.body)
               for c in ast.walk(tree))


def _string_tokens(src: str) -> list:
    """(start, end) of every string token, an f-string (or t-string) taken whole with what it holds."""
    out, depth, start = [], 0, None
    for t in tokenize.generate_tokens(io.StringIO(src).readline):
        name = tokenize.tok_name[t.type]
        if name in ("FSTRING_START", "TSTRING_START"):
            if depth == 0:
                start = t.start
            depth += 1
        elif name in ("FSTRING_END", "TSTRING_END"):
            depth -= 1
            if depth == 0:
                out.append((start, t.end))
        elif t.type == tokenize.STRING and depth == 0:
            out.append((t.start, t.end))
    return out


def _unescape(s: str) -> str:
    try:
        return s.encode("latin-1", "backslashreplace").decode("unicode_escape")
    except (UnicodeDecodeError, UnicodeEncodeError):
        return s


def _skip_field(body: str, i: int, line: int):
    """From the `{` at i, past its matching `}`: (next index, line)."""
    depth, quote = 0, None
    while i < len(body):
        c = body[i]
        if c == "\n":
            line += 1
        if quote:
            if c == quote:
                quote = None
        elif c in "'\"":
            quote = c
        elif c in "{[(":
            depth += 1
        elif c in "}])":
            depth -= 1
            if depth == 0:
                return i + 1, line
        i += 1
    return i, line


def decode(raw: str, row: int) -> list:
    """(text, source line) chunks of one string token: its value as written, a field `{...}` as "{}"."""
    m = re.match(r"([A-Za-z]*)('''|\"\"\"|'|\")", raw)
    prefix, q = m.group(1).lower(), m.group(2)
    if "b" in prefix:
        return []
    body, fmt, rawstr = raw[m.end():len(raw) - len(q)], ("f" in prefix or "t" in prefix), "r" in prefix
    chunks, cur, line, i = [], [], row, 0

    def flush(nl: bool):
        s = "".join(cur)
        cont = False
        if nl and not rawstr and (len(s) - len(s.rstrip("\\"))) % 2 == 1:
            s, cont = s[:-1], True
        chunks.append(((s if rawstr else _unescape(s)) + ("\n" if nl and not cont else ""), line))
        cur.clear()

    while i < len(body):
        c = body[i]
        if c == "\n":
            flush(True)
            line += 1
            i += 1
        elif fmt and body.startswith("{{", i):
            cur.append("{")
            i += 2
        elif fmt and body.startswith("}}", i):
            cur.append("}")
            i += 2
        elif fmt and c == "{":
            flush(False)
            i, line2 = _skip_field(body, i, line)
            chunks.append(("{}", line))
            line = line2
        else:
            cur.append(c)
            i += 1
    flush(False)
    return chunks


def _char_col(lines: list, row: int, byte_col: int) -> int:
    return len(lines[row - 1].encode("utf-8")[:byte_col].decode("utf-8", "replace"))


def _leaves(node) -> list:
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        return _leaves(node.left) + _leaves(node.right)
    return [node]


def _is_str(node) -> bool:
    return isinstance(node, ast.JoinedStr) or (isinstance(node, ast.Constant) and isinstance(node.value, str))


def _roots(tree, nodes, skip: set) -> list:
    """The string expressions under `nodes`: a literal, or a chain of `+` holding one, not inside a larger chain."""
    parent = {}
    for p in ast.walk(tree):
        for ch in ast.iter_child_nodes(p):
            parent[id(ch)] = p
    out = []
    for top in nodes:
        for n in ast.walk(top):
            if id(n) in skip:
                continue
            par = parent.get(id(n))
            if isinstance(par, ast.JoinedStr) or (isinstance(par, ast.BinOp) and isinstance(par.op, ast.Add)
                                                  and isinstance(n, (ast.BinOp, ast.Constant, ast.JoinedStr))
                                                  and any(_is_str(x) for x in _leaves(par))):
                continue
            if _is_str(n) or (isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add)
                              and any(_is_str(x) for x in _leaves(n))):
                out.append(n)
    return out


def source_units(src: str, rel: str, whole: bool = True, names: tuple = ()) -> list:
    """(rel, text, char lines, paragraph) of every emitted line the module's string literals write: all of them
    (`whole`), or those under the module-level assignments to `names`."""
    tree = ast.parse(src)
    lines = src.split("\n")
    toks = _string_tokens(src)
    skip = _docstring_ids(tree) | _message_ids(tree) | _left_out_ids(tree, rel)
    if whole:
        tops = [tree]
    else:
        tops = []
        for n in tree.body:
            if isinstance(n, (ast.Assign, ast.AnnAssign)):
                tgts = n.targets if isinstance(n, ast.Assign) else [n.target]
                if any(isinstance(t, ast.Name) and t.id in names for t in tgts):
                    tops.append(n.value)
    units = []
    for root in _roots(tree, tops, skip):
        chunks = []
        for leaf in _leaves(root):
            if not _is_str(leaf):
                chunks.append(("{}", leaf.lineno))
                continue
            a = (leaf.lineno, _char_col(lines, leaf.lineno, leaf.col_offset))
            b = (leaf.end_lineno, _char_col(lines, leaf.end_lineno, leaf.end_col_offset))
            for s, e in toks:
                if a <= s and e <= b:
                    seg = "\n".join(lines[s[0] - 1:e[0]])
                    raw = seg[s[1]:len(seg) - (len(lines[e[0] - 1]) - e[1])]
                    chunks += decode(raw, s[0])
        text, where = "", []
        for t, ln in chunks:
            text += t
            where += [ln] * len(t)
        pieces, k = text.split("\n"), 0
        paras = paragraphs(pieces)
        for piece, para in zip(pieces, paras):
            units.append((rel, piece, where[k:k + len(piece)] or [root.lineno], para))
            k += len(piece) + 1
    return units


def _defines_emitter(tree) -> bool:
    for n in ast.walk(tree):
        if isinstance(n, ast.ClassDef):
            for b in n.bases:
                name = b.id if isinstance(b, ast.Name) else b.attr if isinstance(b, ast.Attribute) else ""
                if "Emitter" in name:
                    return True
    return False


def _c9_modules(c9: Path) -> set:
    """The modules C-9's GATED and ASSEMBLED tables name, read from its test file's syntax tree."""
    out = set()
    for n in ast.parse(c9.read_text(encoding="utf-8")).body:
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id in ("GATED",
                                                                                                     "ASSEMBLED"):
            val = ast.literal_eval(n.value)
            out |= set(val) if n.targets[0].id == "GATED" else {f for f, _name in val}
    return out


def _walk_names(tree) -> tuple:
    """Module-level names the prelude walk reads: ending PRELUDE, PREAMBLE or _CORE, or assigned from gated_text."""
    out = []
    for n in tree.body:
        if isinstance(n, (ast.Assign, ast.AnnAssign)):
            tgts = n.targets if isinstance(n, ast.Assign) else [n.target]
            gated = isinstance(n.value, ast.Call) and any(
                isinstance(c, ast.Call) and getattr(c.func, "id", getattr(c.func, "attr", None)) == "gated_text"
                for c in ast.walk(n.value))
            for t in tgts:
                if isinstance(t, ast.Name) and (t.id.endswith(("PRELUDE", "PREAMBLE", "_CORE")) or gated):
                    out.append(t.id)
    return tuple(out)


def read_tree(src_root: Path, c9: Path | None) -> dict:
    """{"units": [...], "emitter_modules": n, "whole": set, "walked": set, "lean_method": set} over a package tree."""
    listed = _c9_modules(c9) if c9 is not None and c9.exists() else set()
    units, whole, walked, emitters, lean_method = [], set(), set(), 0, set()
    for p in sorted(src_root.rglob("*.py")):
        rel = p.relative_to(src_root).as_posix()
        if rel.startswith(LEFT_OUT) or (rel.startswith("kernel/") and rel != "kernel/assemble.py"):
            continue
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src)
        em = _defines_emitter(tree)
        emitters += em
        if _has_lean_method(tree):
            lean_method.add(rel)
        if em or rel in listed or rel in lean_method or rel.startswith("negctrl_adapters/") or rel in ALWAYS_READ:
            whole.add(rel)
            units += source_units(src, rel)
        else:
            names = _walk_names(tree)
            if names:
                walked.add(rel)
                units += source_units(src, rel, whole=False, names=names)
    return {"units": units, "emitter_modules": emitters, "whole": whole, "walked": walked, "lean_method": lean_method}


@functools.lru_cache(maxsize=None)
def _emitter_classes(rel: str) -> frozenset:
    p = SRC / rel
    if not p.is_file():
        return frozenset()
    out = set()
    for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
        if isinstance(n, ast.ClassDef) and any("Emitter" in (b.id if isinstance(b, ast.Name) else
                                                             b.attr if isinstance(b, ast.Attribute) else "")
                                               for b in n.bases):
            out.add(n.name)
    return frozenset(out)


def _excepted(rel, text: str, exceptions, where=None, name=None, bound=None) -> frozenset:
    """The word kinds the matching entries clear on this line. Row S (rel given): the entry's file, and for a bound
    entry its line. Row O (rel None): its words, and for a bound entry a twin of its file's emitters only. An entry in
    PROVENANCE_ONLY clears the provenance word only (bb, R-247)."""
    bound = BOUND if bound is None else bound
    out = frozenset()
    for i, f, words, _r in exceptions:
        k = text.find(words)
        if k < 0:
            continue
        if rel is not None:
            if rel != f or (i in bound and (where is None or k >= len(where) or where[k] != bound[i])):
                continue
        elif i in bound and not any(c in (name or "") for c in _emitter_classes(f)):
            continue
        out |= frozenset({"provenance"}) if i in PROVENANCE_ONLY else ALL_KINDS
    return out


def source_findings(units, exceptions=None, bound=None) -> list:
    """(file :line, word) of every word of Row S's lines that the rule does not clear."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    out = set()
    for rel, text, where, para in units:
        for k, word in offenders(text, para, _excepted(rel, text, exceptions, where=where, bound=bound)):
            out.add((f"{rel}:{where[k] if k < len(where) else where[-1]}", word))
    return sorted(out)


@functools.lru_cache(maxsize=None)
def _row_s() -> dict:
    return read_tree(SRC, C9)


# ---------------------------------------------------------------------------------------------- row O: the outputs
@functools.lru_cache(maxsize=None)
def _twins() -> tuple:
    """(name, text) of every negative-control twin, made as the census corpus made it; (name, None) when the adapter
    raises."""
    import telperion.negctrl_adapters  # noqa: F401 - registers every adapter
    from telperion.negative_control import _splice_prelude
    from telperion.negative_control_harness import registered_adapters
    ads = registered_adapters()
    out = []
    for i, name in enumerate(sorted(ads), 1):
        ad = ads[name]
        for kind, make, thm in (("true", ad.make_true_cert, "negctrl_true_twin"),
                                ("forged", ad.make_false_cert, "negctrl_forged_false")):
            try:
                text = _splice_prelude(f"{ad.imports_line}\n{ad.emit_call(make(), thm)}\n", ad.prelude)
            except Exception:  # noqa: BLE001 - a twin that cannot be made is counted by the liveness test
                text = None
            out.append((f"{kind}/{i:02d}_{ad.emitter_name}.lean", text))
    return tuple(out)


def example_files(root: Path = ROOT) -> list:
    """The committed example files an emitter writes: each with an emit() header, and the named preludes."""
    out = []
    for p in sorted((root / "examples").rglob("*.lean")):
        rel = p.relative_to(root).as_posix()
        if "/.lake/" in rel:
            continue
        text = p.read_text(encoding="utf-8")
        if text.startswith(HEADERS) or rel in EXAMPLE_PRELUDES:
            out.append((rel, text))
    return out


def output_findings(texts, exceptions=None) -> list:
    """(name :line, word) of every word of the outputs' lines that the rule does not clear."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    out = set()
    for name, text in texts:
        if text is None:
            continue
        lines = text.split("\n")
        for i, (ln, para) in enumerate(zip(lines, paragraphs(lines)), 1):
            for _k, word in offenders(ln, para, _excepted(None, ln, exceptions, name=name)):
                out.add((f"{name}:{i}", word))
    return sorted(out)


def _report(found) -> str:
    by = {}
    for where, word in found:
        by.setdefault(where, []).append(word)
    return "; ".join(f"{w} [{', '.join(ws)}]" for w, ws in by.items())


# ---------------------------------------------------------------------------------------------- the rows
def test_row_s_no_source_string_says_its_text_has_been_checked():
    """ONE test over every source string Row S reads: a clean tree is a pass that ran, never a skip."""
    found = source_findings(_row_s()["units"])
    only = sorted({f"{w} ({SOURCE_ONLY[w]})" for w, _ in found if w in SOURCE_ONLY})
    note = f" | no sample takes these, so Row O cannot see them: {', '.join(only)}" if only else ""
    assert found == [], f"{len({w for w, _ in found})} source lines break the rule: {_report(found)}{note}"


def test_row_o_no_sample_output_says_its_text_has_been_checked():
    """ONE test over the twins and the example files."""
    found = output_findings(list(_twins()) + example_files())
    assert found == [], f"{len({w for w, _ in found})} output lines break the rule: {_report(found)}"


# ---------------------------------------------------------------------------------------------- liveness
def test_liveness_row_s_reads_the_emitter_modules_and_passes_the_two_models():
    """A reader that found nothing would pass the row quietly. Facts of the tree: at least 150 modules define an
    Emitter subclass; the honest line (trust/claims.py) and a plain Python-check line (emit_fwd_telescope.py) are
    read as lines, and pass."""
    r = _row_s()
    assert r["emitter_modules"] >= 150, r["emitter_modules"]
    for rel, words in MODELS:
        hits = [u for u in r["units"] if u[0] == rel and words in u[1]]
        assert hits, f"{rel}: the model line is not read"
        assert all(offenders(u[1], u[3], False) == [] for u in hits), f"{rel}: the model line does not pass"


def test_liveness_row_s_reads_the_modules_with_a_lean_method():
    """bb's D1: the reach by rule. matching_free_energy.py (CompetitorExtremalityCertificate.lean) is found by it and
    read whole."""
    r = _row_s()
    assert "matching_free_energy.py" in r["lean_method"], sorted(r["lean_method"])
    assert r["lean_method"] <= r["whole"], sorted(r["lean_method"] - r["whole"])


def test_liveness_each_console_text_entry_names_a_function_of_its_module():
    for f, name in CONSOLE_TEXT:
        tree = ast.parse((SRC / f).read_text(encoding="utf-8"))
        assert any(isinstance(n, ast.FunctionDef) and n.name == name for n in tree.body), (f, name)


def test_liveness_row_s_finds_each_exception_in_its_own_file():
    """Each exception's words stand in a line Row S reads in that exception's own file (a stale entry fails)."""
    assert stale_exceptions(_row_s()["units"]) == []


def stale_exceptions(units, exceptions=None, bound=None) -> list:
    """Entries whose words no line of their file holds (for a bound entry: at its line)."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    return [i for i, f, words, _r in exceptions
            if not any(u[0] == f and _excepted(f, u[1], [(i, f, words, "")], where=u[2], bound=bound) for u in units)]


def versioned_exceptions(exceptions=None) -> list:
    """bb's R-247: an entry whose words hold a version. An exception never clears a version, so none may be written
    as if it could."""
    exceptions = EXCEPTIONS if exceptions is None else exceptions
    return [i for i, _f, words, _r in exceptions if VERSION.search(words)]


def test_no_exception_words_hold_a_version():
    assert versioned_exceptions() == []


def test_liveness_row_o_writes_the_twins_and_finds_the_honest_line():
    twins = _twins()
    made = [t for _n, t in twins if t is not None]
    assert len(made) >= 100, f"{len(made)} of {len(twins)} twins made"
    honest = MODELS[0][1]
    hits = [ln for t in made for ln in t.split("\n") if honest in ln]
    assert hits and all(offenders(ln, ln, False) == [] for ln in hits), "the honest line is not found, or fails"


def test_liveness_row_o_reads_the_example_files():
    files = dict(example_files())
    assert sum(1 for t in files.values() if t.startswith(HEADERS)) >= 30, len(files)
    assert set(EXAMPLE_PRELUDES) <= set(files), sorted(set(EXAMPLE_PRELUDES) - set(files))


# ---------------------------------------------------------------------------------------------- controls
def _units(src: str) -> list:
    return source_units(src, "planted.py")


H5_OLD = 'L = f"/-- `{nm}`: the kernel-checked bracket of the partial sum (exact-evaluated pre-emission). -/\\n"\n'
H5_NEW = ('L = f"/-- `{nm}`: the bracket of the partial sum (exact-evaluated pre-emission; Lean checks it when this '
          'file is built). -/\\n"\n')


def test_control_a_kernel_word_is_cleared_by_its_negation_only():
    """bb's e-1: H5's old line holds "pre-emission" and still fails; its new line passes; the honest form passes."""
    assert [w for _l, w in source_findings(_units(H5_OLD), [])] == ["kernel-checked"]
    assert source_findings(_units(H5_NEW), []) == []
    assert source_findings(_units('S = "-- Lean text emitted, NOT kernel-checked.\\n"\n'), []) == []


def test_control_a_generator_word_needs_an_owner_phrase():
    assert [w for _l, w in source_findings(_units('S = "-- margin 3 > 0 certified exactly.\\n"\n'), [])] == [
        "certified"]
    assert source_findings(_units('S = "-- margin 3 > 0 checked exactly by the generator.\\n"\n'), []) == []
    assert source_findings(_units('S = "-- identity, verified exactly at certification.\\n"\n'), []) == []
    assert [w for _l, w in source_findings(_units('S = f"(a hypothesis, certified elsewhere): {x}"\n'), [])] == [
        "certified"]


def test_control_a_docstring_and_a_message_are_not_read():
    src = ('def f():\n    """the kernel-checked enclosure"""\n    raise ValueError("kernel-checked")\n\n'
           'def g():\n    print("certified")\n    assert x, "verified"\n    return 1\n')
    assert source_findings(_units(src), []) == []


def test_control_the_word_is_placed_on_its_own_source_line():
    """H8's shape: two literals of one expression make one emitted line; the finding names the line of the word."""
    src = 'D = (f"`{name}` -- the obstruction behind a REFUSAL, "\n     "kernel-checked.")\n'
    assert source_findings(_units(src), []) == [("planted.py:2", "kernel-checked")]
    src2 = 'D = ("-- a\\n"\n     + x +\n     "-- the bound, " "certified\\n")\n'
    assert source_findings(_units(src2), []) == [("planted.py:3", "certified")]


def test_control_the_prelude_walk_finds_a_gated_text_name_outside_every_table(tmp_path):
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "helper.py").write_text('NEW_TEXT = gated_text("-- every proof is kernel-checked\\n")\n'
                                   'OTHER = "-- certified, but not a prelude and not gated\\n"\n'
                                   'MY_PRELUDE = "-- copied from elsewhere\\n"\n', encoding="utf-8")
    r = read_tree(pkg, None)
    assert r["walked"] == {"helper.py"} and r["whole"] == set()
    assert [w for _l, w in source_findings(r["units"], [])] == ["kernel-checked", "copied"]


def test_control_a_version_passes_only_beside_its_line():
    v = 'P = """Ported to Lean v4.32.0 / Mathlib v4.32.0 from the CN-1 formalization.\n'
    plain = v + '\nNext paragraph."""\n'
    told = v + 'Lean v4.32.0 is the toolchain the port was written for, not a record of a build.\n"""\n'
    exc = [("X", "planted.py", "Ported to Lean", "test")]
    assert [w for _l, w in source_findings(_units(plain), exc)] == ["v4.32"]
    assert [w for _l, w in source_findings(_units(plain), [])] == ["Ported", "v4.32"]
    assert source_findings(_units(told), exc) == []


def test_control_a_provenance_word_needs_an_exception_and_a_stale_exception_fails():
    src = 'S = "-- ported from the source library (Apache-2.0)\\n"\n'
    assert [w for _l, w in source_findings(_units(src), [])] == ["ported"]
    ok = [("X", "planted.py", "ported from the source library", "a licence notice")]
    assert source_findings(_units(src), ok) == []
    stale = ok + [("Y", "planted.py", "words no line holds", "stale")]
    assert stale_exceptions(_units(src), stale) == ["Y"]


def test_control_an_adapter_label_and_a_named_console_text_are_not_read():
    lab = 'A = Adapter(prelude=P, label="the certified floor of the control")\nB = f(note="certified")\n'
    assert source_findings(source_units(lab, "planted.py"), []) == [("planted.py:1", "certified"),
                                                                    ("planted.py:2", "certified")]
    assert source_findings(source_units(lab, "negctrl_adapters/a.py"), []) == [("negctrl_adapters/a.py:2",
                                                                                 "certified")]
    con = 'def _main():\n    tag = "the lemma verified"\n\ndef other():\n    return "-- verified\\n"\n'
    assert [loc for loc, _w in source_findings(source_units(con, "gap_fill.py"), [])] == ["gap_fill.py:5"]


def test_control_an_exception_whose_words_hold_a_version_fails():
    """bb's R-247: the check fails an entry written with a version in its words; the same entry without it passes."""
    assert versioned_exceptions([("X", "f.py", "Ported to Lean v4.32.0 / Mathlib v4.32.0", "r")]) == ["X"]
    assert versioned_exceptions([("X", "f.py", "Mathlib d13f23b) to", "r")]) == ["X"]
    assert versioned_exceptions([("X", "f.py", "quasicrystal island), VERBATIM", "r")]) == []


def test_control_a_bound_exception_clears_its_own_line_only():
    """bb's R-248: A1's short words, bound to file and line, do not clear the same words on another line."""
    src = 'A = "-- the identity verified EXACTLY (residual 0)\\n"\nB = 1\nC = "-- the bound verified EXACTLY\\n"\n'
    exc = [("A1", "planted.py", "verified EXACTLY", "test")]
    assert source_findings(_units(src), exc, bound={"A1": 1}) == [("planted.py:3", "verified")]
    assert source_findings(_units(src), exc, bound={}) == []
    assert stale_exceptions(_units(src), exc, bound={"A1": 2}) == ["A1"]
    out = [("true/36_PreorderingMultiplierEmitter.lean", "x verified EXACTLY"),
           ("true/01_Other.lean", "verified EXACTLY")]
    a1 = [("A1", "emit_preordering_multiplier.py", "verified EXACTLY", "t")]
    assert [w for w, _ in output_findings(out, a1)] == ["true/01_Other.lean:1"]


def test_control_a_provenance_only_entry_clears_the_provenance_word_only():
    """bb's R-247: an entry in PROVENANCE_ONLY clears "Copied" on its line, never a kernel word or a version there."""
    src = 'S = "-- (Copied verbatim from X.Y, kernel-checked; Lean v4.32.0)\\n"\n'
    assert [w for _l, w in source_findings(_units(src), [("E13", "planted.py", "Copied verbatim from X.Y", "r")])] == [
        "kernel-checked", "v4.32"]
    assert [w for _l, w in source_findings(_units(src), [("Z", "planted.py", "Copied verbatim from X.Y", "r")])] == [
        "v4.32"]
    assert [w for _l, w in source_findings(_units(src), [])] == ["Copied", "kernel-checked", "v4.32", "verbatim"]


def test_control_row_o_reads_lines_and_paragraphs():
    text = ("/- telperion 0 | family f | input-hash 0\n   1 theorems.  -/\n\n"
            "/-- `x`: the kernel-checked enclosure (exact-evaluated pre-emission). -/\n"
            "-- Lean text emitted, NOT kernel-checked (compile it with Lean to check it)\n\n"
            "Ported to Lean v4.32.0\n"
            "Lean v4.32.0 is the toolchain the port was written for, not a record of a build.\n")
    assert output_findings([("t.lean", text)], [("X", "", "Ported to Lean", "test")]) == [
        ("t.lean:4", "kernel-checked")]
