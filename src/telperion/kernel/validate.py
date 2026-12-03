"""validate (K-2, K2_SHEET v0.3 section 5): the fence around every module `prove --kernel` builds.

`validate_module(text, kind, rand=, namespace=)` runs at RUN time on all three module texts: the emitter's Cert text
and our own Stmt and Tie texts. A refusal is ModuleRefused, GATE_ERROR (11) upstream, for the Cert as for ours; it is
never passed through and never INPUT_REFUSED. It works on trust.scan's blanked code (comments and strings blanked,
offsets kept), so a token in a comment or a string is not code and is never refused.

Tokens (m-3) are maximal runs of identifier characters (letters, digits, `_`, `'`, `!`, `?`, `.`) in the blanked code,
so `infer_instance` is one token and is not matched by `instance`. A dotted token is matched as a whole AND by each
component, so `Foo.sorry` is refused like `sorry`, except a name in CORPUS_LIBRARY_NAMES (data, bb w-2; empty
today), matched only whole. `#` and `@[` are matched as characters. Command keywords are
refused ANYWHERE, not only at a line start (T-2: Lean commands are not indentation-sensitive).

Limit, stated (T-2): this is a DENY LIST over tokens, not a parser. Soundness is carried by the kernel, the axioms
check and the tie; this fence is about build-time code execution and about clarity. There is no parameter or
attribute that turns it off or narrows it (T-4); the block's bypass rows call assemble, build and the composite
directly.

`validate_input(name, symbols, namespace)` is the input part: INPUT_REFUSED (10) upstream."""
from __future__ import annotations

import re

from ..trust.names import check_name
from ..trust.scan import blank_code, declarations, unmatched_keywords

KINDS = ("stmt", "cert", "tie")

#: command keywords refused anywhere, unless the kind allows them (Stmt allows its one `def`)
COMMAND_KEYWORDS: tuple[str, ...] = (
    "def", "abbrev", "instance", "structure", "inductive", "class", "open", "section", "variable", "universe",
    "mutual", "deriving", "export", "private", "protected", "noncomputable", "local", "scoped", "lemma", "example",
    "builtin_initialize", "add_decl_doc", "run_meta", "unseal", "irreducible_def",
    # bb G-2
    "alias", "notation3", "meta", "omit", "include", "binder_predicate", "unif_hint", "add_aesop_rules", "seal",
    "recall", "proof_wanted", "suppress_compilation", "compile_inductive", "library_note",
)
#: every token beginning with one of these is a command keyword too
COMMAND_PREFIXES: tuple[str, ...] = ("register_", "declare_")
#: K1-a's tokens, refused anywhere; `decide := true` is matched as a sequence (below)
K1A_TOKENS: tuple[str, ...] = (
    "native_decide", "run_tac", "by_elab", "unsafe", "partial", "opaque", "implemented_by", "extern", "csimp", "macro",
    "macro_rules", "elab", "elab_rules", "syntax", "declare_syntax_cat", "notation", "infix", "prefix", "postfix",
    "initialize", "run_cmd", "run_elab", "debug.skipKernelTC", "axiom", "sorry", "admit", "attribute",
    # bb G-2: build-time code (decide +native, the compiler and reduction trust, simprocs), a file read, a web call
    "native", "bv_decide", "ofReduceBool", "reduceBool", "reduceNat", "trustCompiler", "polyrith", "include_str",
    "simproc", "simproc_decl", "dsimproc", "dsimproc_decl", "builtin_simproc",
)
#: m-3's exception (bb w-2): dotted library names a corpus text uses that the component match would refuse, each
#: (name, the corpus text that needs it). Matched only as a whole token. Empty: the section 9 corpus needs none.
CORPUS_LIBRARY_NAMES: tuple[tuple[str, str], ...] = ()
#: the only options a module may set, each with its ceiling; the value must be 1..ceiling (0 means no limit, G-3)
SET_OPTION_LIMITS: dict[str, int] = {"maxHeartbeats": 400000, "maxRecDepth": 8192}

_TOKEN = re.compile(r"[\w'!?.]+")
_EDGE = r"(?<![\w'!?.])"
_END_EDGE = r"(?![\w'!?.])"
_DECIDE_TRUE = re.compile(_EDGE + r"decide\s*:=\s*true" + _END_EDGE)
_HASH_CMD = re.compile(r"#[^\W\d_]")
_SET_OPTION = re.compile(_EDGE + r"set_option" + _END_EDGE + r"(?:\s+([\w.'!?]+))?(?:\s+(\S+))?")
_IMPORT_LINE = re.compile(r"[ \t]*import[ \t]+(\S+)[ \t]*")
_NAMESPACE_LINE = re.compile(r"^[ \t]*namespace[ \t]+(\S+)[ \t]*$", re.M)
_RAND = re.compile(r"[0-9a-f]{16}")


class ModuleRefused(ValueError):
    """A module text failed validate; GATE_ERROR (11) for that rung, before any build."""


class InputRefused(ValueError):
    """The user's input failed validate; INPUT_REFUSED (10), before anything runs."""


def _check_args(kind: str, rand: str, namespace: str | None) -> str:
    """The namespace the module must open: TelperionK.<name> for the Cert (given), TpK_<rand> for ours (derived)."""
    if kind not in KINDS:
        raise ValueError(f"module kind must be one of {KINDS}, not {kind!r}")
    if not isinstance(rand, str) or not _RAND.fullmatch(rand):
        raise ValueError(f"rand must be 16 lowercase hex characters, not {rand!r}")
    if kind != "cert":
        if namespace is not None:
            raise ValueError(f"the {kind} namespace is TpK_<rand>, derived; none may be given")
        return f"TpK_{rand}"
    if namespace is None:
        raise ValueError("the cert namespace (TelperionK.<name>) is required")
    parts = check_name(namespace)
    if len(parts) != 2 or parts[0] != "TelperionK":
        raise ValueError(f"the cert namespace must be TelperionK.<name>, not {namespace!r}")
    return namespace


def _imports(code: str, kind: str, want: list[str]) -> None:
    lines = code.split("\n")
    got, i = [], 0
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        m = _IMPORT_LINE.fullmatch(line)
        if not m:
            break
        got.append(m.group(1))
        i += 1
    if got != want:
        raise ModuleRefused(f"{kind}: imports {got} are not exactly {want}")
    if any(t == "import" for t in _TOKEN.findall("\n".join(lines[i:]))):
        raise ModuleRefused(f"{kind}: an import after the module header")


def _tokens(code: str, kind: str) -> None:
    allowed = {"def"} if kind == "stmt" else set()
    library = {name for name, _needed_by in CORPUS_LIBRARY_NAMES}
    for m in _TOKEN.finditer(code):
        tok = m.group(0)
        for c in ({tok} if tok in library else {tok, *(p for p in tok.split(".") if p)}):
            if (c in COMMAND_KEYWORDS and c not in allowed) or c.startswith(COMMAND_PREFIXES):
                raise ModuleRefused(f"{kind}: command keyword {c!r} (in {tok!r})")
            if c in K1A_TOKENS:
                raise ModuleRefused(f"{kind}: refused token {c!r} (in {tok!r})")
            if kind == "cert" and c.startswith("TpK_"):
                raise ModuleRefused(f"cert: names a TpK_ module or constant ({tok!r})")
    if _DECIDE_TRUE.search(code):
        raise ModuleRefused(f"{kind}: refused token 'decide := true'")
    if "@[" in code:
        raise ModuleRefused(f"{kind}: an attribute `@[`")
    m = _HASH_CMD.search(code)
    if m:
        raise ModuleRefused(f"{kind}: a `#` command ({code[m.start():m.start() + 12].split()[0]!r})")
    for m in _SET_OPTION.finditer(code):
        opt, val = m.group(1), m.group(2)
        if opt not in SET_OPTION_LIMITS or not (val or "").isdigit() or not 1 <= int(val) <= SET_OPTION_LIMITS[opt]:
            raise ModuleRefused(f"{kind}: set_option {opt} {val} is outside the whitelist {SET_OPTION_LIMITS}")


def _namespace(code: str, kind: str, ns: str) -> int:
    """The offset of the one `namespace <ns>`; the module's last command is `end <ns>`."""
    toks = _TOKEN.findall(code)
    if toks.count("namespace") != 1 or toks.count("end") != 1:
        raise ModuleRefused(f"{kind}: needs exactly one `namespace` and one `end`")
    m = _NAMESPACE_LINE.search(code)
    if not m or m.group(1) != ns:
        raise ModuleRefused(f"{kind}: the namespace must be {ns!r}")
    if code.rstrip().split("\n")[-1].split() != ["end", ns]:
        raise ModuleRefused(f"{kind}: the last command must be `end {ns}`")
    return m.end()


def _decls(text: str, code: str, kind: str, ns: str, ns_end: int) -> tuple[str, ...]:
    decls = declarations(text)
    if unmatched_keywords(text):
        raise ModuleRefused(f"{kind}: declaration keywords not at a declaration: {unmatched_keywords(text)}")
    if any(d.pos < ns_end for d in decls):
        raise ModuleRefused(f"{kind}: a declaration before the namespace")
    n_thm = sum(1 for t in _TOKEN.findall(code) if t == "theorem")
    thms = [d for d in decls if d.kind == "theorem"]
    if n_thm != len(thms):
        raise ModuleRefused(f"{kind}: {n_thm} `theorem` tokens but {len(thms)} theorem declarations")
    if kind == "stmt":
        if [(d.kind, d.name, d.modifiers, d.attributes) for d in decls] != [("def", "stmt", (), False)]:
            raise ModuleRefused("stmt: must declare exactly `def stmt` and nothing else")
        return ()
    if len(thms) != len(decls) or not thms:
        raise ModuleRefused(f"{kind}: only theorems may be declared, at least one")
    names = []
    for d in thms:
        try:
            parts = check_name(d.name)
        except ValueError as e:
            raise ModuleRefused(f"{kind}: theorem name refused: {e}") from None
        if parts[0] == "_root_":
            raise ModuleRefused(f"{kind}: theorem {d.name!r} escapes the namespace")
        names.append(f"{ns}.{d.name}")
    if kind == "tie" and [d.name for d in thms] != ["main"]:
        raise ModuleRefused("tie: must declare exactly one theorem, `main`")
    return tuple(names)


def validate_module(text: str, kind: str, *, rand: str, namespace: str | None = None) -> tuple[str, ...]:
    """Refuse (ModuleRefused) a module text outside the fence for its `kind` ("stmt", "cert" or "tie"); return the
    full names of its theorems. `rand` is the build's 16-hex draw; `namespace` is the Cert's TelperionK.<name>."""
    ns = _check_args(kind, rand, namespace)
    code = blank_code(text)
    _imports(code, kind, {"stmt": ["Mathlib"], "cert": ["Mathlib"],
                          "tie": ["Mathlib", f"TpK_{rand}_Stmt", f"TpK_{rand}_Cert"]}[kind])
    _tokens(code, kind)
    ns_end = _namespace(code, kind, ns)
    return _decls(text, code, kind, ns, ns_end)


def require_cert_theorem(cert_text: str, full_name: str, *, namespace: str) -> None:
    """U-3: the theorem a Tie's `{cert}` names must be a theorem the Cert text declares; ModuleRefused otherwise."""
    try:
        check_name(full_name)
    except ValueError as e:
        raise ModuleRefused(f"tie: cert name refused: {e}") from None
    have = {f"{namespace}.{d.name}" for d in declarations(cert_text) if d.kind == "theorem"}
    if full_name not in have:
        raise ModuleRefused(f"tie: {full_name!r} is not a theorem of the Cert text ({sorted(have)})")


def validate_input(name: str, symbols, namespace: str | None) -> None:
    """The input part (INPUT_REFUSED): the theorem name and each symbol under the one name rule, each one component;
    a user `--namespace` is refused, since --kernel fixes it to TelperionK.<name> (n-3)."""
    if namespace is not None:
        raise InputRefused("--namespace cannot be used with --kernel (the namespace is TelperionK.<name>)")
    try:
        check_name(name.lower())                        # bb r-1: the emitters name their theorem name.lower()
    except (ValueError, AttributeError) as e:
        raise InputRefused(f"theorem name refused: its lowercase is the emitter's theorem name: {e}") from None
    seen = set()
    for what, n in (("theorem name", name), *(("symbol", s) for s in symbols)):
        try:
            parts = check_name(n)
        except ValueError as e:
            raise InputRefused(f"{what} refused: {e}") from None
        if len(parts) != 1:
            raise InputRefused(f"{what} {n!r} must be one component")
        if what == "symbol":
            if n in seen:
                raise InputRefused(f"symbol {n!r} is declared twice")
            seen.add(n)
