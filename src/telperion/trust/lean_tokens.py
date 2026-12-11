"""The Lean tokens Telperion's module check refuses (B-2 pass 2, RV-11; bb's answer Q-2). Stdlib only (L0).

The one list: kernel/validate's fence refuses these in every module text it checks (validate_module, a deny list over
tokens), and trust.names' rule refuses a name that is one of them or holds one as a component, so a theorem name or a
symbol the fence would catch is refused up front as the input it is (INPUT_REFUSED), not later as GATE_ERROR at
validate. The three tuples moved here unchanged from kernel/validate.py, which imports and re-exports them under the
same names."""
from __future__ import annotations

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
#: K1-a's tokens, refused anywhere; `decide := true` is matched as a sequence (kernel/validate)
K1A_TOKENS: tuple[str, ...] = (
    "native_decide", "run_tac", "by_elab", "unsafe", "partial", "opaque", "implemented_by", "extern", "csimp", "macro",
    "macro_rules", "elab", "elab_rules", "syntax", "declare_syntax_cat", "notation", "infix", "prefix", "postfix",
    "initialize", "run_cmd", "run_elab", "debug.skipKernelTC", "axiom", "sorry", "admit", "attribute",
    # bb G-2: build-time code (decide +native, the compiler and reduction trust, simprocs), a file read, a web call
    "native", "bv_decide", "ofReduceBool", "reduceBool", "reduceNat", "trustCompiler", "polyrith", "include_str",
    "simproc", "simproc_decl", "dsimproc", "dsimproc_decl", "builtin_simproc",
)
