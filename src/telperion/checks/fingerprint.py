"""Statement fingerprint: a sha256 of what a theorem SAYS, insensitive to how its binders and universes are named.

WHAT IS HASHED. The theorem's type, after ``Lean.Meta.deltaExpand`` has unfolded every DEFINITION (``defnInfo``) that
lies outside the library roots, serialized STRUCTURALLY by ``tpSer``: an explicitly tagged, injective rendering of the
``Expr`` tree. Bound variables are de Bruijn indices, so binder names never appear. Binder info (default, implicit,
strict implicit, instance) is kept, because it is part of the meaning. Universe levels are serialized structurally
(zero, succ, max, imax), and level parameters are numbered by position in the target's ``levelParams``, so renaming
``u`` to ``v`` keeps the hash. Constant names are serialized component by component, each one quoted (not with
``Name.toString``, which prints a component containing ``»`` raw and so is not injective), and ``mdata`` is dropped.
Nothing goes through the pretty-printer. Constants declared in a non-library module always unfold. ``whnf`` is never
used, because it would unfold library constants too.

DECLARATION CLOSURE (step 6 Task 2b). Two kinds of non-library constant survive unfolding and are hashed by more
than their name:
  * A LOCAL INDUCTIVE (a ``structure``, ``inductive``, ``class`` or mutual group), reached as a constant (the
    inductive, a constructor or a recursor) or as a projection's structure. The constant itself serializes as any
    constant does, name included, and the serialization then gets one DECLARATION BLOCK per mutual group
    (``InductiveVal.all``), ``(grp (ind …) …)``, appended after the statement in order of first occurrence (a
    block's own types may add groups, which follow). Each ``(ind …)`` holds the inductive's name, its level-parameter
    COUNT (its expressions are numbered by its own ``levelParams``), its type, ``numParams``, ``numIndices``,
    ``numNested`` (``isNested`` is ``numNested > 0``; the count says more), ``isRec``, ``isUnsafe``, ``isReflexive``
    and, in order, every constructor as ``(ctor <name> <numFields> <type>)``. Every type goes through the SAME
    ``deltaExpand`` and the SAME ``tpSer``, so a local inductive inside a block gets its own block (recursive), and
    an offense inside a block (an axiom in a field's type, say) refuses the statement. Recursors are not serialized:
    they are determined by the declaration. Two statements that differ only in a constructor's type, field count,
    order or name, or in a parameter count, hash differently; the same declaration under the same name in another
    module hashes the same. A statement with no local inductive gets no block and serializes byte-identically to
    before the extension.
  * A PROOF: any non-library THEOREM, whether the elaborator lifted it out of a definition's value (``f._proof_1``
    in a ``def f : Fin 5 := ⟨3, by omega⟩``, ``abstractNestedProofs``; ``riemannXi._proof_1`` in the riemann-jensen
    island) or a user declared it (``theorem lem : 3 < 5``, ``theorem foo._proof_1 : …``). It serializes as
    ``(prf <its type>)``, the type level-instantiated, unfolded and fingerprinted recursively; its name and its proof
    never enter the hash. PREMISE: a theorem's type is a Prop. Then by proof irrelevance any two proofs of it are
    definitionally equal, the type is all the kernel sees of it, and ``def f : Fin 5 := ⟨3, lem⟩`` hashes the same
    as ``⟨3, by omega⟩``. The premise holds for every ``thmInfo`` the serializer can meet, because the kernel admits
    no theorem whose type is not a proposition ("(kernel) type of theorem … is not a proposition"; bb's probe on
    v4.34.1 and v4.35.0) and the replay re-adds every untrusted constant through that kernel. The check is
    load-bearing: without it a Nat-typed "theorem" with value 5 and one with value 6 would collapse into one
    statement. So ``tpBuildCtx`` re-checks it (``Meta.isProp`` on the theorem's type, ``non-prop-theorem`` refuses),
    defence in depth against a kernel or loader change. POLICY (lead ruling 2026-11-05, following bb's plan review
    REVIEW_PLAN_FP_CLOSURE 0aefdf7b; it amends requirement 2 of the Task 2b plan, see the plan's Ruling section):
    every non-library theorem is accepted by type, no name test (``_proof_<n>`` regex or ``Name.isInternal``)
    selects which. A name test would protect nothing: a user refused on ``theorem lem`` inlines the proof and the
    elaborator names it ``f._proof_1``, which any name test accepts; and it would make the hash depend on a NAME,
    which is exactly what the extension is for not doing. What a proof's name cannot hide, its CONTENT cannot hide
    either: a false-typed lemma (``theorem bad : False``) can only enter a statement as ``(prf (c _."False" []))``,
    a different statement from the honest one. A ``sorry`` or an axiom INSIDE a proof is invisible to the
    fingerprint (it hashes the type). The guard against it is the PROOF-SIDE axiom audit (``missions/provenance.py``,
    ``CLEAN_AXIOMS``; the replay's ``collectAxioms`` over the constants it adds): any proof of the statement reaches
    the definition's value, then the lemma, then ``sorryAx``. ``Fingerprints.axioms``, the same collection over the
    fingerprinted module, shows the sorry only when the module has no sorry of its own (value mode, the tests'
    bodies): a mission statement file ends in the statement's own ``:= by sorry`` and is fingerprinted with
    ``allow_sorry``, so for a type-mode statement fingerprint ``sorryAx`` is ALWAYS in ``Fingerprints.axioms`` and
    a sorry in a supporting lemma is indistinguishable from it there. (Negative control on a body with no sorry of
    its own: a ``_proof_1`` that goes through a sorry'd lemma keeps the honest hash and reports ``sorryAx``.) A
    proof written with ``sorry`` directly is never lifted at all (``abstractNestedProofs`` skips any proof with
    ``hasSorry``), so it stays inline in the definition's value, unfolding puts ``sorryAx`` in the statement, and
    the statement is refused.
Tags ``grp``, ``ind``, ``ctor`` and ``prf`` are self-delimiting and distinct from every other tag, so the extended
serialization stays injective. Block order is the serializer's own traversal order (first occurrence in the emitted
text; a mutual group is one unit, the visited set is keyed by group), never hash or pointer order, so re-running gives
byte-identical output. The size cap counts the blocks and each inlined proof type.

VALUE MODE (step 5 Task 6). ``mode="value"`` hashes a ``def S : Prop``'s VALUE instead of its type, with the same
unfolding, the same library roots and the same serializer, level parameters numbered by ``S``'s own ``levelParams``.
Since ``S`` is a non-library definition, a ``theorem t : S`` (type mode) unfolds to ``S``'s value and so gets the
same hash as ``S`` in value mode, and so does ``theorem t' : body`` with the statement written out. That is what lets
``mission freeze`` record a statement's fingerprint and the gate compare it with the artifact theorem's. In value
mode, a target that is not a definition (theorem, axiom, opaque, inductive, ...) or whose type is not literally
``Prop`` is refused (``value-mode-not-a-def``, ``value-mode-not-prop``).

WHAT IS REFUSED (fail closed, ``FP-REFUSED``, a ValueError).
  * An axiom declared by any untrusted module (Ruling 10: the replay refuses it, so it never enters the env).
  * Any non-library constant still left after unfolding that is neither a local inductive's (inductive, constructor,
    recursor, projection structure: DECLARATION CLOSURE above) nor a theorem, since it would be hashed by its NAME
    alone: an axiom, opaque or quotient, and an ``irreducible_def`` (whose wrapper is an opaque). The same check
    runs on every type in the declaration closure.
  * A non-library theorem whose type is not a Prop (``non-prop-theorem``): the kernel never admits one, so this is
    defence in depth for the ``(prf …)`` premise above.
  * ``sorryAx`` anywhere in the statement or its declaration closure; a free or meta variable; a level parameter
    that is not the target's own (or, inside a block, the inductive's own).
  * An unfolded statement, declaration blocks and inlined auxiliary types included, of more than ``2^22`` nodes
    (``too-large``), counted DAG-linearly before serializing, so a chain of doubling definitions is refused in
    seconds instead of serialized exponentially.
  * A refused replay (below): an untrusted module whose constants the kernel rejects, a target .olean that does not
    resolve to the file Python hashed (``body-olean-mismatch`` for a body), or a process import outside the trusted
    prefixes (``untrusted-library-module``).
  * A NESTED local inductive (``inductive Rose | node : List Rose → Rose``), a known limitation of the replay: after
    re-adding the declaration it finds no auxiliary recursor (``No such recursor Rose.rec_1``) and refuses, so the
    statement never reaches the serializer. The serializer's own ``numNested > 0`` block is pinned without the replay.

REPLAY ISOLATION (owner decision "Replay-isolate", Ruling 9). The fingerprint never imports an untrusted module. The
targets' modules are loaded by ``lean_replay.run_replay``: the script imports only trusted modules from the PINNED env
(``trusted_env``, default ``$TELPERION_LEAN_ENV``, checked against its trusted manifest), the untrusted modules'
constants are KERNEL-REPLAYED into it (no initializers, elaborators, attributes or other extensions), and
``tpFingerprint`` runs as the replay's callback. A module counts as library only when it is one of the trusted imports
(``getModuleIdxFor?``); a replayed constant has no module index, so it is never library and always unfolds. Missing
extensions cannot change the hash, which is a function of the kernel's Exprs. Imports given by name that resolve to a
trusted .olean are imported; every other import is a replay target. As a cheap pre-check, the project (outside
``.lake`` and ``.git``) must contain no symlink and no directory or ``.lean`` file named after a library root.

OLEAN BINDING. The replay reads only private copies of the whole untrusted closure (lean_replay). ``run_fingerprint``
returns a ``Fingerprints`` dict whose ``olean_sha256`` is the digest of that closure and ``olean_closure`` its sorted
[module, part, sha256] list.

SEPARATION AND NONCE. ``run_fingerprint_on_text`` compiles the submitted text as its OWN module first, under a random
per-run name in a private 0700 temp dir (``<pinned lean> -R <dir>/src -o <dir>/build/TelperionFpBody_<id>.olean``),
so its ``#eval``, ``#exit`` and ``IO.Process.exit`` run at that compile and never in the fingerprint run, and it
cannot branch on a predictable module name. It then REPLAYS that olean like any other target. Every Lean call reaps
its whole process group when it returns (``lean_run``). A fresh 128-bit nonce is generated AFTER the body compile and
carried by every marker; Python requires exactly one nonce'd result per target and a final ``FP-DONE <nonce>``, and
refuses duplicates and foreign markers.

B-2c2 (P12): ``run_statement_fingerprint`` and ``run_fingerprint_on_text`` take a required ``input_kind``. OWN text
(ours, or a test's) is compiled here as above. A FOREIGN statement is never compiled here: `mission freeze
--fingerprints` builds it, and the campaign modules it imports, with build_foreign in the Linux door and reads its
declaration ranges there (missions.process.compute_statement_fingerprints), then hands this module the build as data,
``prebuilt``; this module then compiles nothing and replays that build dir alone. FOREIGN without ``prebuilt`` is
refused before any Lean, and so is OWN with one.

TRUST BOUNDARY: THIS IS NOT A SANDBOX for OWN text. ``run_fingerprint_on_text`` on OWN text, like any build of Lean,
RUNS that code with the caller's permissions: it can read and rewrite any file the caller can (the trusted env's oleans included,
which the manifest check then catches only if it happened before the check), open network connections, or ``setsid``
a daemon that the group reaping cannot see. Untrusted text must only be fingerprinted inside a sandbox (e.g.
Comparator's Linux sandbox in CI). Nor is the fingerprint a defence against a malicious pinned env; closure_audit
checks closures.
"""
from __future__ import annotations

import hashlib
import os
import re
import secrets
import shutil
import subprocess
import tempfile
from pathlib import Path

from dataclasses import dataclass

from ..confine import InputKind, kind_of
from ..trust.policy import LIBRARY_ROOTS as DEFAULT_LIBRARY_ROOTS
from .lean_text import lean_name_literal, lean_string_literal
from . import lean_replay
from .lean_replay import default_wrapper, pinned_env, resolve_olean, submission_paths, under_prefix
from .lean_run import run_lean

LIBRARY_ROOTS: tuple[str, ...] = DEFAULT_LIBRARY_ROOTS
BODY_MODULE = "TelperionFpBody"
SIZE_CAP = 2 ** 22

ROOTS_DEF = "def tpRoots : List Name := __ROOTS__\n"

#: B-2c2: the fixed refusals of a mis-paired kind and build (K-5, F-12).
NEEDS_PREBUILT = "a foreign statement is built in the door; this takes its build only as prebuilt"
OWN_PREBUILT = "prebuilt is for a foreign statement"
OTHER_ENV = "the prebuilt build is of another trusted env than this run's"


@dataclass(frozen=True)
class Prebuilt:
    """B-2c2: a FOREIGN statement module built in the door (missions.process). ``build_dir`` holds ``module``'s
    olean and those of the campaign modules it imports, and nothing else of the project's; ``ranges`` are the
    declaration ranges read from that olean in the door; ``olean_sha256`` is the sha256 of the olean bytes read back;
    ``env_root`` is the pinned env the build used."""
    build_dir: Path
    module: str
    ranges: dict
    olean_sha256: str
    env_root: Path

# The Lean helpers, shared by the script and the serializer unit test. They need `tpRoots` in scope.
HELPERS = """
def tpIsLib (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => tpRoots.any (·.isPrefixOf (env.header.moduleNames[idx.toNat]!))
  | none => false

def tpIsDef (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo _) => true
  | _ => false

def tpKind : Option ConstantInfo → String
  | some (.axiomInfo _) => "axiom"
  | some (.defnInfo _) => "def"
  | some (.thmInfo _) => "theorem"
  | some (.opaqueInfo _) => "opaque"
  | some (.quotInfo _) => "quot"
  | some (.inductInfo _) => "inductive"
  | some (.ctorInfo _) => "constructor"
  | some (.recInfo _) => "recursor"
  | none => "unknown"

def tpCap : Nat := __CAP__

abbrev TpSizeM := StateM (Std.HashMap Expr Nat × Std.HashMap Level Nat)

/-- Tree size of a level, memoized (DAG-linear), saturating at `tpCap + 1`. -/
partial def tpLevelSize (l : Level) : TpSizeM Nat := do
  if let some n := (← get).2[l]? then return n
  let n ← match l with
    | .succ a => pure <| 1 + (← tpLevelSize a)
    | .max a b => pure <| 1 + (← tpLevelSize a) + (← tpLevelSize b)
    | .imax a b => pure <| 1 + (← tpLevelSize a) + (← tpLevelSize b)
    | _ => pure 1
  let n := min n (tpCap + 1)
  modify fun (m, lm) => (m, lm.insert l n)
  return n

/-- Step 6 Task 2b. A non-library THEOREM, whatever its name (`f._proof_1` lifted out of a definition's value by
the elaborator, or a user's `lem`): hashed by its type alone, `(prf …)`, which by proof irrelevance is all the
kernel sees of it, PROVIDED the type is a Prop (`tpIsPropType`, re-checked in `tpBuildCtx`). An axiom, opaque or
quotient is not a proof and stays refused. -/
def tpIsProof (env : Environment) (n : Name) : Bool :=
  !tpIsLib env n && match env.find? n with
    | some (.thmInfo _) => true
    | _ => false

/-- Whether `t` is a proposition (`Meta.isProp`): the premise of `(prf …)`. The kernel admits no theorem whose type
is not one; `tpBuildCtx`'s re-check is defence in depth. -/
def tpIsPropType (env : Environment) (t : Expr) : IO Bool := do
  let (b, _) ← (Meta.isProp t).run'.toIO
    { fileName := "<fingerprint>", fileMap := default, maxRecDepth := 100000 } { env }
  return b

/-- The mutual group (`InductiveVal.all`, in declaration order) of the non-library inductive that `n` belongs to:
`n` is the inductive itself (also as a projection's structure), one of its constructors or one of its recursors.
`none` for a library constant and for anything else. -/
def tpLocalGroup (env : Environment) (n : Name) : Option (List Name) :=
  if tpIsLib env n then none else
  match env.find? n with
  | some (.inductInfo v) => some v.all
  | some (.ctorInfo v) =>
    match env.find? v.induct with
    | some (.inductInfo iv) => some iv.all
    | _ => none
  | some (.recInfo v) => some v.all
  | _ => none

/-- One local inductive, as its declaration block serializes it; every `Expr` is already `deltaExpand`ed. -/
structure TpInd where
  name : Name
  lps : List Name
  type : Expr
  numParams : Nat
  numIndices : Nat
  numNested : Nat
  isRec : Bool
  isUnsafe : Bool
  isReflexive : Bool
  /-- In declaration order: name, `numFields`, type. -/
  ctors : List (Name × Nat × Expr)

/-- The declaration closure of a statement (`tpBuildCtx`): what the serializer needs beyond the term itself. -/
structure TpCtx where
  /-- Group key (the first name of `all`) → the group's inductives, in `all` order. -/
  groups : Std.HashMap Name (List TpInd) := {}
  /-- Every inductive, constructor and recursor name met → its group key. -/
  groupOf : Std.HashMap Name Name := {}
  /-- Non-library theorem → (its level parameters, its expanded type). -/
  aux : Std.HashMap Name (List Name × Expr) := {}

/-- Tree size of an expression (what `tpSer` would walk, an auxiliary proof's type inlined at each occurrence),
memoized (DAG-linear), saturating at `tpCap + 1`. -/
partial def tpSize (aux : Std.HashMap Name (List Name × Expr)) (e : Expr) : TpSizeM Nat := do
  if let some n := (← get).1[e]? then return n
  let n ← match e with
    | .app f a => pure <| 1 + (← tpSize aux f) + (← tpSize aux a)
    | .lam _ t b _ => pure <| 1 + (← tpSize aux t) + (← tpSize aux b)
    | .forallE _ t b _ => pure <| 1 + (← tpSize aux t) + (← tpSize aux b)
    | .letE _ t v b _ => pure <| 1 + (← tpSize aux t) + (← tpSize aux v) + (← tpSize aux b)
    | .mdata _ b => tpSize aux b
    | .proj _ _ b => pure <| 1 + (← tpSize aux b)
    | .sort u => pure <| 1 + (← tpLevelSize u)
    | .const n us =>
      match aux[n]? with
      | some (lps, t) => pure <| 1 + (← tpSize aux (t.instantiateLevelParams lps us))
      | none => pure <| 1 + (← us.foldlM (fun acc u => do pure (acc + (← tpLevelSize u))) 0)
    | _ => pure 1
  let n := min n (tpCap + 1)
  modify fun (m, lm) => (m.insert e n, lm)
  return n

/-- The size of the whole serialization: the statement plus every declaration block's types, one memo. -/
def tpTotalSize (ctx : TpCtx) (e : Expr) : Nat :=
  let act : TpSizeM Nat := do
    let mut n ← tpSize ctx.aux e
    for (_, inds) in ctx.groups.toList do
      for v in inds do
        n := n + (← tpSize ctx.aux v.type)
        for (_, _, t) in v.ctors do
          n := n + (← tpSize ctx.aux t)
    return min n (tpCap + 1)
  Id.run (act.run' ({}, {}))

/-- The first thing left after unfolding that cannot be hashed: `sorryAx`, a non-library constant or projection
structure that is neither a local inductive's (`tpLocalGroup`) nor a theorem (`tpIsProof`), or a free
or meta variable. Memoized on visited subterms. -/
partial def tpOffense (env : Environment) (e : Expr) : StateM (Std.HashSet Expr) (Option (String × String)) := do
  if (← get).contains e then return none
  modify (·.insert e)
  match e with
  | .const n _ =>
    if n == ``sorryAx then return some ("sorryAx", "sorry")
    if tpIsLib env n || tpIsProof env n || (tpLocalGroup env n).isSome then return none
    return some (n.toString, tpKind (env.find? n))
  | .proj s _ b =>
    if tpIsLib env s || (tpLocalGroup env s).isSome then tpOffense env b
    else return some (s.toString, tpKind (env.find? s))
  | .fvar _ => return some ("free-variable", "fvar")
  | .mvar _ => return some ("metavariable", "mvar")
  | .app f a => return (← tpOffense env f) <|> (← tpOffense env a)
  | .lam _ t b _ => return (← tpOffense env t) <|> (← tpOffense env b)
  | .forallE _ t b _ => return (← tpOffense env t) <|> (← tpOffense env b)
  | .letE _ t v b _ => return (← tpOffense env t) <|> (← tpOffense env v) <|> (← tpOffense env b)
  | .mdata _ b => tpOffense env b
  | _ => return none

/-- The non-library constant names in `e` (`.const` names and `.proj` structures, repeats possible), memoized on
visited subterms. -/
partial def tpLocals (env : Environment) (e : Expr) : StateM (Std.HashSet Expr × Array Name) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a) => (s.insert e, a)
  match e with
  | .const n _ => unless tpIsLib env n do modify fun (s, a) => (s, a.push n)
  | .proj s _ b => do
    unless tpIsLib env s do modify fun (st, a) => (st, a.push s)
    tpLocals env b
  | .app f a => do tpLocals env f; tpLocals env a
  | .lam _ t b _ => do tpLocals env t; tpLocals env b
  | .forallE _ t b _ => do tpLocals env t; tpLocals env b
  | .letE _ t v b _ => do tpLocals env t; tpLocals env v; tpLocals env b
  | .mdata _ b => tpLocals env b
  | _ => pure ()

/-- `deltaExpand` of every non-library definition in `e` (the one unfolding, used for the statement and for every
type in its declaration closure). -/
def tpExpand (env : Environment) (e : Expr) : IO Expr := do
  let (e', _) ← (deltaExpand e (fun n => !tpIsLib env n && tpIsDef env n)).toIO
    { fileName := "<fingerprint>", fileMap := default, maxRecDepth := 100000 } { env }
  return e'

/-- The declaration closure of the expanded statement `e`, to a fixpoint: every non-library theorem it (or the
closure) mentions, with its expanded type (which must be a Prop: `non-prop-theorem` refuses), and every local
inductive group, with the expanded type of each inductive and constructor. Every expression in the closure is
`tpOffense`-checked like the statement; the first offense found refuses (`.error "<what> <kind>"`). -/
partial def tpBuildCtx (env : Environment) (e : Expr) : IO (Except String TpCtx) := do
  let mut ctx : TpCtx := {}
  let mut work : Array Expr := #[e]
  let mut i := 0
  while i < work.size do
    let cur := work[i]!
    i := i + 1
    if let some (c, k) := Id.run ((tpOffense env cur).run' {}) then
      return .error s!"{c} {k}"
    let (_, _, names) := Id.run ((tpLocals env cur).run ({}, #[]))
    for n in names do
      if tpIsProof env n then
        unless ctx.aux.contains n do
          let some ci := env.find? n | return .error s!"{n} missing-constant"
          unless ← tpIsPropType env ci.type do return .error s!"{n} non-prop-theorem"
          let t ← tpExpand env ci.type
          ctx := { ctx with aux := ctx.aux.insert n (ci.levelParams, t) }
          work := work.push t
      else if let some all := tpLocalGroup env n then
        let some key := all.head? | return .error s!"{n} empty-inductive-group"
        ctx := { ctx with groupOf := ctx.groupOf.insert n key }
        unless ctx.groups.contains key do
          let mut inds : Array TpInd := #[]
          for iname in all do
            let some (.inductInfo v) := env.find? iname | return .error s!"{iname} missing-inductive"
            let t ← tpExpand env v.type
            work := work.push t
            let mut ctors : Array (Name × Nat × Expr) := #[]
            for cname in v.ctors do
              let some (.ctorInfo cv) := env.find? cname | return .error s!"{cname} missing-constructor"
              let ct ← tpExpand env cv.type
              work := work.push ct
              ctors := ctors.push (cname, cv.numFields, ct)
            inds := inds.push { name := iname, lps := v.levelParams, type := t, numParams := v.numParams,
                                numIndices := v.numIndices, numNested := v.numNested, isRec := v.isRec,
                                isUnsafe := v.isUnsafe, isReflexive := v.isReflexive, ctors := ctors.toList }
          ctx := { ctx with groups := ctx.groups.insert key inds.toList }
  return .ok ctx

/-- Injective: every component is self-delimiting (a quoted string, or `#` and a number). -/
partial def tpSerName : Name → String
  | .anonymous => "_"
  | .str p s => tpSerName p ++ "." ++ s.quote
  | .num p n => tpSerName p ++ "#" ++ toString n

/-- Serializer state: the output so far, and the local inductive groups met, in order of first occurrence. -/
structure TpSt where
  out : String := ""
  groups : Array Name := #[]
  seen : Std.HashSet Name := {}

abbrev TpSerM := StateT TpSt (Except String)

def tpEmit (s : String) : TpSerM Unit := modify fun st => { st with out := st.out ++ s }

/-- Record group `g` for a declaration block, once. -/
def tpNote (g : Name) : TpSerM Unit := modify fun st =>
  if st.seen.contains g then st else { st with groups := st.groups.push g, seen := st.seen.insert g }

partial def tpSerLevel (lps : List Name) : Level → TpSerM Unit
  | .zero => tpEmit "z"
  | .succ l => do tpEmit "(S "; tpSerLevel lps l; tpEmit ")"
  | .max a b => do tpEmit "(M "; tpSerLevel lps a; tpEmit " "; tpSerLevel lps b; tpEmit ")"
  | .imax a b => do tpEmit "(I "; tpSerLevel lps a; tpEmit " "; tpSerLevel lps b; tpEmit ")"
  | .param n => match lps.idxOf? n with
    | some i => tpEmit s!"(P {i})"
    | none => throw s!"level-param-{n}"
  | .mvar _ => throw "level-metavariable"

def tpSerBi : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

/-- Appends to the state string (linear, so a deep term is not re-copied at every level). A non-library theorem
(`ctx.aux`) is serialized as `(prf <its type, level-instantiated>)`, name and proof dropped; a local inductive's
constant or projection structure (`ctx.groupOf`) is serialized as any constant is, and its group is noted for a
declaration block (`tpSerBlocks`). -/
partial def tpSer (ctx : TpCtx) (lps : List Name) : Expr → TpSerM Unit
  | .bvar i => tpEmit s!"(b {i})"
  | .fvar _ => throw "free-variable"
  | .mvar _ => throw "metavariable"
  | .sort u => do tpEmit "(s "; tpSerLevel lps u; tpEmit ")"
  | .const n us => do
    match ctx.aux[n]? with
    | some (tlps, t) => do tpEmit "(prf "; tpSer ctx lps (t.instantiateLevelParams tlps us); tpEmit ")"
    | none =>
      if let some g := ctx.groupOf[n]? then tpNote g
      tpEmit s!"(c {tpSerName n} ["
      let mut first := true
      for u in us do
        unless first do tpEmit " "
        first := false
        tpSerLevel lps u
      tpEmit "])"
  | .app f a => do tpEmit "(a "; tpSer ctx lps f; tpEmit " "; tpSer ctx lps a; tpEmit ")"
  | .lam _ t b bi => do tpEmit s!"(l {tpSerBi bi} "; tpSer ctx lps t; tpEmit " "; tpSer ctx lps b; tpEmit ")"
  | .forallE _ t b bi => do
    tpEmit s!"(p {tpSerBi bi} "; tpSer ctx lps t; tpEmit " "; tpSer ctx lps b; tpEmit ")"
  | .letE _ t v b nd => do
    tpEmit "(t "; tpSer ctx lps t; tpEmit " "; tpSer ctx lps v; tpEmit " "; tpSer ctx lps b; tpEmit s!" {nd})"
  | .lit (.natVal n) => tpEmit s!"(n {n})"
  | .lit (.strVal s) => tpEmit s!"(str {s.quote})"
  | .mdata _ e => tpSer ctx lps e
  | .proj s i e => do
    if let some g := ctx.groupOf[s]? then tpNote g
    tpEmit s!"(j {tpSerName s} {i} "; tpSer ctx lps e; tpEmit ")"

/-- One inductive's declaration block, its expressions numbered by ITS level parameters:
`(ind <name> <#lps> <type> <numParams> <numIndices> <numNested> <isRec> <isUnsafe> <isReflexive> (ctor <name>
<numFields> <type>)…)`. -/
def tpSerInd (ctx : TpCtx) (v : TpInd) : TpSerM Unit := do
  tpEmit s!"(ind {tpSerName v.name} {v.lps.length} "
  tpSer ctx v.lps v.type
  tpEmit s!" {v.numParams} {v.numIndices} {v.numNested} {v.isRec} {v.isUnsafe} {v.isReflexive}"
  for (c, nf, t) in v.ctors do
    tpEmit s!" (ctor {tpSerName c} {nf} "
    tpSer ctx v.lps t
    tpEmit ")"
  tpEmit ")"

/-- After the statement, from group `i` on: one ` (grp <ind>…)` block per local inductive group, in order of first
occurrence in the serialization so far; a block's own types may note further groups, which follow. -/
partial def tpSerBlocks (ctx : TpCtx) (i : Nat) : TpSerM Unit := do
  let some g ← modifyGet fun st => (st.groups[i]?, st) | return
  let some inds := ctx.groups[g]? | throw s!"group-{g}-missing"
  tpEmit " (grp"
  for v in inds do
    tpEmit " "
    tpSerInd ctx v
  tpEmit ")"
  tpSerBlocks ctx (i + 1)

/-- The fingerprint of the closed term `e0` (whose level parameters are `lps`) in `env`: `.ok <serialization>` or
`.error "<what> <why>"` (a refusal). Self-contained: it needs only `env` and `tpRoots`, so a loader that builds `env`
some other way can call it. The serialization is the statement's, then its declaration blocks; with no local
inductive it is the statement's alone, byte-identical to the pre-closure serializer's. -/
def tpFingerprintExpr (env : Environment) (lps : List Name) (e0 : Expr) : IO (Except String String) := do
  let e ← tpExpand env e0
  match ← tpBuildCtx env e with
  | .error what =>
    let uses := e0.getUsedConstants.filter (!tpIsLib env ·) |>.toList.map toString
    return .error s!"{what} (statement uses: {", ".intercalate uses})"
  | .ok ctx =>
    let n := tpTotalSize ctx e
    if n > tpCap then
      return .error s!"too-large {n} nodes (counted up to the cap {tpCap} + 1)"
    let act : TpSerM Unit := do tpSer ctx lps e; tpSerBlocks ctx 0
    match act.run {} with
    | .error msg => return .error s!"{msg} unserializable"
    | .ok ((), st) => return .ok st.out

/-- Type mode: the fingerprint of `ci`'s statement (its TYPE). -/
def tpFingerprint (env : Environment) (ci : ConstantInfo) : IO (Except String String) :=
  tpFingerprintExpr env ci.levelParams ci.type

/-- Value mode: the fingerprint of a `def S : Prop := body`'s VALUE, unfolded and serialized exactly as type mode
treats a theorem's type, with the level parameters numbered by `S`'s own. So `theorem t : S` (type mode, where `S` is
a non-library definition and unfolds to `body`), `theorem t' : body` and `S` here give the same string. Anything but
a definition whose type is literally `Prop` is refused: a theorem, axiom, opaque, inductive or a missing value, and a
definition of any other type (`ℕ`, `ℕ → Prop`, `Type`). -/
def tpFingerprintValue (env : Environment) (ci : ConstantInfo) : IO (Except String String) := do
  match ci with
  | .defnInfo d =>
    if d.type.consumeMData != .sort .zero then
      return .error "value-mode-not-prop def (value mode needs a `def … : Prop`; this definition's type is not Prop)"
    tpFingerprintExpr env ci.levelParams d.value
  | _ => return .error s!"value-mode-not-a-def {tpKind (some ci)} (value mode needs a `def … : Prop`)"
""".replace("__CAP__", str(SIZE_CAP))

_CALLBACK = """
def tpNonce : String := "__NONCE__"
def tpValueMode : Bool := __VALUE_MODE__

open Lean Meta Elab Term in
def TelperionReplay.callback__CLOSURE_PARAM__ : TermElabM Unit := do
  let env ← getEnv
__LIST_DECLARED__
  for t in (__TARGETS__ : List Name) do
    match env.find? t with
    | none => IO.println s!"FP-MISSING {tpNonce} {t}"
    | some ci =>
      match ← (if tpValueMode then tpFingerprintValue env ci else tpFingerprint env ci) with
      | .error why => IO.println s!"FP-REFUSED {tpNonce} {t} {why}"
      | .ok s => IO.println s!"FP-BEGIN {tpNonce} {t}\\n{s}\\nFP-END {tpNonce} {t}"
  IO.println s!"FP-DONE {tpNonce}"
"""

# With `list_declared`: before the fingerprints, the target module's OWN constants, read from the replayed closure
# (`TelperionReplay.Closure.target`), one `FP-DECL <nonce> theorem|propdef|other <name>` line each for every name that
# is not internal (`_proof_1`, `_private`, ...): a theorem, a definition whose type is literally `Prop`, or anything else.
_LIST_DECLARED = """  for n in c.target do
    unless n.isInternal do
      match env.find? n with
      | some (.thmInfo _) => IO.println s!"FP-DECL {tpNonce} theorem {n}"
      | some (.defnInfo d) =>
        IO.println s!"FP-DECL {tpNonce} {if d.type.consumeMData == .sort .zero then "propdef" else "other"} {n}"
      | _ => IO.println s!"FP-DECL {tpNonce} other {n}\""""

#: ``type``: a constant's TYPE (what a theorem states). ``value``: a ``def … : Prop``'s VALUE (what a statement
#: definition says), so that a frozen ``def S : Prop`` and an artifact's ``theorem t : S`` can be compared.
MODES = ("type", "value")


def _check_mode(mode: str) -> None:
    if mode not in MODES:
        raise ValueError(f"fingerprint mode must be one of {MODES}, not {mode!r}")


def _names(names) -> str:
    return "[" + ", ".join(lean_name_literal(n) for n in names) + "]"


def render_fingerprint_callback(targets: list[str], nonce: str,
                                library_roots: tuple[str, ...] = LIBRARY_ROOTS, mode: str = "type",
                                list_declared: bool = False) -> str:
    """The replay callback that prints, per target, one nonce'd ``FP-BEGIN``/``FP-END`` block, ``FP-REFUSED`` or
    ``FP-MISSING``, then ``FP-DONE <nonce>``. Trusted code, elaborated before the replay. With `list_declared` it
    takes the replayed closure (``callback_takes_closure``) and first prints the target module's own theorems and
    ``Prop`` definitions (``FP-DECL``; `parse_declared`)."""
    _check_mode(mode)
    return (ROOTS_DEF.replace("__ROOTS__", _names(library_roots)) + HELPERS
            + _CALLBACK.replace("__NONCE__", nonce).replace("__VALUE_MODE__", "true" if mode == "value" else "false")
            .replace("__CLOSURE_PARAM__", " (c : TelperionReplay.Closure)" if list_declared else "")
            .replace("__LIST_DECLARED__", _LIST_DECLARED if list_declared else "")
            .replace("__TARGETS__", _names(targets)))           # last: a target name is data, never re-scanned


def render_fingerprint_section(targets: list[str], nonce: str, ns: str, *, library_roots: tuple[str, ...] = LIBRARY_ROOTS,
                               mode: str = "type", list_declared: bool = False) -> str:
    """K-1 K1-3: `render_fingerprint_callback`'s text as a composite section (`lean_replay.as_section`)."""
    return lean_replay.as_section(render_fingerprint_callback(targets, nonce, library_roots=library_roots, mode=mode,
                                                              list_declared=list_declared), ns)


def parse_declared(output: str, nonce: str) -> dict[str, list[str]]:
    """{"theorem": [...], "propdef": [...], "other": [...]} from the ``FP-DECL <nonce> <kind> <name>`` lines
    (`list_declared`)."""
    out: dict[str, list[str]] = {"theorem": [], "propdef": [], "other": []}
    for ln in output.splitlines():
        parts = ln.split(" ", 3)
        if parts[0] == "FP-DECL" and len(parts) == 4 and parts[1] == nonce and parts[2] in out:
            out[parts[2]].append(parts[3])
    return out


def parse_fingerprints(output: str, nonce: str) -> dict[str, str]:
    """Map each target to the sha256 hex of its serialization (the text between its markers, stripped).

    Every line starting with ``FP-`` is a marker and must carry ``nonce``; the last marker must be the only
    ``FP-DONE``. Raises ValueError on a foreign marker, a missing or early ``FP-DONE``, a duplicate block, an
    ``FP-MISSING`` or ``FP-REFUSED`` target, an unterminated block, or an empty serialization."""
    lines = output.splitlines()
    marks = [(i, ln.split(" ", 2)) for i, ln in enumerate(lines) if ln.startswith("FP-")]
    foreign = [lines[i] for i, parts in marks if len(parts) < 2 or parts[1] != nonce]
    if foreign:
        raise ValueError(f"marker without this run's nonce (spoofed output?): {foreign[0][:200]!r}")
    dones = [i for i, parts in marks if parts[0] == "FP-DONE"]
    if len(dones) != 1 or dones[0] != marks[-1][0]:
        raise ValueError(f"expected exactly one FP-DONE {nonce}, after every other marker; got {len(dones)}")
    rest = {i: parts[2] if len(parts) > 2 else "" for i, parts in marks}
    missing = [rest[i] for i, parts in marks if parts[0] == "FP-MISSING"]
    if missing:
        raise ValueError(f"target not found: {', '.join(missing)}")
    refused = [rest[i] for i, parts in marks if parts[0] == "FP-REFUSED"]
    if refused:
        raise ValueError("refused (fail closed: the statement cannot be hashed faithfully; <target> <what> <why>): "
                         + "; ".join(refused))
    out: dict[str, str] = {}
    begins = [i for i, parts in marks if parts[0] == "FP-BEGIN"]
    for i in begins:
        target = rest[i]
        try:
            end = lines.index(f"FP-END {nonce} {target}", i + 1)
        except ValueError:
            raise ValueError(f"unterminated fingerprint block for {target}") from None
        if any(i < j < end for j, _ in marks):
            raise ValueError(f"marker inside the fingerprint block for {target}")
        canon = "\n".join(lines[i + 1:end]).strip()
        if not canon:
            raise ValueError(f"empty serialization for {target}")
        if target in out:
            raise ValueError(f"duplicate fingerprint block for {target}")
        out[target] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return out


def _precheck(project: Path, library_roots: tuple[str, ...]) -> None:
    """Refuse a project (outside ``.lake``/``.git``) with a symlink, or a directory or ``.lean`` file named after a
    library root. Under replay such modules could only be untrusted targets anyway; this check is cheap and runs
    first."""
    for dirpath, dirnames, filenames in os.walk(project):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", ".git"))
        for name in dirnames + sorted(filenames):
            p = Path(dirpath, name)
            if p.is_symlink():
                raise ValueError(f"project contains a symlink ({p}); refusing, since it could bring in modules under "
                                 "a library root")
        spoofed = [Path(dirpath, d) for d in dirnames if d in library_roots]
        spoofed += [Path(dirpath, f) for f in filenames if f.endswith(".lean") and f[:-5] in library_roots]
        if spoofed:
            raise ValueError(f"project declares modules under a library root ({', '.join(map(str, spoofed))}); they "
                             "would be trusted as library and never unfolded")


class Fingerprints(dict):
    """target -> sha256 of its serialized statement; ``olean_sha256``/``olean_closure`` bind the replayed closure."""

    def __init__(self, fps=(), olean_sha256=None, olean_closure=(), axioms=None, mode="type",
                 trusted_env_sha256=None, declared=None):
        super().__init__(fps)
        self.mode: str = mode
        #: `lean_replay.trusted_env_digest` of the trusted env the run was verified against.
        self.trusted_env_sha256: str | None = trusted_env_sha256
        #: With `list_declared`: the target module's own theorems and Prop definitions (`parse_declared`).
        self.declared: dict[str, list[str]] | None = declared
        #: With `list_declared` on a body: name -> (line, column) of each recorded declaration range (`parse_ranges`).
        self.ranges: dict[str, tuple[int, int]] | None = None
        self.olean_sha256: str | None = olean_sha256
        self.olean_closure: list = [list(e) for e in olean_closure]
        self.axioms: list | None = list(axioms) if axioms is not None else None
        #: Run on a below-floor env under this exceptions-file project (K-0b C7), else None.
        self.excepted: str | None = None


def _compile_body(body: str, module: str, cdir: Path, search: list[str], prefix: list[str], lean: str,
                  timeout: int, memory_mb: int | None) -> Path:
    """Compile `body` as `module` into `cdir/build` with the pinned lean (no lake); return the olean.
    K-0b C8: the build itself is build_module (checks/build.py since C11; the same command); the errors here are as
    before."""
    from .build import build_module
    try:
        res = build_module(body, module, workdir=cdir, search=search, prefix=prefix, lean=lean, timeout=timeout,
                           memory_mb=memory_mb, runner=run_lean)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError(f"body compile did not finish: {exc}") from None
    if not res.ok:
        raise ValueError(f"body did not compile (exit {res.rc}{'' if res.olean.is_file() else ', no olean written'}):"
                         f"\n{res.output[-4000:]}")
    return res.olean


# Fix round 2 (Ruling 19): the declaration ranges a compiled module RECORDS for its constants (`Lean.declRangeExt`),
# read as data from its .olean by a trusted script that imports only `Lean`, so that a statement constant can be bound
# to the line of the text that declared it. The entries are decoded with `unsafeCast` to `Name × DeclarationRanges`,
# trusting the bytes the way every .olean read does; the olean is our own compile of a grammar-checked statement file.
_RANGES_SCRIPT = """import Lean
open Lean
unsafe def tpRanges : IO Unit := do
  let (md, _) ← readModuleData __OLEAN__
  for (n, es) in md.entries do
    if n == `Lean.declRangeExt then
      for e in es do
        let (c, r) : Name × DeclarationRanges := unsafeCast e
        IO.println s!"FP-RANGE __NONCE__ {r.range.pos.line} {r.range.pos.column} {c}"
  IO.println "FP-RANGES-DONE __NONCE__"
#eval tpRanges
"""


def parse_ranges(output: str, nonce: str) -> dict[str, tuple[int, int]]:
    """name -> (line, column) of the declaration ranges `_RANGES_SCRIPT` printed; ValueError without its final
    ``FP-RANGES-DONE <nonce>`` line or on a name recorded twice."""
    lines = output.splitlines()
    if f"FP-RANGES-DONE {nonce}" not in lines:
        raise ValueError(f"the declaration-range read did not finish: {output[-1500:]!r}")
    out: dict[str, tuple[int, int]] = {}
    for ln in lines:
        parts = ln.split(" ", 4)
        if len(parts) == 5 and parts[0] == "FP-RANGE" and parts[1] == nonce:
            if parts[4] in out:
                raise ValueError(f"declaration range recorded twice for {parts[4]}")
            out[parts[4]] = (int(parts[2]), int(parts[3]))
    return out


def _read_decl_ranges(olean: Path, cdir: Path, prefix: list[str], pinned, timeout: int) -> tuple[dict, str]:
    """(`parse_ranges` of `olean`, the sha256 of the bytes read). The caller checks that sha against the replay's."""
    sha = hashlib.sha256(olean.read_bytes()).hexdigest()
    nonce = secrets.token_hex(16)
    script = cdir / "Ranges.lean"
    script.write_text(_RANGES_SCRIPT.replace("__NONCE__", nonce).replace("__OLEAN__", lean_string_literal(str(olean))),
                      encoding="utf-8")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    try:
        rc, out = run_lean([*prefix, "env", f"LEAN_PATH={os.pathsep.join(pinned.entries)}", pinned.lean, str(script)],
                           cdir, timeout, env=env)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError(f"the declaration-range read did not finish: {exc}") from None
    if rc != 0:
        raise ValueError(f"the declaration-range read failed (exit {rc}): {out[-1500:]}")
    return parse_ranges(out, nonce), sha


def _fingerprint(project: Path, imports: list[str], targets: list[str], wrapper: list[str] | None, timeout: int,
                 body: str | None = None, trusted: list[str] | None = None, trusted_env: Path | None = None,
                 expect_body_olean: str | None = None, manifest=None, untrusted_paths=(),
                 elan_home=None, memory_mb: int | None = lean_replay.DEFAULT_MEMORY_MB,
                 mode: str = "type", list_declared: bool = False, allow_excepted: bool = False,
                 excepted_for: "lean_replay.ExceptedFor | None" = None,
                 prebuilt: "Prebuilt | None" = None) -> Fingerprints:
    """Compile ``body`` (if given) as a randomly named module in a private temp dir, then replay the untrusted
    imports (or the body) and fingerprint ``targets`` in the replay callback, in ``mode`` (``MODES``). ``trusted``
    and ``expect_body_olean`` override the trusted prefixes given to the script and the expected body olean (tests
    only). B-2c2: with ``prebuilt`` (a FOREIGN statement built in the door) nothing is compiled and no range is read
    here; the replay's untrusted path is the prebuilt build dir alone."""
    _check_mode(mode)
    project = Path(project)
    _precheck(project, LIBRARY_ROOTS)
    pinned = pinned_env(trusted_env, elan_home, allow_excepted=allow_excepted, excepted_for=excepted_for)
    prefix = default_wrapper() if wrapper is None else list(wrapper)
    if prebuilt is not None:
        if os.path.realpath(prebuilt.env_root) != os.path.realpath(pinned.root):
            raise ValueError(OTHER_ENV)
        if tuple(untrusted_paths):                              # Q-6: the caller refuses first; held here too
            raise ValueError("untrusted olean dirs are refused with a prebuilt build")
    # a project that IS the pinned env adds no submission dir: its own build dir is a trusted prefix
    proj = None if os.path.realpath(project) == pinned.root else project
    untrusted = [] if prebuilt is not None else submission_paths(proj, untrusted_paths)
    cdir = Path(tempfile.mkdtemp(prefix="telperion_fp_")) if body is not None and prebuilt is None else None
    ranges, ranges_sha, module = None, None, None
    try:
        expect = None
        if prebuilt is not None:
            module = prebuilt.module
            if list_declared:
                ranges, ranges_sha = dict(prebuilt.ranges), prebuilt.olean_sha256
            untrusted = [os.path.realpath(prebuilt.build_dir)]
            imports = [module]
            if expect_body_olean is not None:
                expect = {module: expect_body_olean}
        elif body is not None:
            module = f"{BODY_MODULE}_{secrets.token_hex(8)}"
            body_olean = _compile_body(body, module, cdir, [*pinned.entries, *untrusted], prefix, pinned.lean,
                                       timeout, memory_mb)
            if list_declared:
                ranges, ranges_sha = _read_decl_ranges(body_olean, cdir, prefix, pinned, timeout)
            untrusted = [os.path.realpath(cdir / "build"), *untrusted]
            imports = [module]
            if expect_body_olean is not None:
                expect = {module: expect_body_olean}
        search = [*pinned.entries, pinned.libdir, *untrusted]
        trusted_imps, replayed = [], []
        for m in imports:
            f = resolve_olean(search, m)
            (trusted_imps if f and under_prefix(f, pinned.prefixes) else replayed).append(m)
        nonce = secrets.token_hex(16)                           # only now: the body compile cannot have seen it
        r = lean_replay.run_replay(replayed, render_fingerprint_callback(targets, nonce, mode=mode,
                                                                         list_declared=list_declared), project=None,
                                   untrusted_paths=untrusted, trusted_imports=["Mathlib", *trusted_imps],
                                   trusted_env=pinned.root, manifest=manifest, elan_home=elan_home, wrapper=prefix,
                                   timeout=timeout, allow_sorry=True, expect_oleans=expect,
                                   prefixes_override=trusted, memory_mb=memory_mb,
                                   callback_takes_closure=list_declared, allow_excepted=allow_excepted,
                                   excepted_for=excepted_for)
    finally:
        if cdir is not None:
            shutil.rmtree(cdir, ignore_errors=True)
    out = fingerprints_from_replay(r, nonce, targets, mode, list_declared=list_declared, body=body is not None)
    if ranges is not None:
        replayed_sha = next((e[2] for e in r.olean_closure if e[0] == module and e[1] == "olean"), None)
        if replayed_sha != ranges_sha:
            raise ValueError("the body olean whose declaration ranges were read is not the one replayed "
                             f"({str(ranges_sha)[:12]}... vs {str(replayed_sha)[:12]}...)")
    out.ranges = ranges
    return out


def fingerprints_from_replay(r, nonce: str, targets: list[str], mode: str, *, list_declared: bool = False,
                             body: bool = False) -> Fingerprints:
    """The Fingerprints of a replay run of `render_fingerprint_callback(targets, nonce, mode=mode, list_declared=...)`
    (a ``lean_replay.ReplayResult``, or a composite section's view of one, K-1), or ValueError as `_fingerprint` has
    always raised it. `body` names the body-compile case (its olean-mismatch is reported as body-olean-mismatch).
    Moved out of `_fingerprint` unchanged (K-1 K1-4) so that a composite section parses exactly as a separate run."""
    if r.status == "FAILED":
        ax = re.search(r"declares the axiom (\S+); refusing", r.detail)
        if ax:                                                  # Ruling 10: untrusted axioms never enter the env
            raise ValueError(f"refused: {ax.group(1)} axiom declared by an untrusted module; untrusted axioms are "
                             "refused by replay")
        detail = r.detail.replace("olean-mismatch", "body-olean-mismatch") if body else r.detail
        raise ValueError(f"replay refused: {detail}")
    if r.status != "OK":
        raise ValueError(f"fingerprint run failed: {r.detail}")
    fps = parse_fingerprints(r.output, nonce)
    keys = {t: t if t in fps else _escaped(t) for t in targets}
    absent = [t for t, k in keys.items() if k not in fps]
    if absent:
        raise ValueError(f"no fingerprint printed for {', '.join(absent)}:\n{r.output[-4000:]}")
    out = Fingerprints({t: fps[k] for t, k in keys.items()}, r.olean_sha256, r.olean_closure, r.axioms, mode,
                       getattr(r, "trusted_env_sha256", None),
                       parse_declared(r.output, nonce) if list_declared else None)
    out.excepted = r.excepted
    return out


def _escaped(target: str) -> str:
    """The target as Lean prints a Name (``Foo.«bar baz»``)."""
    try:
        return lean_name_literal(target)[1:]
    except ValueError:
        return target


def run_fingerprint(project: Path, imports: list[str], targets: list[str], wrapper: list[str] | None = None,
                    timeout: int = 1800, trusted_env: Path | None = None, manifest=None,
                    untrusted_paths=(), memory_mb: int | None = lean_replay.DEFAULT_MEMORY_MB,
                    mode: str = "type", allow_excepted: bool = False,
                    excepted_for: "lean_replay.ExceptedFor | None" = None) -> Fingerprints:
    """Fingerprint ``targets`` declared in ``imports`` (modules built in ``project``'s ``.lake/build/lib/lean`` or in
    ``untrusted_paths``; an import that resolves to a trusted .olean is imported instead), trusting only the pinned
    ``trusted_env`` (default ``$TELPERION_LEAN_ENV``). ``mode`` is ``"type"`` (a theorem's statement) or ``"value"``
    (a ``def … : Prop``'s value; anything else is refused)."""
    return _fingerprint(project, imports, targets, wrapper, timeout, trusted_env=trusted_env, manifest=manifest,
                        untrusted_paths=untrusted_paths, memory_mb=memory_mb, mode=mode,
                        allow_excepted=allow_excepted, excepted_for=excepted_for)


def _paired(input_kind, prebuilt) -> None:
    """B-2c2 (K-5): the kind first, by kind_of (fail closed), then its pairing with ``prebuilt``, before any Lean."""
    kind = kind_of(input_kind)
    if kind is InputKind.FOREIGN and prebuilt is None:
        raise ValueError(NEEDS_PREBUILT)
    if kind is InputKind.OWN and prebuilt is not None:
        raise ValueError(OWN_PREBUILT)


def run_statement_fingerprint(project: Path, text: str, target: str, *, mode: str, input_kind,
                              prebuilt: "Prebuilt | None" = None, wrapper: list[str] | None = None,
                              timeout: int = 1800, trusted_env: Path | None = None, manifest=None,
                              memory_mb: int | None = lean_replay.DEFAULT_MEMORY_MB,
                              untrusted_paths=(), allow_excepted: bool = False,
                              excepted_for: "lean_replay.ExceptedFor | None" = None) -> Fingerprints:
    """`run_fingerprint_on_text` for a STATEMENT file (step 5 Task 6, `mission freeze --fingerprints`): the whole
    `Fingerprints` (``trusted_env_sha256`` included) and, in ``declared``, the statement module's own theorems and
    ``Prop`` definitions as the replay sees them, so the caller can require the target to be its only one.

    B-2c2: ``input_kind`` is required. OWN compiles ``text`` here, with the caller's permissions (NOT A SANDBOX, see
    the module docstring); FOREIGN takes the door's build as ``prebuilt`` and compiles nothing."""
    _paired(input_kind, prebuilt)
    return _fingerprint(project, [], [target], wrapper, timeout, body=text, trusted_env=trusted_env,
                        manifest=manifest, memory_mb=memory_mb, mode=mode, untrusted_paths=untrusted_paths,
                        list_declared=True, allow_excepted=allow_excepted, excepted_for=excepted_for,
                        prebuilt=prebuilt)


def run_fingerprint_on_text(project: Path, text: str, target: str, wrapper: list[str] | None = None,
                            timeout: int = 1800, trusted_env: Path | None = None, manifest=None,
                            memory_mb: int | None = lean_replay.DEFAULT_MEMORY_MB, mode: str = "type",
                            untrusted_paths=(), allow_excepted: bool = False,
                            excepted_for: "lean_replay.ExceptedFor | None" = None, *, input_kind,
                            prebuilt: "Prebuilt | None" = None) -> str:
    """Fingerprint ``target`` as declared in the Lean source ``text``, compiled as its own module and then replayed,
    in ``mode`` (see ``run_fingerprint``). ``untrusted_paths`` are olean dirs the text may import from (replayed).

    B-2c2: ``input_kind`` is required. OWN compiles ``text`` here, with the caller's permissions (NOT A SANDBOX, see
    the module docstring); FOREIGN takes the door's build as ``prebuilt`` and compiles nothing."""
    _paired(input_kind, prebuilt)
    return _fingerprint(project, [], [target], wrapper, timeout, body=text, trusted_env=trusted_env,
                        manifest=manifest, memory_mb=memory_mb, mode=mode, untrusted_paths=untrusted_paths,
                        allow_excepted=allow_excepted, excepted_for=excepted_for, prebuilt=prebuilt)[target]
