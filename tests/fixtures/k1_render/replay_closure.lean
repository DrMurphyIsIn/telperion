import Mathlib
import Lean

open Lean Meta Elab Term

namespace TelperionReplay

def tag : String := "0123456789abcdef0123456789abcdef"
def targetModules : List Name := [`TpK]
/-- The realpath each target module must resolve to: in the list run, the submission's .olean Python resolved; in the
replay run, its private COPY, which Python hashed ("" when there is none). -/
def expectOleans : List (Name × String) := [(`TpK, "")]
def allowAxioms : Bool := false
def allowSorry : Bool := false
/-- List mode: only walk the untrusted closure and print the files it would read (`CLOSURE`); no replay. -/
def listOnly : Bool := false
def trustedPrefixes : List String := ["/trusted/lib/lean"]
def searchPath : List System.FilePath := (["/trusted/lib/lean", "/untrusted/build/lib/lean"] : List String).map System.FilePath.mk

/-- One protocol line: the tag, then `s` flattened to a single line. -/
def line (s : String) : IO Unit :=
  IO.println s!"{tag}-{(s.replace "\n" " ").replace "\r" " "}"

def isTrustedFile (f : System.FilePath) : IO Bool := do
  let r := (← IO.FS.realPath f).toString
  return trustedPrefixes.any fun pre =>
    r == pre || r.startsWith (if pre.endsWith "/" then pre else pre ++ "/")

/-- `m`'s `.olean` as an `import` resolves it (`SearchPath.findWithExt`: the first entry holding the package root),
or none. An `.olean` that only a later entry holds would not be imported; it is refused, not read. -/
def locate (m : Name) : ExceptT String IO (Option System.FilePath) := do
  if let some f ← SearchPath.findWithExt searchPath "olean" m then
    if ← f.pathExists then return some f
  for d in searchPath do
    let f := modToFilePath d m "olean"
    if ← f.pathExists then
      throw s!"module {m}: an import would not find {f} (an earlier search-path entry holds the package root {m.getRoot}); refusing"
  return none

/-- Why this process's own imports are not all trusted, if they are not. -/
def checkLoaded (env : Environment) : IO (Option String) := do
  for m in env.header.moduleNames do
    let f ← findOLean m
    unless ← isTrustedFile f do
      return some s!"untrusted-library-module {m} {f}: the check imported it from outside the trusted prefixes"
  return none

/-- The parts of a module's `.olean`, each mapped once: one for a plain file; exported, server and private for a
`module`, read with the earlier parts as dependency regions as `Lean/Environment.lean:2079-2093` does. -/
def readParts (f : System.FilePath) : IO (Array ModuleData) := do
  let main ← unsafe CompactedRegion.read (α := ModuleData) f #[]
  if !main.1.isModule then return #[main.1]
  let server ← unsafe CompactedRegion.read (α := ModuleData) (OLeanLevel.server.adjustFileName f) #[main.2]
  let priv ← unsafe CompactedRegion.read (α := ModuleData) (OLeanLevel.private.adjustFileName f) #[main.2, server.2]
  return #[main.1, server.1, priv.1]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- The private (last) part, after checking that the parts agree: the same imports and module flag, and every
constant of an earlier part in the private one with the same type and universe parameters and the same kind, except
that a theorem, definition or opaque may be exported as an axiom. -/
def checkParts (f : System.FilePath) (parts : Array ModuleData) : Except String ModuleData := do
  let some priv := parts.back? | throw s!"{f}: no module data"
  let mut byName : Std.HashMap Name ConstantInfo := {}
  for c in priv.constants do
    byName := byName.insert c.name c
  for d in parts.pop do
    unless d.isModule == priv.isModule && d.imports == priv.imports do
      throw s!"{f}: its parts disagree on the module flag or the imports"
    for c in d.constants do
      let some p := byName[c.name]?
        | throw s!"{f}: {c.name} is in an exported part but not in the private part"
      unless c.levelParams == p.levelParams && c.type.equal p.type do
        throw s!"{f}: {c.name} has a different type or universe parameters in an exported part"
      unless kind c == kind p || (kind c == "axiom" && ["theorem", "def", "opaque"].contains (kind p)) do
        throw s!"{f}: {c.name} is a {kind c} in an exported part but a {kind p} in the private part"
  return priv

structure Closure where
  modules : Array Name := #[]                       -- untrusted, in discovery order
  consts : Std.HashMap Name ConstantInfo := {}
  target : Array Name := #[]                        -- the target modules' own constants
  declared : Array Name := #[]                      -- axioms declared in the untrusted closure (allowAxioms only)
  needs : Array Name := #[]                         -- trusted modules this process did not import
  files : Array (Name × System.FilePath) := #[]     -- every untrusted file read, with its module
  moduleOf : Std.HashMap Name Name := {}            -- each untrusted constant's module (replay adds none)

/-- The target's import closure: trusted modules stop the walk, untrusted ones are read as data. -/
def collect (env : Environment) : ExceptT String IO Closure := do
  let mut todo : Array Name := targetModules.toArray.reverse
  let mut seen : NameSet := {}
  let mut out : Closure := {}
  repeat
    let some m := todo.back? | break
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let some f ← locate m
      | throw s!"module {m} has no .olean in the search path (build it first)"
    if targetModules.contains m then
      let real := (← IO.FS.realPath f).toString
      let expected := ((expectOleans.find? (·.1 == m)).map (·.2)).getD ""
      unless real == expected do
        throw s!"olean-mismatch {m} resolves to {real}, expected {expected}; refusing"
    if ← isTrustedFile f then
      if targetModules.contains m then
        throw s!"target module {m} resolves to the trusted .olean {f}; refusing"
      if listOnly then
        continue
      if (env.getModuleIdx? m).isNone then
        out := { out with needs := out.needs.push m }
      else
        let g ← findOLean m
        if (← IO.FS.realPath g) != (← IO.FS.realPath f) then
          throw s!"module {m}: the closure resolves it to {f} but the check imported {g}"
      continue
    if (env.getModuleIdx? m).isSome then
      throw s!"untrusted .olean {f} has the name of the trusted module {m}"
    let parts ← readParts f
    let data ← match checkParts f parts with
      | .ok d => pure d
      | .error e => throw e
    let names := if parts.size == 1 then #[f]
      else #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
    for g in names do
      out := { out with files := out.files.push (m, ← IO.FS.realPath g) }
    for i in data.imports do
      todo := todo.push i.module
    for c in data.constants do
      if out.consts.contains c.name then
        throw s!"constant {c.name} is declared twice in the untrusted closure"
      if let .axiomInfo _ := c then
        unless allowAxioms do
          throw s!"the untrusted module {m} declares the axiom {c.name}; refusing"
        out := { out with declared := out.declared.push c.name }
      out := { out with consts := out.consts.insert c.name c, moduleOf := out.moduleOf.insert c.name m }
      if targetModules.contains m then
        out := { out with target := out.target.push c.name }
    out := { out with modules := out.modules.push m }
  return out

/-!
The replay loop below is ported from Lean v4.35.0 `src/lean/Lean/Replay.lean` (`Lean.Kernel.Environment.replay`,
Copyright (c) 2023 Kim Morrison, released under Apache 2.0). Two changes:
- it adds to the elaborator's `Environment` through `Lean.Environment.addDeclCore` (`Lean/Environment.lean:699`,
  `doCheck := true`, which runs the kernel check), instead of to a bare `Kernel.Environment`. The reason is that
  `Environment.ofKernelEnv` drops the import's realization context, and tactics then fail
  (`Environment.realizeConst: realizedImportedConsts is empty`). Every declaration still goes to the kernel, and
  constructors and recursors are compared with the kernel-generated ones;
- a lookup that upstream does with `[n]!` or `unreachable!` throws instead of panicking with a default value.
-/
namespace Replay

structure State where
  env : Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT (Std.HashMap Name ConstantInfo) <| StateRefT State IO

def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

def lookup (n : Name) (why : String) : M ConstantInfo := do
  match (← read)[n]? with
  | some ci => pure ci
  | none => throw <| .userError s!"{n} ({why}) is not in the untrusted closure"

def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 0 d none with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throw <| .userError <| (← ex.toMessageData {} |>.toString)

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let ci ← lookup name "a constant to replay"
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo   info => addDecl (Declaration.defnDecl   info)
        | .thmInfo    info =>
          -- A theorem identical to one already present is skipped, as upstream (the present one stays).
          if let some (.thmInfo info') := (← get).env.find? ci.name then
            if info.name == info'.name && info.type == info'.type &&
              info.levelParams == info'.levelParams && info.all == info'.all then
              return
          addDecl (Declaration.thmDecl    info)
        | .axiomInfo  info => addDecl (Declaration.axiomDecl  info)
        | .opaqueInfo info => addDecl (Declaration.opaqueDecl info)
        | .inductInfo info =>
          let lparams := info.levelParams
          let nparams := info.numParams
          let all ← info.all.mapM fun n => lookup n s!"in the block of {name}"
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun ci => do
            let .inductInfo v := ci
              | throw <| .userError s!"{ci.name} in the block of {name} is not an inductive"
            pure (ci, ← v.ctors.mapM fun n => lookup n s!"a constructor of {ci.name}")
          for (_, ctors) in ctorInfo do
            for ctor in ctors do
              replayConstants ctor.getUsedConstantsAsSet
          let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
            { name := ci.name
              type := ci.type
              ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
          addDecl (Declaration.inductDecl lparams nparams types false)
        | .ctorInfo info =>
          modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          replayConstant `Eq
          addDecl (Declaration.quotDecl)
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw <| .userError s!"while replaying declaration '{name}':\n{ex}"

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read)[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read)[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

/-- Replay `newConstants` into `env`, kernel-checking each; unsafe and `partial` constants are skipped. -/
def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Environment) : IO Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := newConstants) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end Replay

/-!
`sameConst` is the derived `BEq ConstantInfo` of Lean v4.35.0, written out by hand, because v4.34.0-rc2 (through
v4.34.1) derives no `BEq` for `ConstantInfo`, `InductiveVal`, `QuotKind` or `QuotVal` (`deriving Inhabited` at
`src/lean/Lean/Declaration.lean:302, 416, 420, 439`). The fields are those of v4.35.0
`src/lean/Lean/Declaration.lean` (`ConstantVal` :95, `AxiomVal` :101, `DefinitionVal` :120, `TheoremVal` :142,
`OpaqueVal` :156, `InductiveVal` :261, `ConstructorVal` :328, `RecursorRule` :348, `RecursorVal` :357, `QuotVal` :418,
`ConstantInfo` :430). v4.34.0-rc2's file has the same fields; it differs only in those four `deriving` lines.
- It is at least as strict as the derived instance. Names, name lists, numbers and flags are compared with `==`, as
  the derived instance compares them. The enums `ReducibilityHints`, `DefinitionSafety` and `QuotKind` are matched
  constructor by constructor, with no wildcard for an equal pair. Every `Expr` (each type, value
  and recursor rule's right-hand side) is compared with `Expr.equal`, which takes binder names and annotations into
  account (`Lean/Expr.lean:814-819`). The derived instance uses `==`, that is `Expr.eqv`, which ignores binder
  annotations (`:804-812`).
- Every pattern is an anonymous constructor that names each field, so a toolchain that adds or drops a field does not
  compile this script (fail closed) rather than skip the field. A constructor pair not matched below is unequal.
-/
def sameCV : ConstantVal → ConstantVal → Bool
  | ⟨n, lps, t⟩, ⟨n', lps', t'⟩ => n == n' && lps == lps' && t.equal t'

def sameRule : RecursorRule → RecursorRule → Bool
  | ⟨c, nf, rhs⟩, ⟨c', nf', rhs'⟩ => c == c' && nf == nf' && rhs.equal rhs'

def sameRules : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | r :: rs, r' :: rs' => sameRule r r' && sameRules rs rs'
  | _, _ => false

def sameHints : ReducibilityHints → ReducibilityHints → Bool
  | .opaque, .opaque | .abbrev, .abbrev => true
  | .regular h, .regular h' => h == h'
  | _, _ => false

def sameSafety : DefinitionSafety → DefinitionSafety → Bool
  | .unsafe, .unsafe | .safe, .safe | .partial, .partial => true
  | _, _ => false

def sameQuotKind : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

/-- `a` and `b` are the same constant: the same constructor, and every field equal (see above). -/
def sameConst : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo ⟨c, u⟩, .axiomInfo ⟨c', u'⟩ => sameCV c c' && u == u'
  | .defnInfo ⟨c, v, h, s, all⟩, .defnInfo ⟨c', v', h', s', all'⟩ =>
    sameCV c c' && v.equal v' && sameHints h h' && sameSafety s s' && all == all'
  | .thmInfo ⟨c, v, all⟩, .thmInfo ⟨c', v', all'⟩ => sameCV c c' && v.equal v' && all == all'
  | .opaqueInfo ⟨c, v, u, all⟩, .opaqueInfo ⟨c', v', u', all'⟩ =>
    sameCV c c' && v.equal v' && u == u' && all == all'
  | .quotInfo ⟨c, k⟩, .quotInfo ⟨c', k'⟩ => sameCV c c' && sameQuotKind k k'
  | .inductInfo ⟨c, np, ni, all, ctors, nn, isRec, u, refl⟩,
    .inductInfo ⟨c', np', ni', all', ctors', nn', isRec', u', refl'⟩ =>
    sameCV c c' && np == np' && ni == ni' && all == all' && ctors == ctors' && nn == nn' && isRec == isRec' &&
      u == u' && refl == refl'
  | .ctorInfo ⟨c, ind, cidx, np, nf, u⟩, .ctorInfo ⟨c', ind', cidx', np', nf', u'⟩ =>
    sameCV c c' && ind == ind' && cidx == cidx' && np == np' && nf == nf' && u == u'
  | .recInfo ⟨c, all, np, ni, nmot, nmin, rules, k, u⟩, .recInfo ⟨c', all', np', ni', nmot', nmin', rules', k', u'⟩ =>
    sameCV c c' && all == all' && np == np' && ni == ni' && nmot == nmot' && nmin == nmin' &&
      sameRules rules rules' && k == k' && u == u'
  | _, _ => false

/-- Every replayed (not skipped) constant is in `after` exactly as `consts` gives it. The one exception is upstream's
skip: a theorem identical in name, type, universe parameters and `all` to one in `before` keeps that one. -/
def fidelity (before after : Environment) (consts : Std.HashMap Name ConstantInfo) : Except String Unit := do
  for (n, ci) in consts.toList do
    if ci.isUnsafe || ci.isPartial then continue
    let some ci' := after.find? n | throw s!"{n} is missing after replay"
    if sameConst ci ci' then continue
    if let (.thmInfo t, some (.thmInfo t0)) := (ci, before.find? n) then
      if t.name == t0.name && t.type == t0.type && t.levelParams == t0.levelParams && t.all == t0.all &&
          sameConst (.thmInfo t0) ci' then
        continue
    throw s!"{n}: the replayed {kind ci'} differs from the {kind ci} in its .olean"

end TelperionReplay

namespace TelperionProbe
open Lean Meta Elab Term

/-- Leading premise binders of a theorem type: up to the first explicit binder carrying the elaborator's arrow name
`a._@._internal._hyg.*` exactly. A macro's own scoped binder (`a._@.<Module>..._hygCtx...`) is a premise. -/
partial def premises : Expr → Nat
  | .forallE n _ b bi =>
    let v := extractMacroScopes n
    if bi == .default && n.hasMacroScopes && v.name == `a && v.ctx == `_internal && v.imported.isAnonymous then 0
    else premises b + 1
  | .mdata _ e => premises e
  | _ => 0

/-- The library roots (the fingerprint's): a constant is library iff it was imported from a module under one. -/
def roots : List Name := [`Init, `Lean, `Std, `Batteries, `Mathlib, `Aesop, `Qq, `ProofWidgets, `Plausible, `LeanSearchClient, `ImportGraph, `Lake, `Cli]

def isLib (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => roots.any (·.isPrefixOf (env.header.moduleNames[idx.toNat]!))
  | none => false

/-- The statement with every NON-library definition at its head, and at the head of every ∀-body, delta-expanded
(at most `fuel` steps along any path). A replayed definition has no module index, so it is never library and always
unfolds. `none` when the fuel runs out at a non-library definition head: the probe then refuses (fail closed) rather
than stop the telescope early. -/
partial def unfoldHeads (env : Environment) (fuel : Nat) : Expr → Option Expr
  | .forallE n t b bi => do return .forallE n t (← unfoldHeads env fuel b) bi
  | .mdata _ e => unfoldHeads env fuel e
  | e =>
    match e.getAppFn with
    | .const c us =>
      match env.find? c with
      | some (.defnInfo d) =>
        if isLib env c then some e
        else match fuel with
          | 0 => none
          | fuel + 1 => unfoldHeads env fuel ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)
      | _ => some e
    | _ => some e

/-- `p ∧ q`, dropping a side that is `True` (it has nothing to witness). -/
def conj (p q : Expr) : MetaM Expr :=
  if p.isConstOf ``True then pure q else if q.isConstOf ``True then pure p else mkAppM ``And #[p, q]

/-- The ∃-closure of `e` over its REDUCING ∀-telescope: `forallTelescopeReducing`, so a body that is not a ∀ is put in
whnf at the ambient transparency (the callback sets default) and opened if that exposes one (`id`, `¬`, `let`, a
beta-redex, any unfoldable head). A body that whnf leaves as `∧` or `↔` (inductives, which reduction cannot open) is
descended into, `a ↔ b` as `(a → b) ∧ (b → a)`. Every binder, data or proof, gets an `∃`, as in the witness probe. -/
partial def reducedClosure (e : Expr) : MetaM Expr :=
  forallTelescopeReducing e fun xs body => do
    let inner ← match (← whnf body).getAppFnArgs with
      | (``And, #[a, b]) => conj (← reducedClosure a) (← reducedClosure b)
      | (``Iff, #[a, b]) => conj (← reducedClosure (← mkArrow a b)) (← reducedClosure (← mkArrow b a))
      | _ => pure (mkConst ``True)
    let mut out := inner
    for x in xs.reverse do
      out ← mkAppM ``Exists #[← mkLambdaFVars #[x] out]
    return out

/-! The witness allowlist (fix rounds 2-3, Rulings 4-5): ATOMIC. A witness counts only if the statement, expanded by
`expandLocal` (the same term the reduced closure is built from) and walked like `reducedClosure` (the same reducing
telescope, the same ∧ / ↔ descent), has: (1) every hypothesis an atom or a conjunction of atoms, (2) every conclusion
an atom, and not all of them `True`, (3) every data binder of a library type, and no binder that is a proposition or
a predicate. An atom is a head in `okHeads` applied to library data with no proposition or predicate inside. -/

/-- The statement with every NON-library definition delta-expanded everywhere (the fingerprint's predicate), so a
local definition or instance cannot hide a proposition: the one term both the reduced closure and the walk use. -/
def expandLocal (ty : Expr) : MetaM Expr := do
  let env ← getEnv
  deltaExpand ty fun n => !isLib env n && env.find? n matches some (.defnInfo _)

/-- The heads an atom may have. -/
def okHeads : List Name := [``Eq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``True, ``Nat.le, ``Dvd.dvd]

def nonLib (n : Name) : MetaM (Option String) := do
  return if isLib (← getEnv) n then none else some s!"the non-library constant {n}"

/-- Why the data term `e` is not plain library data, or `none`: a subterm that is a proposition or a predicate (by its
type), or a non-library constant or structure. A proof is skipped (it carries no data); binders are instantiated, so
`inferType` never sees a loose bound variable. -/
partial def dataProblem (e : Expr) : MetaM (Option String) := do
  let ty ← inferType e
  if ← isProp ty then return none
  if ← isPropFormerType ty then return some s!"the proposition or predicate `{← ppExpr e}` inside data"
  match e with
  | .const n _ => nonLib n
  | .app .. =>
    for a in e.getAppArgs do
      if let some w ← dataProblem a then return some w
    match e.getAppFn with
    | .const n _ => nonLib n
    | .fvar _ => return none
    | f => dataProblem f
  | .lam n d b bi | .forallE n d b bi =>
    if let some w ← dataProblem d then return some w
    withLocalDecl n bi d fun x => dataProblem (b.instantiate1 x)
  | .letE _ t v b _ =>
    if let some w ← dataProblem t then return some w
    if let some w ← dataProblem v then return some w
    dataProblem (b.instantiate1 v)
  | .mdata _ b => dataProblem b
  | .proj sn _ b =>
    if let some w ← nonLib sn then return some w
    dataProblem b
  | _ => return none

/-- Why the proposition `t` is not an atom (a head in `okHeads` applied to library data), or `none`. -/
def atomProblem (what : String) (t : Expr) : MetaM (Option String) := do
  let t := t.consumeMData
  let .const n _ := t.getAppFn
    | return some s!"{what} `{← ppExpr t}` is not an atom (an allowed head applied to data)"
  unless okHeads.contains n do
    return some s!"{what} `{← ppExpr t}` is not an atom: its head {n} is not allowed"
  if n == ``Eq && t.getAppNumArgs == 3 then
    if (← whnf t.appFn!.appFn!.appArg!).isForall then
      return some s!"{what} `{← ppExpr t}` is a function equality (funext can hide an empty domain)"
  for a in t.getAppArgs do
    if let some w ← dataProblem a then return some s!"{what} `{← ppExpr t}` has {w}"
  return none

/-- Rule 1: a hypothesis is an atom or a conjunction of atoms (no →, ↔, ¬, ∀, ∃, ∨ inside). -/
partial def hypProblem (t : Expr) : MetaM (Option String) := do
  match t.consumeMData.getAppFnArgs with
  | (``And, #[a, b]) =>
    if let some w ← hypProblem a then return some w
    hypProblem b
  | _ => atomProblem "a hypothesis" t

/-- Rules 1 and 3 for the type `t` of a binder of the telescope. -/
def binderProblem (t : Expr) : MetaM (Option String) := do
  if ← isProp t then hypProblem t
  else if ← isPropFormerType t then
    return some s!"a binder of type `{← ppExpr t}` (a proposition or predicate variable)"
  else match ← dataProblem t with
    | some w => return some s!"a binder type `{← ppExpr t}` has {w}"
    | none => return none

/-- The first rule `e` breaks, and whether some conclusion it reached is not `True`; walked like `reducedClosure`. -/
partial def allowWalk (e : Expr) : MetaM (Option String × Bool) :=
  forallTelescopeReducing e fun xs body => do
    for x in xs do
      if let some w ← binderProblem (← inferType x) then return (some w, false)
    match (← whnf body).getAppFnArgs with
    | (``And, #[a, b]) =>
      let (w, s) ← allowWalk a
      if w.isSome then return (w, s)
      let (w', s') ← allowWalk b
      return (w', s || s')
    | (``Iff, #[a, b]) =>
      let (w, s) ← allowWalk (← mkArrow a b)
      if w.isSome then return (w, s)
      let (w', s') ← allowWalk (← mkArrow b a)
      return (w', s || s')
    | _ =>
      let c := body.consumeMData
      return (← atomProblem "the conclusion" c, !c.isConstOf ``True)

/-- Why the expanded statement `e` is outside the witness allowlist, or `none` (rule 2 includes: not only `True`). -/
def allowlistProblem (e : Expr) : MetaM (Option String) := withTransparency .default do
  let (w, said) ← allowWalk e
  if w.isSome then return w
  if !said then return some "the conclusion is `True`: it says nothing"
  return none

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- plausible's `TestResult`, as a value with no proof in it. -/
inductive Outcome where
  | success
  | gaveUp (n : Nat)
  | failure (xs : List String)

def outcome {p : Prop} : Plausible.TestResult p → Outcome
  | .success _ => .success
  | .gaveUp n => .gaveUp n
  | .failure _ xs _ => .failure xs

/-- Run plausible's test suite on `p` and return its result's constructor. -/
def runCheck (p : Prop) [Plausible.Testable p] (cfg : Plausible.Configuration) : IO Outcome := do
  return outcome (← Plausible.Testable.checkIO p cfg)

/-- Run `x` with a fresh budget of 200000 heartbeats. A maxHeartbeats exception prints `<kind> TIMEOUT`, any
other exception that escapes `x` prints `<kind> <err>`. -/
def budget (kind err : String) (x : TermElabM Unit) : TermElabM Unit :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 200000 * 1000 }) do
    withCurrHeartbeats do
      tryCatchRuntimeEx x fun ex => do
        let msg ← ex.toMessageData.toString
        if ex.isMaxHeartbeat then TelperionReplay.line s!"{kind} TIMEOUT {msg}"
        else TelperionReplay.line s!"{kind} {err} {msg}"

end TelperionProbe

def TelperionProbe.target : Lean.Name := ((["TpK", "t"] : List String).foldl Lean.Name.mkStr Lean.Name.anonymous)

open Lean Meta Elab Term in
def TelperionReplay.callback : TermElabM Unit := do
  let some info := (← getEnv).find? TelperionProbe.target
    | TelperionReplay.line "MISSING"
  unless info matches .thmInfo _ do
    TelperionReplay.line s!"NOTTHEOREM {TelperionProbe.kind info}"
    return
  let some ty := TelperionProbe.unfoldHeads (← getEnv) 1000 info.type
    | TelperionReplay.line "UNFOLD_EXHAUSTED"
  let n := TelperionProbe.premises ty
  TelperionReplay.line s!"PREMISES {n}"
  TelperionProbe.budget "FALSE" "FAILED" do
    forallBoundedTelescope ty (some n) fun xs _ => do
      let g ← mkFreshExprMVar (Lean.mkConst ``False) .syntheticOpaque
      let msgs := (← getThe Core.State).messages
      try
        let tac ← `(tactic| first | (exfalso; omega) | linarith | (simp_all; done) | (norm_num at *; done) | aesop)
        let rest ← Tactic.run g.mvarId! (Tactic.evalTactic tac)
        synthesizeSyntheticMVarsNoPostponing
        let pf ← instantiateMVars g
        if !rest.isEmpty || pf.hasMVar || pf.hasSorry then
          TelperionReplay.line s!"FALSE INCOMPLETE goals={rest.length} mvars={pf.hasMVar} sorry={pf.hasSorry}"
        else
          let ty ← mkForallFVars xs (Lean.mkConst ``False)
          let val ← mkLambdaFVars xs pf
          withOptions (fun o => Elab.async.set o false) do
            addDecl (.thmDecl { name := `_telperion_probe_false, levelParams := info.levelParams,
                                type := ty, value := val })
          let axs ← collectAxioms `_telperion_probe_false
          TelperionReplay.line s!"FALSE PROVED axioms={axs.toList}"
      catch ex =>
        TelperionReplay.line s!"FALSE FAILED {← ex.toMessageData.toString}"
      modifyThe Core.State fun s => { s with messages := msgs }
  TelperionProbe.budget "NEGATION" "UNAVAILABLE" do
    let tgt' ← Plausible.Decorations.addDecorations ty
    let inst? ← try some <$> synthInstance (← mkAppM ``Plausible.Testable #[tgt']) catch _ => pure none
    match inst? with
    | none => TelperionReplay.line "NEGATION NO_TESTABLE"
    | some inst =>
      let cfg : Plausible.Configuration := { numInst := 200, quiet := true,
                                               randomSeed := some 271828 }
      let e ← mkAppOptM ``TelperionProbe.runCheck #[tgt', inst, toExpr cfg]
      let env ← getEnv
      let mut stuck : Option Name := none
      for c in e.getUsedConstants do
        if stuck.isNone && !TelperionProbe.isLib env c && c != ``TelperionProbe.runCheck then
          if let some ci := env.find? c then
            if ci matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _ | .recInfo _ then
              let p ← isProp ci.type
              let tf ← isTypeFormerType ci.type
              if !p && !tf then stuck := some c
      if let some c := stuck then
        TelperionReplay.line s!"NEGATION UNAVAILABLE the check would run {c}, a constant the replay added without compiled code"
        return
      let act ← unsafe evalExpr (IO TelperionProbe.Outcome)
        (mkApp (mkConst ``IO) (mkConst ``TelperionProbe.Outcome)) e
      match ← act with
      | .success => TelperionReplay.line "NEGATION SUCCESS"
      | .gaveUp k => TelperionReplay.line s!"NEGATION GAVEUP {k}"
      | .failure cs => TelperionReplay.line s!"NEGATION FAILURE {"; ".intercalate cs}"


set_option maxHeartbeats 0 in
#eval show TermElabM Unit from do
  let env ← getEnv
  if let some e ← TelperionReplay.checkLoaded env then
    TelperionReplay.line s!"REPLAY FAILED {e}"
  else
    match ← (TelperionReplay.collect env).run.toBaseIO with
    | .error e => TelperionReplay.line s!"REPLAY FAILED reading the closure: {e}"
    | .ok (.error e) => TelperionReplay.line s!"REPLAY FAILED {e}"
    | .ok (.ok c) =>
      if TelperionReplay.listOnly then
        for (m, f) in c.files do
          TelperionReplay.line s!"CLOSURE {m}\t{f}"
        TelperionReplay.line s!"REPLAY LISTED {c.files.size}"
      else
        for (_, f) in c.files do
          TelperionReplay.line s!"READ {f}"
        if !c.needs.isEmpty then
          TelperionReplay.line s!"REPLAY NEEDS {" ".intercalate (c.needs.toList.map toString)}"
        else
          match ← (TelperionReplay.Replay.replay c.consts env).toBaseIO with
          | .error e => TelperionReplay.line s!"REPLAY FAILED {e}"
          | .ok env' =>
            if let .error e := TelperionReplay.fidelity env env' c.consts then
              TelperionReplay.line s!"REPLAY FAILED fidelity: {e}"
            else
              setEnv env'
              let mut axs : Array Name := #[]
              for n in c.target do
                if env'.contains n then
                  for a in ← collectAxioms n do
                    unless axs.contains a do axs := axs.push a
              let axList := (axs.map toString).qsort (· < ·)
              let declared := (c.declared.map toString).qsort (· < ·)
              if axs.contains ``sorryAx && !TelperionReplay.allowSorry then
                TelperionReplay.line s!"REPLAY FAILED the target module uses sorryAx (axioms={axList.toList})"
              else
                TelperionReplay.line (s!"REPLAY OK modules={c.modules.toList} constants={c.consts.size} " ++
                  s!"declared={declared.toList} axioms={axList.toList}")
                -- A fresh heartbeat budget (replay's allocations must not use it up); a runtime exception (heartbeats,
                -- deep recursion) is caught too, so that DONE is still printed.
                withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 200000 * 1000 }) do
                  withCurrHeartbeats do
                    tryCatchRuntimeEx (TelperionReplay.callback c) fun ex => do
                      TelperionReplay.line s!"CALLBACK FAILED {← ex.toMessageData.toString}"
  TelperionReplay.line "DONE"
