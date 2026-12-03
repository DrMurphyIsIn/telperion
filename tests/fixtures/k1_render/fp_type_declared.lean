def tpRoots : List Name := [`Init, `Lean, `Std, `Batteries, `Mathlib, `Aesop, `Qq, `ProofWidgets, `Plausible, `LeanSearchClient, `ImportGraph, `Lake, `Cli]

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

def tpCap : Nat := 4194304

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

def tpNonce : String := "0123456789abcdef0123456789abcdef"
def tpValueMode : Bool := false

open Lean Meta Elab Term in
def TelperionReplay.callback (c : TelperionReplay.Closure) : TermElabM Unit := do
  let env ← getEnv
  for n in c.target do
    unless n.isInternal do
      match env.find? n with
      | some (.thmInfo _) => IO.println s!"FP-DECL {tpNonce} theorem {n}"
      | some (.defnInfo d) =>
        IO.println s!"FP-DECL {tpNonce} {if d.type.consumeMData == .sort .zero then "propdef" else "other"} {n}"
      | _ => IO.println s!"FP-DECL {tpNonce} other {n}"
  for t in ([`TpK.t, `TpK.s] : List Name) do
    match env.find? t with
    | none => IO.println s!"FP-MISSING {tpNonce} {t}"
    | some ci =>
      match ← (if tpValueMode then tpFingerprintValue env ci else tpFingerprint env ci) with
      | .error why => IO.println s!"FP-REFUSED {tpNonce} {t} {why}"
      | .ok s => IO.println s!"FP-BEGIN {tpNonce} {t}\n{s}\nFP-END {tpNonce} {t}"
  IO.println s!"FP-DONE {tpNonce}"
