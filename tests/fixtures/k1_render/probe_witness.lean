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
  TelperionProbe.budget "WITNESS" "FAILED" do
    let (ex, anyProp) ← forallTelescope ty fun xs _ => do
      let mut body := Lean.mkConst ``True
      for x in xs.reverse do
        body ← mkAppM ``Exists #[← mkLambdaFVars #[x] body]
      pure (body, ← xs.anyM fun x => do isProp (← inferType x))
    unless anyProp do
      TelperionReplay.line "WITNESS NOANTECEDENT"
      return
    let msgs := (← getThe Core.State).messages
    try
      let stx ← match Parser.runParserCategory (← getEnv) `term "⟨4, by norm_num, trivial⟩" with
        | .ok s => pure s
        | .error e => throwError e
      let w ← withoutErrToSorry (elabTermEnsuringType stx (some ex))
      synthesizeSyntheticMVarsNoPostponing
      let w ← instantiateMVars w
      if w.hasMVar || w.hasSorry then
        TelperionReplay.line s!"WITNESS INCOMPLETE mvars={w.hasMVar} sorry={w.hasSorry}"
      else
        withOptions (fun o => Elab.async.set o false) do
          addDecl (.thmDecl { name := `_telperion_probe_witness, levelParams := info.levelParams,
                              type := ex, value := w })
        let axs ← collectAxioms `_telperion_probe_witness
        TelperionReplay.line s!"WITNESS PROVED axioms={axs.toList}"
    catch e =>
      TelperionReplay.line s!"WITNESS FAILED {← e.toMessageData.toString}"
    modifyThe Core.State fun s => { s with messages := msgs }
  let expanded ← IO.mkRef (none : Option Expr)
  TelperionProbe.budget "REDUCED" "FAILED" do
    let e ← TelperionProbe.expandLocal ty
    expanded.set (some e)
    let ex ← withTransparency .default (TelperionProbe.reducedClosure e)
    let msgs := (← getThe Core.State).messages
    try
      let stx ← match Parser.runParserCategory (← getEnv) `term "⟨4, by norm_num, trivial⟩" with
        | .ok s => pure s
        | .error e => throwError e
      let w ← withoutErrToSorry (elabTermEnsuringType stx (some ex))
      synthesizeSyntheticMVarsNoPostponing
      let w ← instantiateMVars w
      if w.hasMVar || w.hasSorry then
        TelperionReplay.line s!"REDUCED INCOMPLETE mvars={w.hasMVar} sorry={w.hasSorry}"
      else
        withOptions (fun o => Elab.async.set o false) do
          addDecl (.thmDecl { name := `_telperion_probe_reduced, levelParams := info.levelParams,
                              type := ex, value := w })
        let axs ← collectAxioms `_telperion_probe_reduced
        TelperionReplay.line s!"REDUCED PROVED axioms={axs.toList}"
    catch e =>
      TelperionReplay.line s!"REDUCED FAILED {← e.toMessageData.toString}"
    modifyThe Core.State fun s => { s with messages := msgs }
  TelperionProbe.budget "ALLOW" "FAILED" do
    match ← expanded.get with
    | none => TelperionReplay.line "ALLOW FAILED the statement was not expanded (the reduced check stopped first)"
    | some e =>
      match ← TelperionProbe.allowlistProblem e with
      | some why => TelperionReplay.line s!"ALLOW OUTSIDE {why}"
      | none => TelperionReplay.line "ALLOW OK"
