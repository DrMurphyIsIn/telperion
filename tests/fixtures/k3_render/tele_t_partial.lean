namespace TelperionK.Tele_1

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

namespace TelperionS3
open Lean Meta Elab Term

/-- comparator.CLEAN_AXIOMS, as data. -/
def cleanAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]

def clean (axs : Array Name) : Bool := axs.all fun a => cleanAxioms.contains a

/-- `x` in a fresh budget of 200000 heartbeats; `none` on any exception, a runtime one included. -/
def attempt {α : Type} (x : TermElabM α) : TermElabM (Option α) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 200000 * 1000 }) do
    withCurrHeartbeats do
      tryCatchRuntimeEx (some <$> x) fun _ => pure none

/-- Add `val : type` as the auxiliary theorem `name`, kernel-checked synchronously, and return its axioms. -/
def check (name : Name) (lps : List Name) (type val : Expr) : TermElabM (Array Name) := do
  withOptions (fun o => Elab.async.set o false) do
    addDecl (.thmDecl { name := name, levelParams := lps, type := type, value := val })
  collectAxioms name

/-- A proof of the CLOSED type `type` by `tac` after introducing its first `k` binders, or none when it leaves goals,
metavariables or sorry. The goal is made here, in the callback's empty local context: no cleared hypothesis is in
scope. -/
def close (type : Expr) (k : Nat) (tac : TSyntax `tactic) : TermElabM (Option Expr) := do
  let g ← mkFreshExprMVar type .syntheticOpaque
  let (_, g') ← g.mvarId!.introNP k
  let rest ← Tactic.run g' (Tactic.evalTactic tac)
  synthesizeSyntheticMVarsNoPostponing
  let pf ← instantiateMVars g
  if !rest.isEmpty || pf.hasMVar || pf.hasSorry then return none
  return some pf

/-- The value plausible's counterexample `cs` gives the binder `n` (its `n := <repr>` entry), or none. -/
def cxValue (cs : List String) (n : String) : Option String :=
  cs.findSome? fun c => if c.startsWith (n ++ " := ") then some (toString (c.drop (n.length + 4))) else none

def dataArg (cs : List String) (n : Name) (t : Expr) : TermElabM Expr := do
  let some v := cxValue cs n.toString
    | throwError "F+: plausible's counterexample gives no value for the binder {n}"
  let stx ← match Parser.runParserCategory (← getEnv) `term v with
    | .ok s => pure s
    | .error err => throwError "F+: the value `{v}` of {n} does not parse: {err}"
  let x ← withoutErrToSorry (elabTermEnsuringType stx (some t))
  synthesizeSyntheticMVarsNoPostponing
  let x ← instantiateMVars x
  if x.hasMVar || x.hasSorry then
    throwError "F+: the value `{v}` of {n} does not elaborate to a closed term"
  return x

def propArg (n : Name) (t : Expr) (tac : TSyntax `tactic) : TermElabM Expr := do
  let some p ← close t 0 tac
    | throwError "F+: `first | decide | norm_num` does not discharge the hypothesis {n} : {t} at the counterexample"
  return p

/-- F+: a proof of `¬ ty` at plausible's counterexample `cs`. Data binders take their values from `cs`, Prop binders
are discharged by `tac`, and `tac` closes the negated conclusion. Throws, saying where it stopped, otherwise. -/
def refute (ty : Expr) (cs : List String) (tac : TSyntax `tactic) : TermElabM Expr := do
  let mut e := ty
  let mut args : Array Expr := #[]
  repeat
    match e.consumeMData with
    | .forallE n t b _ =>
      let a ← if (← isProp t) then propArg n t tac else dataArg cs n t
      args := args.push a
      e := b.instantiate1 a
    | c =>
      let some p ← close (mkNot c) 0 tac
        | throwError "F+: `first | decide | norm_num` does not close the negated conclusion ¬ {c}"
      let pf ← withLocalDeclD `h ty fun h => mkLambdaFVars #[h] (mkApp p (mkAppN h args))
      return pf
  throwError "F+: unreachable"

/-- The two sides of an `Eq`, `Iff` or `HEq` conclusion, or none. -/
def sides (c : Expr) : Option (Expr × Expr) :=
  match c.getAppFnArgs with
  | (``Eq, #[_, l, r]) => some (l, r)
  | (``Iff, #[l, r]) => some (l, r)
  | (``HEq, #[_, l, _, r]) => some (l, r)
  | _ => none

def headName (c : Expr) : String :=
  match c.getAppFn with
  | .const n _ => toString n
  | _ => "(not a constant)"

/-- V6's fixed battery, in the sheet's order (vacuity_probes.TRIV_BATTERY). -/
def trivBattery : TermElabM (Array (TSyntax `tactic)) := do
  return #[← `(tactic| trivial), ← `(tactic| rfl), ← `(tactic| decide), ← `(tactic| omega), ← `(tactic| positivity), ← `(tactic| (norm_num; done)), ← `(tactic| (simp; done)), ← `(tactic| linarith)]

/-- V6's goal: `ty`'s first `n` binders (the probe's premises) opened, every Prop-typed one cleared, and the body
closed over the data binders, which stay: `.ok (goal, number of data binders)`, or `.error "nohyp"` / `"depends"`. -/
def trivGoal (ty : Expr) (n : Nat) : TermElabM (Except String (Expr × Nat)) :=
  forallBoundedTelescope ty (some n) fun xs body => do
    let hyps ← xs.filterM fun x => do isProp (← inferType x)
    if hyps.isEmpty then return .error "nohyp"
    let isHyp := fun (f : FVarId) => hyps.any (·.fvarId! == f)
    let data := xs.filter fun x => !hyps.contains x
    if body.hasAnyFVar isHyp then return .error "depends"
    for x in data do
      if (← inferType x).hasAnyFVar isHyp then return .error "depends"
    return .ok (← mkForallFVars data body, data.size)

/-- Battery tactic number `i` on the V6 goal, in its own budget: the axioms of its kernel-checked proof when it closes
the goal with clean axioms, else none. -/
def trivOne (lps : List Name) (goal : Expr) (k i : Nat) (tac : TSyntax `tactic) : TermElabM (Option (Array Name)) := do
  let msgs := (← getThe Core.State).messages
  let r ← attempt do
    let some pf ← close goal k tac | return none
    let axs ← check (Name.mkSimple s!"_telperion_s3_triv_{i}") lps goal pf
    return if clean axs then some axs else none
  modifyThe Core.State fun s => { s with messages := msgs }
  return r.join

/-- HEAD (S3b §2a): the head of the conclusion after the FULL non-reducing telescope, a non-constant head by its
kind. No whnf: `Not` reads as `Not`, `False` as `False`. -/
def headOf (body : Expr) : String :=
  match body.consumeMData.getAppFn with
  | .const n _ => toString n
  | .fvar _ => "(non-constant:fvar)"
  | .lam .. => "(non-constant:lam)"
  | _ => "(non-constant:other)"

/-- V5[elab] (S3b §2c) on one binder type `t`: 0 when `IsEmpty t` is synthesized, 1 when `Nonempty t` is, 2
otherwise. -/
def domain (t : Expr) : TermElabM Nat := do
  if (← synthInstance? (← mkAppM ``IsEmpty #[t])).isSome then return 0
  if (← synthInstance? (← mkAppM ``Nonempty #[t])).isSome then return 1
  return 2

end TelperionS3

namespace TelperionTele
open Lean Meta Elab Term

/-- One TELE kind in a fresh budget of 200000 heartbeats. An exception prints `TELE <kind> <name> TIMEOUT`
(maxHeartbeats), `RUNTIME` (any other runtime exception) or `FAILED`, never its message. -/
def kind {α : Type} (k tgt : String) (x : TermElabM α) : TermElabM (Option α) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 200000 * 1000 }) do
    withCurrHeartbeats do
      tryCatchRuntimeEx (some <$> x) fun ex => do
        let st := if ex.isMaxHeartbeat then "TIMEOUT" else if ex.isRuntime then "RUNTIME" else "FAILED"
        TelperionReplay.line s!"TELE {k} {tgt} {st}"
        return none

/-- K3-3c (bb's method): V5 on one binder type `t`. IsEmpty first, then Nonempty, as TelperionS3.domain. On IsEmpty,
the positions among `owners` (the outer binders whose type is a Prop or a class) that the instance term, its
metavariables instantiated, mentions: none means the type is empty by itself. -/
def emptiness (t : Expr) (owners : Array (Nat × Expr)) : TermElabM (Nat × Array Nat) := do
  if let some inst ← synthInstance? (← mkAppM ``IsEmpty #[t]) then
    let inst ← instantiateMVars inst
    return (0, owners.filterMap fun (j, o) => if inst.containsFVar o.fvarId! then some j else none)
  if (← synthInstance? (← mkAppM ``Nonempty #[t])).isSome then return (1, #[])
  return (2, #[])

end TelperionTele

namespace TelperionInner
open Lean Meta Elab Term

/-- R-D's stop list (G7_NOTE v0.3 section 2.2): relation heads on data, read as atoms; membership too, unless in a
Set. -/
def stopList : List Name := [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``HEq, ``Dvd.dvd]

def setMembership (e : Expr) : Bool :=
  e.isAppOf ``Membership.mem && ((e.getAppArgs[1]?).map (fun t => t.isAppOf ``Set)).getD false

def unfold1 (e : Expr) : MetaM (Option Expr) := withTransparency .all (unfoldDefinition? e)

/-- R-D: reducible whnf; stop at a binder, at a stop-list head or a non-Set membership; else unfold a definition one
step and repeat, at most `fuel` times. G7-7d (bb S7): with the term, whether the fuel ran out while one more unfold was
due; the walk counts that term one UNOPENED (a silent cap is the fail-open form of a bound). -/
partial def reduceD (e : Expr) (fuel : Nat) : MetaM (Expr × Bool) := do
  let e ← whnfR e
  if e.isForall then return (e, false)
  match e.getAppFn with
  | .const c _ =>
    if stopList.contains c || (c == ``Membership.mem && !setMembership e) then return (e, false)
    match (← getEnv).find? c with
    | some (.defnInfo _) =>
      if fuel == 0 then return (e, true)
      match ← unfold1 e with
      | some e' => reduceD e' (fuel - 1)
      | none => return (e, false)
    | _ => return (e, false)
  | _ => return (e, false)

structure Acc where
  g : Nat := 0
  q : Nat := 0
  u : Nat := 0
  r : Nat := 0
  st : String := "NONE"
  ctr : Nat := 0
  stopped : Bool := false

/-- FALSE as TELE runs it: FALSE_TACTIC on `False` with the chain's binders in context, in an empty local context (the
closed type `∀ chain, False`), the proof kernel-checked and its axioms judged clean. -/
def falseStatus (lps : List Name) (xs : Array Expr) (ctr : Nat) : TermElabM String := do
  let ty ← mkForallFVars xs (mkConst ``False)
  let tac ← `(tactic| first | (exfalso; omega) | linarith | (simp_all; done) | (norm_num at *; done) | aesop)
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) do
    withCurrHeartbeats do
      tryCatchRuntimeEx
        (do
          match ← withLCtx {} #[] (TelperionS3.close ty xs.size tac) with
          | none => return "INCOMPLETE"
          | some pf =>
            let axs ← TelperionS3.check (Name.mkSimple s!"_telperion_tele_inner_{ctr}") lps ty pf
            return if TelperionS3.clean axs then "PROVED CLEAN" else "PROVED UNCLEAN")
        (fun ex => return if ex.isMaxHeartbeat then "TIMEOUT" else if ex.isRuntime then "RUNTIME" else "FAILED")

/-- s-2: an argument that is a proposition, or a function into Prop that is not a local variable. -/
def propArg (a : Expr) : MetaM Bool := do
  if ← isProp a then return true
  if a.isFVar then return false
  let ty ← whnf (← inferType a)
  if !ty.isForall then return false
  forallTelescopeReducing ty fun _ b => return b.isProp

/-- Step 5, fail closed: true when the head is UNOPENED. G7-5 (bb 941adc36 u-1): after structLike? has declined it, a
head constant that is not library (the replayed module or an untrusted import) is UNOPENED whatever its kind; a local
variable as head stays an atom. G7-8i (bb, H-3 P1): a head that is neither a constant nor a local variable (a
projection of a structure term, or any other term) is UNOPENED. Known false alarm: a relation taken from a
structure variable (`s.r a a` for `s : Setoid A`, or a class relation off the stop list over a variable instance)
reads UNREACHED. -/
def unopened (e : Expr) : MetaM Bool := do
  match e.getAppFn with
  | .const c _ =>
    if c == ``True then return false
    if !TelperionProbe.isLib (← getEnv) c then return true
    if let some (.inductInfo i) := (← getEnv).find? c then
      if i.ctors.length != 1 then return true
  | .fvar _ => pure ()
  | _ => return true
  for a in e.getAppArgs do
    if ← propArg a then return true
  for a in e.getAppArgs do
    if (← TelperionProbe.dataProblem a).isSome then return true
  return false

def structLike? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr × List Level)) := do
  let .const c us := e.getAppFn | return none
  if c == ``True then return none
  let some (.inductInfo i) := (← getEnv).find? c | return none
  if i.ctors.length != 1 || i.numIndices != 0 || e.getAppNumArgs != i.numParams then return none
  let some (.ctorInfo k) := (← getEnv).find? i.ctors.head! | return none
  return some (k, e.getAppArgs, us)

/-- bb's ruling on G7_NOTE v0.3: true when a Prop field of the constructor type `ty` is one a later field depends on;
the head is then UNOPENED (fail closed), never walked with the field as a hypothesis of its neighbours. -/
partial def depPropField (ty : Expr) : MetaM Bool := do
  match ← whnfR ty with
  | .forallE n t b bi =>
    if (← isProp t) && b.hasLooseBVars then return true
    withLocalDecl n bi t fun x => depPropField (b.instantiate1 x)
  | _ => return false

/-- G7-2b (bb i-1): the counted groups that may run FALSE; the walk's breadth bound. -/
def maxGroups : Nat := 16

/-- G7-7 (bb 7fffaf5b f-2, e800e301 h-1): a data binder the walk opens inside the conclusion whose type Lean cannot
show inhabited. A type (a Sort) is skipped; an instance-implicit binder is inhabited when its instance is found; any
other needs a Nonempty instance. A search that throws counts as empty (fail closed). -/
def emptyData (t : Expr) (bi : BinderInfo) : MetaM Bool := do
  if (← whnfR t).isSort then return false
  try
    if bi.isInstImplicit then
      if (← synthInstance? t).isSome then return false
    return (← synthInstance? (← mkAppM ``Nonempty #[t])).isNone
  catch _ => return true

def note (acc : IO.Ref Acc) (grp : Nat) (st : String) : TermElabM Unit :=
  acc.modify fun a => { a with g := a.g + 1, q := a.q + grp,
                               st := if st == "PROVED CLEAN" || a.st == "NONE" then st else a.st }

mutual
partial def walk (acc : IO.Ref Acc) (lps : List Name) (e : Expr) (chain : Array Expr) (grp : Nat)
    (fuel : Nat) : TermElabM Unit := do
  if (← acc.get).stopped then return
  if fuel == 0 then
    acc.modify fun a => { a with u := a.u + 1 }
    return
  let (e, cut) ← reduceD e 64
  if let .forallE n t b bi := e then
    let p ← isProp t
    if !p then                                    -- G7-7b: the search inside the branch, so it runs only here
      if (← emptyData t bi) then acc.modify fun a => { a with u := a.u + 1 }
    withLocalDecl n bi t fun x => do
      walk acc lps (b.instantiate1 x) (chain.push x) (if p then grp + 1 else grp) (fuel - 1)
    return
  if e.isConstOf ``False then
    if grp > 0 then acc.modify fun a => { a with r := a.r + 1 }
    return
  if grp > 0 then
    if (← acc.get).g ≥ maxGroups then
      acc.modify fun a => { a with u := a.u + 1, stopped := true }
      return
    let ctr ← acc.modifyGet fun a => (a.ctr, { a with ctr := a.ctr + 1 })
    note acc grp (← falseStatus lps chain ctr)
  if cut then                                     -- G7-7d (bb S7): R-D's own cap ran out on this term
    acc.modify fun a => { a with u := a.u + 1 }
    return
  match ← structLike? e with
  | some (k, args, us) =>
    let cty ← instantiateForall (k.type.instantiateLevelParams k.levelParams us) args
    if ← depPropField cty then
      acc.modify fun a => { a with u := a.u + 1 }
    else
      fields acc lps cty chain (fuel - 1)
  | none =>
    if ← unopened e then acc.modify fun a => { a with u := a.u + 1 }

partial def fields (acc : IO.Ref Acc) (lps : List Name) (ty : Expr) (chain : Array Expr)
    (fuel : Nat) : TermElabM Unit := do
  match ← whnfR ty with
  | .forallE n t b bi =>
    if ← isProp t then
      walk acc lps t chain 0 fuel
      fields acc lps b chain fuel
    else
      withLocalDecl n bi t fun x => fields acc lps (b.instantiate1 x) (chain.push x) fuel
  | _ => pure ()
end

/-- The INNER reading of `info` (G7_NOTE v0.3 section 2): the walk from `forallTelescope`'s body of `expandLocal`'s
term, the outer binders in context; (g, q, u, r, st). The environment and the message log are left as they were. -/
def run (info : ConstantInfo) : TermElabM (Nat × Nat × Nat × Nat × String) := withoutModifyingEnv do
  let msgs := (← getThe Core.State).messages
  try
    let ty ← TelperionProbe.expandLocal info.type
    let acc ← IO.mkRef ({} : Acc)
    forallTelescope ty fun xs body => walk acc info.levelParams body xs 0 64
    let a ← acc.get
    return (a.g, a.q, a.u, a.r, a.st)
  finally
    modifyThe Core.State fun s => { s with messages := msgs }

end TelperionInner

def TelperionProbe.target : Lean.Name := ((["S3Zoo_t_partial", "t_partial"] : List String).foldl Lean.Name.mkStr Lean.Name.anonymous)
def TelperionProbe.targetStr : String := "S3Zoo_t_partial.t_partial"

open Lean Meta Elab Term in
def run : TermElabM Unit := do
  let tgt := TelperionProbe.targetStr
  let some info := (← getEnv).find? TelperionProbe.target
    | TelperionReplay.line s!"TELE MISSING {tgt}"
  unless info matches .thmInfo _ do
    TelperionReplay.line s!"TELE NOTTHEOREM {tgt}"
    return
  let some ty := TelperionProbe.unfoldHeads (← getEnv) 1000 info.type
    | TelperionReplay.line s!"TELE UNFOLD_EXHAUSTED {tgt}"
  let p := TelperionProbe.premises ty
  let countProp (xs : Array Expr) : MetaM Nat :=
    xs.foldlM (fun a x => do return if (← isProp (← inferType x)) then a + 1 else a) 0
  let counts? ← TelperionTele.kind "COUNTS" tgt do
    let k ← forallBoundedTelescope ty (some p) fun xs _ => countProp xs
    let (n, m) ← forallTelescope ty fun xs _ => do return ((← countProp xs), xs.size)
    TelperionReplay.line s!"TELE COUNTS {tgt} {p} {k} {n} {m}"
    return m
  let some m := counts? | return
  let _ ← TelperionTele.kind "FALSE" tgt do
    forallTelescope ty fun xs _ => do
      let g ← mkFreshExprMVar (Lean.mkConst ``False) .syntheticOpaque
      let msgs := (← getThe Core.State).messages
      let mut st := "FAILED"
      try
        let tac ← `(tactic| first | (exfalso; omega) | linarith | (simp_all; done) | (norm_num at *; done) | aesop)
        let rest ← Tactic.run g.mvarId! (Tactic.evalTactic tac)
        synthesizeSyntheticMVarsNoPostponing
        let pf ← instantiateMVars g
        if !rest.isEmpty || pf.hasMVar || pf.hasSorry then
          st := "INCOMPLETE"
        else
          let axs ← TelperionS3.check `_telperion_tele_false info.levelParams
            (← mkForallFVars xs (Lean.mkConst ``False)) (← mkLambdaFVars xs pf)
          st := if TelperionS3.clean axs then "PROVED CLEAN" else "PROVED UNCLEAN"
      catch ex =>
        if ex.isRuntime then throw ex
      modifyThe Core.State fun s => { s with messages := msgs }
      TelperionReplay.line s!"TELE FALSE {tgt} {st}"
  let _ ← TelperionTele.kind "TRIV" tgt do
    match ← TelperionS3.trivGoal ty m with
    | .error why => TelperionReplay.line s!"TELE TRIV {tgt} NA {why}"
    | .ok (goal, k) =>
      let mut hit : Option Nat := none
      let mut i := 0
      for tac in (← TelperionS3.trivBattery) do
        if hit.isNone then
          if (← TelperionS3.trivOne info.levelParams goal k i tac).isSome then
            hit := some i
        i := i + 1
      match hit with
      | some j => TelperionReplay.line s!"TELE TRIV {tgt} FLAG {j}"
      | none => TelperionReplay.line s!"TELE TRIV {tgt} NONE"
  let _ ← TelperionTele.kind "V5" tgt do
    let (own, hyp, unknown, skipped) ← forallTelescope ty fun xs _ => do
      let mut owners : Array (Nat × Expr) := #[]
      let mut j := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        if (← isProp d.type) || (← isClass? d.type).isSome then
          owners := owners.push (j, x)
        j := j + 1
      let mut own : Array String := #[]
      let mut hyp : Array String := #[]
      let mut unknown : Array String := #[]
      let mut skipped : Array String := #[]
      let mut i := 0
      for x in xs do
        let pos := i
        i := i + 1
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then continue
        if d.binderInfo.isInstImplicit || (← whnfR d.type).isSort then
          skipped := skipped.push (toString pos)
          continue
        match ← TelperionS3.attempt (TelperionTele.emptiness d.type owners) with
        | some (0, src) =>
          if src.isEmpty then own := own.push (toString pos)
          else hyp := hyp.push s!"{pos}:{"+".intercalate (src.toList.map toString)}"
        | some (1, _) => pure ()
        | _ => unknown := unknown.push (toString pos)
      return (own, hyp, unknown, skipped)
    TelperionReplay.line (s!"TELE V5 {tgt} DONE self={",".intercalate own.toList} " ++
      s!"hyp={",".intercalate hyp.toList} unknown={",".intercalate unknown.toList} " ++
      s!"skipped={",".intercalate skipped.toList}")
  let _ ← TelperionTele.kind "INNER" tgt do
    let (g, q, u, r, st) ← TelperionInner.run info
    TelperionReplay.line s!"TELE INNER {tgt} {g} {q} {u} {r} {st}"

end TelperionK.Tele_1
