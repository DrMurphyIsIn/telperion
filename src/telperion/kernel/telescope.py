"""The TELE composite section: `examined` and the full-premise columns (K-3 K3-0 and K3-2; K3_SHEET v0.3 addendum and
v0.4; bb RULING_K3_0 a-1..a-3, the addendum review d-1..d-4, RULING_K3_2_B1 e-1..e-4, Q-B, Q-C; B1 (i) and (ii)
confirmed by the user).

The S3 callback text stays pinned (K-1), so the counts and the full-premise probes come from a section of their own.
TELE prints, per theorem, on the probe's own head-unfolded type (`unfoldHeads env 1000 info.type`), exactly three
tagged lines in this order:

    TELE COUNTS <name> <p> <k> <n> <m>
    TELE FALSE <name> PROVED CLEAN|PROVED UNCLEAN|INCOMPLETE|FAILED|TIMEOUT|RUNTIME
    TELE TRIV <name> FLAG <j>|NONE|NA nohyp|NA depends|FAILED|TIMEOUT|RUNTIME

or exactly one line alone (e-2): `TELE MISSING|NOTTHEOREM|UNFOLD_EXHAUSTED <name>`, or `TELE COUNTS <name>
FAILED|TIMEOUT|RUNTIME` (m is then unknown, so FALSE and TRIV do not run).

- p = `TelperionProbe.premises`, the old split, called through the probe's helper block (the same Python object);
- k = the Prop-typed binders among those first p (any binder info);
- n = the Prop-typed binders, and m = ALL binders, of the full non-reducing telescope (`forallTelescope`).
- FALSE: the probe's FALSE_TACTIC on `False` with every one of the m binders in context (B1 (i)), kernel-checked and
  its axioms judged CLEAN or UNCLEAN in Lean by S3's `clean`; TRIV: S3's battery on `trivGoal ty m`. S3's helper block
  is included as the same Python object and called (Q-C). Each kind has its own fresh heartbeat budget.
`<name>` is the theorem, checked by trust.names. No module text is printed: no exception message, no axiom name.

examined_of ties p to the S3 section's PREMISES for the same theorem (a-2) and is ERROR, with no examined value,
unless p == PREMISES, 0 <= k <= n, k <= p, p <= m, n <= m and n - k <= m - p. full_columns gives V3FULL (a literal
False conclusion, S3 HEAD False, takes the refutation route: N/A(refutation), with the probe as V3FULL[probe], B1
(ii)), examined[full] and V6FULL (a FLAG is printed on any shape, e-1). same_telescope is sheet v0.4 section 4: when
p = m, TELE and S3 read one telescope, so their FALSE and TRIV values must agree. A disagreement is never repaired
here (d-4). The text has never met Lean: first contact is in the K-3 block."""
from __future__ import annotations

import re
from dataclasses import dataclass, replace

from ..checks import negation_probe, vacuity_sections
from ..checks.lean_replay import ReplayResult, as_section
from ..checks.negation_probe import ProbeSpec
from ..checks.vacuity_sections import TRIV_BATTERY, V6_NA
from ..trust.names import check_name
from .sections import Section, _audit_line, _fp_line

EXAMINED_NONCOMPOSITE = "examined: not available (non-composite run)"
FULL_NONCOMPOSITE = "not available (non-composite run)"
NO_HYPOTHESES = "N/A(no hypotheses)"
REFUTATION = "N/A(refutation)"
REFUSALS = ("MISSING", "NOTTHEOREM", "UNFOLD_EXHAUSTED")
FAILS = ("FAILED", "TIMEOUT", "RUNTIME")
FALSE_STATUSES = ("PROVED CLEAN", "PROVED UNCLEAN", "INCOMPLETE", *FAILS)

_KIND = """namespace TelperionTele
open Lean Meta Elab Term

/-- One TELE kind in a fresh budget of __HEARTBEATS__ heartbeats. An exception prints `TELE <kind> <name> TIMEOUT`
(maxHeartbeats), `RUNTIME` (any other runtime exception) or `FAILED`, never its message. -/
def kind {α : Type} (k tgt : String) (x : TermElabM α) : TermElabM (Option α) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := __HEARTBEATS__ * 1000 }) do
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

"""

#: G7-2 (G7_NOTE v0.3 section 2.2; bb's ruling t-1: R-D): the relation heads INNER reads whole, and its fuel. Pinned
#: against the Lean text below and named in missions.check_record.LABEL_LIMIT (tests/test_g7_2_inner_lean.py).
INNER_STOP_LIST = ("LE.le", "LT.lt", "GE.ge", "GT.gt", "Eq", "HEq", "Dvd.dvd")
INNER_FUEL = 64
#: G7-2b (bb i-1, G7_2b_NOTE v0.1): at most this many counted groups run FALSE; past it one UNOPENED, and the walk
#: stops everywhere (the spike measured at most 2 on the 35 and the 17).
INNER_MAX_GROUPS = 16

#: G7-2: the INNER walk, the G-7 spike's R-D text (arch/r2/g7/spike_v2/inputs/G7SpikeD.lean, md5 e9e88996, measured in
#: run_20261209T123523Z) with these changes, each named in G7-2's commit: (a) R-D only (no Rule; `unopened` without
#: R-C's indexed-inductive exemption); (b) depPropField: a structure-like head with a Prop field that a later field
#: depends on is UNOPENED (bb's ruling on note v0.3), so `fields` has no dependent branch; (c) FALSE's constant is
#: `_telperion_tele_inner_<ctr>`, its tactic and budget rendered from negation_probe; (d) `run` replaces the spike's
#: runOne: it runs inside TelperionTele.kind "INNER" and restores the message log, as TELE FALSE does.
#: G7-5 (bb 941adc36 u-1): `unopened` counts a non-library head constant that structLike? declined.
#: G7-7 (bb e800e301): `emptyData`, asked in walk's forall branch only, for a data binder inside the conclusion.
_INNER = """namespace TelperionInner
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
  let tac ← `(tactic| __FALSE_TACTIC__)
  withTheReader Core.Context (fun c => { c with maxHeartbeats := __HEARTBEATS__ * 1000 }) do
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
def maxGroups : Nat := __MAX_GROUPS__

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
  let (e, cut) ← reduceD e __FUEL__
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
    forallTelescope ty fun xs body => walk acc info.levelParams body xs 0 __FUEL__
    let a ← acc.get
    return (a.g, a.q, a.u, a.r, a.st)
  finally
    modifyThe Core.State fun s => { s with messages := msgs }

end TelperionInner

"""

_CALLBACK = f"""open Lean Meta Elab Term in
def TelperionReplay.callback : TermElabM Unit := do
  let tgt := TelperionProbe.targetStr
  let some info := (← getEnv).find? TelperionProbe.target
    | TelperionReplay.line s!"TELE MISSING {{tgt}}"
  unless info matches .thmInfo _ do
    TelperionReplay.line s!"TELE NOTTHEOREM {{tgt}}"
    return
  let some ty := TelperionProbe.unfoldHeads (← getEnv) 1000 info.type
    | TelperionReplay.line s!"TELE UNFOLD_EXHAUSTED {{tgt}}"
  let p := TelperionProbe.premises ty
  let countProp (xs : Array Expr) : MetaM Nat :=
    xs.foldlM (fun a x => do return if (← isProp (← inferType x)) then a + 1 else a) 0
  let counts? ← TelperionTele.kind "COUNTS" tgt do
    let k ← forallBoundedTelescope ty (some p) fun xs _ => countProp xs
    let (n, m) ← forallTelescope ty fun xs _ => do return ((← countProp xs), xs.size)
    TelperionReplay.line s!"TELE COUNTS {{tgt}} {{p}} {{k}} {{n}} {{m}}"
    return m
  let some m := counts? | return
  let _ ← TelperionTele.kind "FALSE" tgt do
    forallTelescope ty fun xs _ => do
      let g ← mkFreshExprMVar (Lean.mkConst ``False) .syntheticOpaque
      let msgs := (← getThe Core.State).messages
      let mut st := "FAILED"
      try
        let tac ← `(tactic| {negation_probe.FALSE_TACTIC})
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
      modifyThe Core.State fun s => {{ s with messages := msgs }}
      TelperionReplay.line s!"TELE FALSE {{tgt}} {{st}}"
  let _ ← TelperionTele.kind "TRIV" tgt do
    match ← TelperionS3.trivGoal ty m with
    | .error why => TelperionReplay.line s!"TELE TRIV {{tgt}} NA {{why}}"
    | .ok (goal, k) =>
      let mut hit : Option Nat := none
      let mut i := 0
      for tac in (← TelperionS3.trivBattery) do
        if hit.isNone then
          if (← TelperionS3.trivOne info.levelParams goal k i tac).isSome then
            hit := some i
        i := i + 1
      match hit with
      | some j => TelperionReplay.line s!"TELE TRIV {{tgt}} FLAG {{j}}"
      | none => TelperionReplay.line s!"TELE TRIV {{tgt}} NONE"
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
          else hyp := hyp.push s!"{{pos}}:{{"+".intercalate (src.toList.map toString)}}"
        | some (1, _) => pure ()
        | _ => unknown := unknown.push (toString pos)
      return (own, hyp, unknown, skipped)
    TelperionReplay.line (s!"TELE V5 {{tgt}} DONE self={{",".intercalate own.toList}} " ++
      s!"hyp={{",".intercalate hyp.toList}} unknown={{",".intercalate unknown.toList}} " ++
      s!"skipped={{",".intercalate skipped.toList}}")
  let _ ← TelperionTele.kind "INNER" tgt do
    let (g, q, u, r, st) ← TelperionInner.run info
    TelperionReplay.line s!"TELE INNER {{tgt}} {{g}} {{q}} {{u}} {{r}} {{st}}"
"""
_NAT = r"(0|[1-9][0-9]*)"
_COUNTS_RE = re.compile(rf"TELE COUNTS (\S+) {_NAT} {_NAT} {_NAT} {_NAT}")
_ALONE_RE = re.compile(rf"TELE (?:({'|'.join(REFUSALS)}) (\S+)|COUNTS (\S+) ({'|'.join(FAILS)}))")
_FALSE_RE = re.compile(rf"TELE FALSE (\S+) ({'|'.join(FALSE_STATUSES)})")
#: G7-1 (G7_NOTE v0.2 section 2.3): `TELE INNER <name> <g> <q> <u> <r> <st>`, or the kind's own FAILED|TIMEOUT|RUNTIME
INNER_STATUSES = (*FALSE_STATUSES, "NONE")
_INNER_RE = re.compile(rf"TELE INNER (\S+) {_NAT} {_NAT} {_NAT} {_NAT} ({'|'.join(INNER_STATUSES)})")
_INNER_FAIL_RE = re.compile(rf"TELE INNER (\S+) ({'|'.join(FAILS)})")
#: G7-3 (G7_3_NOTE v0.1 section 1): the `inner` value check.json /2 and the [checks] record carry. NOT_MEASURED: no
#: INNER line (or no TELE result); g/q/u/r/<st>: the reading; FAILED|TIMEOUT|RUNTIME: the kind did not finish; ERROR:
#: the TELE result is an ERROR.
INNER_FORMS = re.compile(rf"NOT_MEASURED|ERROR|{'|'.join(FAILS)}|"
                         rf"{_NAT}/{_NAT}/{_NAT}/{_NAT}/({'|'.join(INNER_STATUSES)})")


def inner_value(tele) -> str:
    """G7-3: the one spelling of a TELE result's INNER reading (INNER_FORMS)."""
    if not isinstance(tele, TeleResult):
        return "NOT_MEASURED"
    if tele.status == "ERROR":
        return "ERROR"
    if tele.inner is None:
        return "NOT_MEASURED"
    if isinstance(tele.inner, str):
        return tele.inner
    return "/".join(map(str, tele.inner))
_TRIV_RE = re.compile(rf"TELE TRIV (\S+) (FLAG {_NAT}|NONE|NA nohyp|NA depends|{'|'.join(FAILS)})")
_N = r"(?:0|[1-9][0-9]*)"
_LIST = rf"(?:{_N}(?:,{_N})*)?"
_HYP = rf"(?:{_N}:{_N}(?:\+{_N})*(?:,{_N}:{_N}(?:\+{_N})*)*)?"
_V5_RE = re.compile(rf"TELE V5 (\S+) (DONE self=({_LIST}) hyp=({_HYP}) unknown=({_LIST}) skipped=({_LIST})|"
                    rf"{'|'.join(FAILS)})")


def render_tele_callback(theorem: str) -> str:
    """The TELE callback for `theorem`: the probe's helper block (same budget), S3's helper block, TELE's budget
    helper, the target as data, the callback."""
    check_name(theorem)
    beats = str(negation_probe.HEARTBEATS)
    helpers = negation_probe._HELPERS_TEMPLATE.replace("__HEARTBEATS__", beats)
    return (f"{helpers}\n"
            + vacuity_sections._HELPERS
            + _KIND.replace("__HEARTBEATS__", beats)
            + _INNER.replace("__HEARTBEATS__", beats).replace("__FALSE_TACTIC__", negation_probe.FALSE_TACTIC)
                    .replace("__FUEL__", str(INNER_FUEL)).replace("__MAX_GROUPS__", str(INNER_MAX_GROUPS))
            + f"def TelperionProbe.target : Lean.Name := {negation_probe._lean_name_expr(theorem)}\n"
            + f"def TelperionProbe.targetStr : String := {negation_probe._lean_string(theorem)}\n\n"
            + _CALLBACK)


def render_tele_section(theorem: str, ns: str) -> str:
    """The TELE callback as a composite section (`lean_replay.as_section`)."""
    return as_section(render_tele_callback(theorem), ns)


@dataclass(frozen=True)
class TeleResult:
    status: str                    # COUNTS | MISSING | NOTTHEOREM | UNFOLD_EXHAUSTED | COUNTS FAILED|TIMEOUT|RUNTIME
    p: int | None = None           # | ERROR
    k: int | None = None
    n: int | None = None
    m: int | None = None
    false: str | None = None       # FALSE's status (COUNTS only)
    triv: str | None = None        # TRIV's status (COUNTS only)
    v5: str | None = None          # V5's status (COUNTS only; K3-3c)
    detail: str = ""
    inner: tuple | str | None = None   # G7-1: (g, q, u, r, st) | FAILED|TIMEOUT|RUNTIME | None (INNER NOT MEASURED)


def _err(detail: str) -> TeleResult:
    return TeleResult("ERROR", detail=detail)


def parse_tele(view: ReplayResult, subject: str, require_inner: bool = False) -> TeleResult:
    """The TELE result, read ONLY from the TELE slice (e-2): exactly one line that stands alone, or exactly COUNTS,
    FALSE, TRIV in that order, every line well formed and naming `subject`. Anything else is ERROR."""
    if view.status != "OK":
        return _err(f"replay {view.status}: {view.detail}")
    lines = view.lines
    if len(lines) == 1:
        m = _ALONE_RE.fullmatch(lines[0])
        if not m:
            if _COUNTS_RE.fullmatch(lines[0]):
                return _err("COUNTS without FALSE and TRIV")
            if (_FALSE_RE.fullmatch(lines[0]) or _TRIV_RE.fullmatch(lines[0]) or _V5_RE.fullmatch(lines[0])
                    or _INNER_RE.fullmatch(lines[0]) or _INNER_FAIL_RE.fullmatch(lines[0])):
                return _err(f"a {lines[0].split()[1]} line cannot stand alone")
            return _err(f"malformed TELE line {lines[0][:120]!r}")
        name = m.group(2) if m.group(1) else m.group(3)
        if name != subject:
            return _err(f"the TELE line names {name[:120]!r}, not {subject!r}")
        return TeleResult(m.group(1) or f"COUNTS {m.group(4)}")
    if len(lines) == 4 and require_inner:                 # G7-1: G7-2's live path requires INNER
        return _err("the TELE slice has four tagged lines and no INNER line, which is required here")
    inner = None
    if len(lines) == 5:                                   # G7-1: the fifth line is INNER
        last = lines[4]
        mi, mf = _INNER_RE.fullmatch(last), _INNER_FAIL_RE.fullmatch(last)
        if not (mi or mf):
            what = "a malformed TELE INNER line" if last.startswith("TELE INNER ") else "not INNER"
            return _err(f"the TELE slice holds 5 tagged lines and the fifth is {what}: {last[:120]!r}")
        name = (mi or mf).group(1)
        if name != subject:
            return _err(f"the TELE INNER line names {name[:120]!r}, not {subject!r}")
        if mf:
            inner = mf.group(2)
        else:
            g, q, u, r = (int(mi.group(i)) for i in range(2, 6))
            st = mi.group(6)
            if (g == 0) != (q == 0) or q < g:
                return _err(f"TELE INNER counts g={g} q={q}: q holds at least one binder per group, and none without")
            if (g == 0) != (st == "NONE"):
                return _err(f"TELE INNER status {st} with g={g}: NONE exactly when there is no group")
            inner = (g, q, u, r, st)
        lines = lines[:4]
    elif len(lines) != 4:
        return _err(f"the TELE slice holds {len(lines)} tagged lines, not one, four or five")
    kinds = (_COUNTS_RE, _FALSE_RE, _TRIV_RE, _V5_RE, _ALONE_RE)
    for ln in lines:
        if not any(r.fullmatch(ln) for r in kinds):
            return _err(f"malformed TELE line {ln[:120]!r}")
    c, f, t, v = (_COUNTS_RE.fullmatch(lines[0]), _FALSE_RE.fullmatch(lines[1]), _TRIV_RE.fullmatch(lines[2]),
                  _V5_RE.fullmatch(lines[3]))
    if not (c and f and t and v):
        return _err("the four TELE lines are out of order (want COUNTS, FALSE, TRIV, V5)")
    names = {c.group(1), f.group(1), t.group(1), v.group(1)}
    if names != {subject}:
        return _err(f"the TELE lines name {sorted(names)!r}, not {subject!r}")
    if t.group(3) is not None and int(t.group(3)) >= len(TRIV_BATTERY):
        return _err(f"TRIV FLAG battery index {t.group(3)} out of range")
    m = int(c.group(5))
    if v.group(2).startswith("DONE"):
        why = _v5_positions_problem(_v5_lists(v.group(2)), m)
        if why:
            return _err(why)
    return TeleResult("COUNTS", *(int(c.group(i)) for i in range(2, 6)), f.group(2), t.group(2), v.group(2),
                      inner=inner)


def _ints(field: str) -> list[int]:
    return [int(x) for x in field.split(",")] if field else []


def _v5_lists(st: str):
    """(self, hyp as [(binder, [sources])], unknown, skipped) from a well-formed `DONE ...` V5 status."""
    m = re.fullmatch(rf"DONE self=({_LIST}) hyp=({_HYP}) unknown=({_LIST}) skipped=({_LIST})", st)
    hyp = [(int(e.split(":")[0]), [int(x) for x in e.split(":")[1].split("+")]) for e in m.group(2).split(",")
           if e]
    return _ints(m.group(1)), hyp, _ints(m.group(3)), _ints(m.group(4))


def _v5_positions_problem(lists, m: int) -> str | None:
    """K3-3c: every listed binder is distinct and below m; a hyp binder's sources are below m and not itself."""
    own, hyp, unknown, skipped = lists
    targets = own + [b for b, _ in hyp] + unknown + skipped
    if len(set(targets)) != len(targets) or any(b >= m for b in targets):
        return f"V5 positions {targets} are not distinct binders below m={m}"
    for b, srcs in hyp:
        if any(s >= m or s == b for s in srcs):
            return f"V5 position {b}'s sources {srcs} are not other binders below m={m}"
    return None


def _nat(x) -> bool:
    return type(x) is int and x >= 0


def examined_of(tele: TeleResult | None, s3) -> str:
    """`examined` for one theorem from its TELE result and its S3 columns (a-2). None for `tele` is a non-composite
    run. Any failed condition is ERROR(<the first one>), never a value."""
    if tele is None:
        return EXAMINED_NONCOMPOSITE
    if tele.status != "COUNTS":
        return _error(f"TELE {tele.status}" + (f": {tele.detail}" if tele.detail else ""))
    if s3 is None:
        return _error("no S3 section for the same theorem")
    prem = getattr(s3, "PREMISES", None)
    if not _nat(prem):
        return _error("S3 printed no PREMISES count")
    p, k, n, m = tele.p, tele.k, tele.n, tele.m
    if not (_nat(p) and _nat(k) and _nat(n) and _nat(m)):
        return _error(f"counts are not naturals: p={p!r} k={k!r} n={n!r} m={m!r}")
    if p != prem:
        return _error(f"p={p} differs from S3 PREMISES {prem}")
    if k > n:
        return _error(f"k={k} exceeds n={n}")
    if k > p:
        return _error(f"k={k} exceeds p={p}")
    if p > m:
        return _error(f"p={p} exceeds m={m}")
    if n > m:
        return _error(f"n={n} exceeds m={m}")
    if n - k > m - p:
        return _error(f"n-k={n - k} exceeds m-p={m - p}")
    if n == 0:
        return NO_HYPOTHESES
    if k == n:
        return f"{n}/{n}"
    if k == 0:
        return f"UNEXAMINED(0 of {n})"
    return f"PARTIAL({k} of {n})"


def _error(why: str) -> str:
    """ERROR(<why>), with no parentheses inside, so it never reads like an examined form."""
    return "ERROR(" + why.replace("(", "[").replace(")", "]")[:300] + ")"


@dataclass(frozen=True)
class FullColumns:
    V3FULL: str
    V3FULL_probe: str              # V3FULL[probe]: the refutation route only (B1 (ii)), else "-"
    examined_full: str             # examined[full]: n/n or N/A(no hypotheses), by construction; G7-1: UNREACHED(<why>)
    V6FULL: str
    V5FULL: str                    # K3-3c: V5 from TELE (by itself VACUOUS[elab]; by hypothesis EMPTY_BY_HYPOTHESIS)
    V5_note: str = ""              # K3-3c: the by-hypothesis note, or ""
    inner_note: str = ""           # G7-1: the inner reading, only when INNER ran and g + u + r > 0
    skipped_note: str = ""         # G7-8e: the binders V5 skipped (types or instance arguments), or ""


def _false_value(st: str) -> str:
    """S3's `_v3` mapping, by status (no message, no axiom name)."""
    if st == "PROVED CLEAN":
        return "VACUOUS"
    if st == "PROVED UNCLEAN":
        return "inconclusive(False proved with unclean axioms)"
    if st in ("TIMEOUT", "RUNTIME"):
        return "inconclusive"
    return "PROBE_ONLY"                                     # FAILED, INCOMPLETE


def _triv_value(st: str) -> str:
    """S3's `_v6` mapping, by status. A FLAG is a printed flag on every shape (e-1)."""
    if st.startswith("FLAG "):
        return f"FLAG(conclusion provable without hypotheses: {TRIV_BATTERY[int(st[5:])]})"
    if st == "NONE":
        return "-"
    if st.startswith("NA "):
        return V6_NA[st[3:]]
    if st in ("TIMEOUT", "RUNTIME"):
        return f"N/A(battery inconclusive: {st})"
    return f"N/A(battery did not run: {st})"


def _head_read(s3) -> bool:
    """h-4: S3 printed a HEAD (an all-ERROR S3 row has HEAD ERROR; a failed HEAD line reads UNREAD(...))."""
    head = getattr(s3, "HEAD", None)
    return bool(head) and head != "ERROR" and not head.startswith("UNREAD(")


def _refutation(s3) -> bool:
    """B1 (ii): a literal False conclusion, read from S3's HEAD on the same full non-reducing telescope. g-2: this is
    vacuity_battery._elab_shape's False-form rule (HEAD `False`), which the kernel layer may not import
    (tests/test_layers.py); a test shows the two route alike on every registered row."""
    return s3.HEAD == "False"


def full_columns(tele: TeleResult | None, s3) -> FullColumns:
    """V3FULL, V3FULL[probe], examined[full] and V6FULL for one theorem. Every column is examined_of's ERROR when the
    tie fails (a-2) or S3's HEAD was not read (h-4), and FULL_NONCOMPOSITE on a non-composite run."""
    if tele is None:
        return FullColumns(*(FULL_NONCOMPOSITE,) * 5)
    ex = examined_of(tele, s3)
    if ex.startswith("ERROR("):
        return FullColumns(*(ex,) * 5)
    if not _head_read(s3):
        return FullColumns(*(_error("S3 HEAD not read"),) * 5)
    v5 = _v5_column(tele, s3)
    if isinstance(v5, str):                                     # a failed V5 tie (k-6): every column ERROR
        return FullColumns(*(v5,) * 5)
    probe = _false_value(tele.false)
    full = NO_HYPOTHESES if tele.n == 0 else f"{tele.n}/{tele.n}"
    note, inner = "", tele.inner
    if isinstance(inner, str):                                  # G7-1: INNER did not finish
        full = f"UNREACHED(inner reading did not finish: {inner})"
    elif inner is not None:                                     # G7-1: the descent into the conclusion
        g, q, u, r, st = inner
        if st != "NONE":
            probe = _worse(probe, _false_value(st))
        total = tele.n + q
        full = f"UNREACHED({u} heads not opened)" if u else (NO_HYPOTHESES if total == 0 else f"{total}/{total}")
        if g + u + r:
            note = (f"inner: {g} group(s), {q} hypotheses" + (f", {u} unopened" if u else "")
                    + (f", {r} refutation" if r else ""))
    v3full, v3probe = (REFUTATION, probe) if _refutation(s3) else (probe, "-")
    skipped = [] if tele.v5 is None or tele.v5 in FAILS else _v5_lists(tele.v5)[3]
    return FullColumns(v3full, v3probe, full, _triv_value(tele.triv), *v5, inner_note=note,
                       skipped_note=_skipped_note(skipped, tele.m))


def _skipped_note(js: list[int], m: int) -> str:
    """G7-8e (G7_CLOSE_NOTE v0.1 section 2.6; bb b1e5ef48 (a), 6b259c94 Q-3): the binders TELE's V5 skipped, named,
    or "". V5 does not ask whether a type or an instance argument can be empty, and its line does not say which a
    skipped binder is, so the note names them all. A note, not an open column and not a count: island and mission
    rules read the open columns, the label's kind and examined_full, which it does not touch."""
    if not js:
        return ""
    return (f"note: V5 skipped {_binders(js, m)}: types or instance arguments are not checked for emptiness, so an "
            "instance argument whose class cannot hold is not seen")


def _worse(a: str, b: str) -> str:
    """G7-1: the outer and the inner FALSE readings together: VACUOUS if either is, else an inconclusive one, else a."""
    if "VACUOUS" in (a, b):
        return "VACUOUS"
    return next((v for v in (a, b) if v.startswith("inconclusive")), a)


_S3_EMPTY_NOTE = "V5[elab] empty binder(s): "                  # vacuity_sections._v5's note, fixed text


def _binders(js: list[int], m: int | None = None) -> str:
    """1-based binder positions for the reader (the line is 0-based, k-6)."""
    word = "binder" if len(js) == 1 else "binders"
    return f"{word} {', '.join(str(j + 1) for j in js)}" + (f" of {m}" if m is not None else "")


def _v5_column(tele: TeleResult, s3) -> tuple[str, str] | str:
    """(V5FULL, note), or the ERROR text of a failed tie with S3's V5 (note v0.2 section 3; bb k-3: S3's own V5elab
    and notes, never the Row's combined V5). Neither side makes a VACUOUS without the other."""
    s3v5 = getattr(s3, "V5elab", "")
    st = tele.v5
    if st is None or st in FAILS:
        if s3v5 == "VACUOUS[elab]":
            return _error(f"TELE V5 did not finish ({st}) while S3 V5 is VACUOUS[elab]")
        return f"UNCHECKED[elab](V5 check did not finish: {st})", ""
    own, hyp, unknown, _ = _v5_lists(st)
    if s3v5.startswith("UNCHECKED[elab](V5 check did not finish"):
        return s3v5, ""
    s3_empty = s3v5 == "VACUOUS[elab]"
    if s3_empty != bool(own or hyp):
        return _error(f"S3 V5 {s3v5} against TELE V5 self={own} hyp={[b for b, _ in hyp]}")
    if s3_empty:
        notes = [n for n in getattr(s3, "notes", []) if n.startswith(_S3_EMPTY_NOTE)]
        if len(notes) != 1:
            return _error("S3 V5 VACUOUS[elab] without its empty-binder note")
        count = len(notes[0][len(_S3_EMPTY_NOTE):].split(", "))
        if count != len(own) + len(hyp):
            return _error(f"S3 V5 lists {count} empty binder(s), TELE {len(own) + len(hyp)}: the count differs")
    elif s3v5.startswith("UNCHECKED[elab](") and s3v5.endswith(")"):
        count = len(s3v5[len("UNCHECKED[elab]("):-1].split(", "))
        if count != len(unknown):
            return _error(f"S3 V5 lists {count} unknown binder(s), TELE {len(unknown)}: the count differs")
    elif s3v5 != "PASS[elab]" or unknown:
        return _error(f"S3 V5 {s3v5} against TELE V5 unknown={unknown}: the count differs")
    m = tele.m
    note = ""
    if hyp:
        srcs = sorted({s for _, ss in hyp for s in ss})
        verb = "is" if len(hyp) == 1 else "are"
        note = (f"note: {_binders([b for b, _ in hyp], m)} {verb} empty only under the statement's own hypothesis (an "
                f"instance from {_binders(srcs)}); not marked vacuous by "
                f"{'that binder' if len(srcs) == 1 else 'those binders'}")
    if own:
        return "VACUOUS[elab]", note
    if hyp:
        return f"EMPTY_BY_HYPOTHESIS[elab]({_binders([b for b, _ in hyp], m)})", note
    if unknown:
        return f"UNCHECKED[elab]({_binders(unknown, m)})", ""
    return "PASS[elab]", ""


_BUDGET = "budget"


def _v3_class(v: str) -> str:
    """A V3 value's status class (bb g-1): S3's carries axiom names that TELE's never does, so values compare by
    class."""
    if v in ("VACUOUS", "PROBE_ONLY"):
        return v
    if v == "inconclusive":
        return _BUDGET
    if v.startswith("inconclusive(False proved with unclean axioms"):
        return "unclean"
    return f"other {v}"


def _v6_class(v: str) -> str:
    """A V6 value's status class (bb g-1): a FLAG with its tactic, "-", each N/A reason, budget (TIMEOUT, RUNTIME), did
    not run. S3's budget and did-not-run values carry a message, and an S3 FLAG with unclean axioms reads N/A(battery
    inconclusive: <axiom problem>), its own class, which TELE never prints."""
    if v.startswith("FLAG(") or v == "-" or v in V6_NA.values():
        return v
    if v.startswith(("N/A(battery inconclusive: TIMEOUT", "N/A(battery inconclusive: RUNTIME")):
        return _BUDGET
    if v.startswith("N/A(battery did not run"):
        return "did not run"
    if v.startswith("N/A(battery inconclusive"):
        return "unclean flag"
    return f"other {v}"


def same_telescope(tele: TeleResult | None, s3) -> str | None:
    """Sheet v0.4 section 4: when p = m, S3's split and TELE's telescope are one, so V3FULL (V3FULL[probe] on a
    refutation) must equal S3's V3 and V6FULL S3's V6, compared by status class (bb g-1). None when they agree or
    p != m; else the DISCREPANCY text, which names a side in the budget class (TIMEOUT, RUNTIME) as a budget difference
    (e-3). Never a choice between the two sides."""
    if tele is None or tele.status != "COUNTS" or tele.p != tele.m:
        return None
    c = full_columns(replace(tele, inner=None), s3)     # G7-1: S3 reads the OUTER telescope only; INNER is not tied
    if c.V3FULL.startswith("ERROR("):
        return None
    ref = _refutation(s3)
    pairs = [("V3FULL[probe]" if ref else "V3FULL", c.V3FULL_probe if ref else c.V3FULL, "S3 V3", s3.V3, _v3_class),
             ("V6FULL", c.V6FULL, "S3 V6", s3.V6, _v6_class)]
    for name, mine, theirs_name, theirs, cls in pairs:
        if cls(mine) != cls(theirs):
            budget = _BUDGET in (cls(mine), cls(theirs))
            why = "; a TIMEOUT or RUNTIME side: a budget difference, not a logic one" if budget else ""
            return f"DISCREPANCY(p = m: {name} {mine}, {theirs_name} {theirs}{why})"
    return None


class TeleSection(Section):
    key = "TELE"

    def __init__(self, spec: ProbeSpec):
        if spec.witness is not None:
            raise ValueError(f"a composite TELE section takes no witness; {spec.theorem} has one")
        check_name(spec.theorem)
        self.spec = spec
        self.subject = spec.theorem

    def render(self, ns: str) -> str:
        return render_tele_section(self.spec.theorem, ns)

    def parse(self, view: ReplayResult) -> TeleResult:
        return parse_tele(view, self.subject, require_inner=True)    # G7-2: the live path requires INNER

    def foreign(self, line: str, tagged: bool) -> bool:
        """U-5: any tagged `@@` line, any untagged `FP-` line, and any tagged line not beginning `TELE `."""
        return _audit_line(line, tagged) or _fp_line(line, tagged) or (tagged and not line.startswith("TELE "))


def _pairs(sections, results):
    s3 = {s.subject: r for s, r in zip(sections, results) if s.key == "S3"}
    for s, r in zip(sections, results):
        if s.key == "TELE":
            tele = r if isinstance(r, TeleResult) else _err(str(r))
            yield s.subject, tele, s3.get(s.subject)


def tele_examined(sections, results) -> dict[str, str]:
    """{theorem: examined} for each TELE section of one composite, tied to the S3 result of the same subject."""
    return {name: examined_of(tele, s3) for name, tele, s3 in _pairs(sections, results)}


def tele_full_columns(sections, results) -> dict[str, FullColumns]:
    """{theorem: FullColumns} for each TELE section of one composite, tied to the S3 result of the same subject."""
    return {name: full_columns(tele, s3) for name, tele, s3 in _pairs(sections, results)}
