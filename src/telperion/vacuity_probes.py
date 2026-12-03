"""Vacuity battery, S3a: the Lean-side columns F (with F+), V3, V4, V1[elab] and V6, read from ONE replay callback
(run sheet VACUITY_S3_SHEET v0.2 §2; spec VACUITY_SPEC v0.16 §2, §2e, R1).

ONE CALLBACK, ONE REPLAY. The callback is checks/negation_probe's, rendered by ``negation_probe.render_callback``,
plus the S3 sections, in the same replay and under the same per-section budget of 200000 heartbeats. The probe's
files are not changed. Its rendered text is patched by PATCHES, each of which must match EXACTLY ONCE (the render
refuses otherwise, so a moved probe line fails closed):
  - the budget prints ``<kind> RUNTIME`` for a runtime exception (``isRuntime``: deep recursion, a memory bound)
    that is not a heartbeat timeout, for FALSE, NEGATION and the S3 sections. The probe folds these into FAILED /
    UNAVAILABLE. WITNESS, REDUCED and ALLOW keep the probe's fold, so a witness that hits one is still ERROR;
  - the FALSE probe's own ``catch`` hands a runtime exception on to the budget (it never prints FAILED for one);
  - the NEGATION probe also stores plausible's counterexample in a ref, for F+ (two patches: the ref, its set);
  - the S3 helpers (``namespace TelperionS3``) go before the callback.
The theorem name reaches Lean only as DATA, through the probe's ``_lean_name_expr``. S3 adds no name and no text from
the submission (its own auxiliary theorems have fixed names). The F+ values are plausible's printed counterexample values: they come from trusted ``Repr`` instances
(replay loads none from the module), and are parsed and elaborated as terms.

S3 SECTIONS (each prints exactly one result line; the sheet's §2b-2d):
  - FPLUS (only after ``NEGATION FAILURE``): instantiate the statement at the counterexample (data binders by name;
    Prop binders and then the negated conclusion by ``first | decide | norm_num``), and kernel-check the closed proof
    of ``¬ <statement>`` synchronously. ``PROVED axioms=[...]`` / ``FAILED`` / ``INCOMPLETE`` / TIMEOUT / RUNTIME.
    The statement is the statement as the probe reads it (its head-unfolded type, ``unfoldHeads``), not the declared
    type as written; the two are definitionally equal (bb N-4). Binders are matched to plausible's entries by NAME,
    so a shadowed or macro-scoped binder name gives a wrong or missing value, which ends as "kernel check failed"
    (safe: REFUTED still outranks; bb N-3).
  - ELAB: the conclusion of the non-reducing telescope (the probe's statement); with head Eq / Iff / HEq, its sides
    compared by ``withTransparency .instances (isDefEq l r)``. ``FLAG`` (defeq, mentions a telescope variable),
    ``CLOSED`` (defeq, closed), ``PASS``, ``NA head=<name>``.
  - TRIV: V6's fixed battery TRIV_BATTERY on the probe's premise telescope with every Prop premise cleared, each
    tactic in its own budget; the first that closes it (no mvars, no sorry, kernel-checked, clean axioms) prints
    ``FLAG <index> axioms=[...]``; else ``NONE``; ``NA depends`` / ``NA nohyp``.

S3b SECTIONS (VACUITY_S3B_SHEET v0.4 §2; each prints exactly one result line):
  - HEAD: the head of the conclusion after the FULL non-reducing telescope over the head-unfolded type (`OK <name>`,
    or `OK (non-constant:fvar|lam|other)`); PREMISES stays the probe's BOUNDED count. HEAD feeds decide_shape
    (battery_shape) and PREMISES > 0 feeds derive_v3_premises.
  - V8: VACUOUS when the expanded statement is exactly True or False, or its conclusion is True; INCONSISTENT when it
    is exactly False and the theorem is proved without sorryAx (top severity, never VACUOUS); else PASS. PASS[elab]
    means only "not a literal True/False after head unfolding" (V8_LIMIT).
  - V5: every non-Prop binder of the full telescope, instance and Sort binders skipped and listed; IsEmpty, then
    Nonempty, by synthInstance in each binder's own budget; anything else, a budget run out or a synthInstance error
    leaves the binder undetermined (UNCHECKED[elab](<binders>), never PASS).
`battery_row` builds the battery Row from the RAW probe values, every gating column through derive_v3 /
derive_v3_premises / derive_v4 (bb ruling 2da1831b R-3); V5 and V8 take the [elab] value (combine_v5 / combine_v8, a
V8 text-VACUOUS / elab-PASS disagreement is a blocking DISCREPANCY); `report_lines` prints V5[text] and V8[text]
beside them.

COLUMNS. `columns` maps the callback's lines to column values exactly per the sheet's §2a table, never from
classify()'s single verdict. classify() still runs on the same lines (RUNTIME folded back to the probe's own status,
`probe_lines`) and `cross_check` compares its verdict with the columns: a disagreement is a DISCREPANCY about S3
itself (`require_agreement` raises). V1[elab] never prints the word VACUOUS (bb H-2): it does not gate, and is
printed beside the label (`s3_label`). V6 never gates either; the battery prints it among the flags.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import NamedTuple

from .checks import lean_replay
from .checks import negation_probe as probe
from .checks.negation_probe import HEARTBEATS, PLAUSIBLE_SEED, ProbeSpec
from .closure_audit import lean_name_literal
from .comparator import CLEAN_AXIOMS
from .vacuity_battery import (ORDINARY, Row, decide_shape, derive_v3, derive_v3_premises, derive_v4, label, v1_text,
                              v5_text, v8_text)

# V6's battery, fixed, in the sheet's order (§2d). The Lean source is generated from this tuple.
TRIV_BATTERY = ("trivial", "rfl", "decide", "omega", "positivity", "(norm_num; done)", "(simp; done)", "linarith")
FPLUS_TACTIC = "first | decide | norm_num"
# The kinds whose runtime exceptions print RUNTIME; the witness checks keep the probe's fold (WITNESS FAILED = ERROR).
RUNTIME_KINDS = ("FALSE", "NEGATION", "FPLUS", "ELAB", "TRIV", "HEAD", "V8", "V5")

STATUSES = {
    "FALSE": (*probe.STATUSES["FALSE"], "RUNTIME"),
    "NEGATION": (*probe.STATUSES["NEGATION"], "RUNTIME"),
    "WITNESS": probe.STATUSES["WITNESS"],
    "REDUCED": probe.STATUSES["REDUCED"],
    "ALLOW": probe.STATUSES["ALLOW"],
    "FPLUS": ("PROVED", "FAILED", "INCOMPLETE", "TIMEOUT", "RUNTIME"),
    "ELAB": ("FLAG", "CLOSED", "PASS", "NA", "FAILED", "TIMEOUT", "RUNTIME"),
    "TRIV": ("FLAG", "NONE", "NA", "FAILED", "TIMEOUT", "RUNTIME"),
    "HEAD": ("OK", "FAILED", "TIMEOUT", "RUNTIME"),                   # S3b §2a
    "V8": ("PASS", "VACUOUS", "INCONSISTENT", "FAILED", "TIMEOUT", "RUNTIME"),   # S3b §2b
    "V5": ("DONE", "FAILED", "TIMEOUT", "RUNTIME"),                   # S3b §2c
}
# What the probe's own budget prints for a runtime exception, so classify() reads the lines as the probe would print
# them.
_PROBE_FOLD = {"FALSE": "FAILED", "NEGATION": "UNAVAILABLE"}

F_NOT_REFUTED = f"NOT_REFUTED[plausible, seed={PLAUSIBLE_SEED}]"
F_UNSEARCHED = "UNSEARCHED(no Testable instance)"
GAVEUP_REASON = "too few generated values satisfied the statement's decidable hypotheses"
V1_ELAB_VALUES = {"FLAG": "FLAG(sides defeq at instances)", "CLOSED": "CLOSED[elab]", "PASS": "PASS[elab]",
                  "NA": "N/A", "TIMEOUT": "inconclusive[elab]", "RUNTIME": "inconclusive[elab]",
                  "FAILED": "inconclusive[elab]"}
V6_NA = {"depends": "N/A(conclusion depends on a hypothesis)", "nohyp": "N/A(no hypotheses)"}
# S3b §2b: V8[elab]. PASS[elab] means only "not a literal True/False after head unfolding" (known misses, bb Q-1:
# `True ∧ True`, `P → P`, `∃ x, True`; binder types are not unfolded).
V8_ELAB_VALUES = {"PASS": "PASS[elab]", "VACUOUS": "VACUOUS[elab]", "INCONSISTENT": "INCONSISTENT(proved False)",
                  "FAILED": "UNCHECKED[elab]", "TIMEOUT": "UNCHECKED[elab]", "RUNTIME": "UNCHECKED[elab]"}
V8_LIMIT = ("V8[elab] PASS[elab] means only: not a literal True/False after head unfolding (misses `True ∧ True`, "
            "`P → P`, `∃ x, True`; binder types are not unfolded)")
INCONSISTENT_ALERT = ("INCONSISTENT(proved False): the expanded statement is exactly False and the theorem is proved "
                      "without sorryAx; top severity, to bb and the user before any reading (as P-1)")

# bb S-d: the cross-check's named exemptions. Both are satisfied by the cross-check's rule itself (classify's verdict
# is then whatever the other columns give); they are recorded on the result so a reader sees which one applied.
EXEMPT_UNCLEAN_FALSE = ("S-d: V3 inconclusive(False proved with unclean axioms) has no classify verdict of its own; "
                        "classify gives whatever the other probes give")
EXEMPT_INCONCLUSIVE = "S-d: an inconclusive V3 (TIMEOUT/RUNTIME) or F maps to classify PROBE_ONLY with a note"


class S3Discrepancy(Exception):
    """classify()'s verdict and the S3 columns disagree: a DISCREPANCY about S3 itself."""


@dataclass
class S3Columns:
    F: str
    V3: str
    V4: str
    V1elab: str
    V6: str
    verdict: str = ""                 # classify()'s verdict on the same lines (the cross-check's other side)
    notes: list[str] = field(default_factory=list)
    exemptions: list[str] = field(default_factory=list)
    discrepancy: str | None = None
    detail: str = ""                  # why every Lean column is ERROR
    olean_sha256: str | None = None
    axioms: list | None = None
    HEAD: str = ""                    # S3b §2a: the conclusion's head after the FULL non-reducing telescope
    PREMISES: int | None = None       # the probe's bounded premise count (its PREMISES line)
    V5elab: str = ""                  # S3b §2c
    V8elab: str = ""                  # S3b §2b
    alerts: list[str] = field(default_factory=list)   # top-severity findings, to bb and the user before any reading


# ---------------------------------------------------------------- the callback

_HELPERS = """\
namespace TelperionS3
open Lean Meta Elab Term

/-- comparator.CLEAN_AXIOMS, as data. -/
def cleanAxioms : List Name := __CLEAN__

def clean (axs : Array Name) : Bool := axs.all fun a => cleanAxioms.contains a

/-- `x` in a fresh budget of __HEARTBEATS__ heartbeats; `none` on any exception, a runtime one included. -/
def attempt {α : Type} (x : TermElabM α) : TermElabM (Option α) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := __HEARTBEATS__ * 1000 }) do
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
    | throwError "F+: `__FPLUS__` does not discharge the hypothesis {n} : {t} at the counterexample"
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
        | throwError "F+: `__FPLUS__` does not close the negated conclusion ¬ {c}"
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
  return #[__BATTERY__]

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

""".replace("__HEARTBEATS__", str(HEARTBEATS)).replace(
    "__CLEAN__", "[" + ", ".join(lean_name_literal(a) for a in CLEAN_AXIOMS) + "]").replace(
    "__BATTERY__", ", ".join(f"← `(tactic| {t})" for t in TRIV_BATTERY)).replace("__FPLUS__", FPLUS_TACTIC)

_LINE = "TelperionReplay.line"

_SECTIONS = f"""\
  if let some cs := (← negCx.get) then
    TelperionProbe.budget "FPLUS" "FAILED" do
      let msgs := (← getThe Core.State).messages
      try
        let tac ← `(tactic| {FPLUS_TACTIC})
        let pf ← instantiateMVars (← TelperionS3.refute ty cs tac)
        if pf.hasMVar || pf.hasSorry then
          {_LINE} s!"FPLUS INCOMPLETE mvars={{pf.hasMVar}} sorry={{pf.hasSorry}}"
        else
          let axs ← TelperionS3.check `_telperion_s3_refute info.levelParams (mkNot ty) pf
          {_LINE} s!"FPLUS PROVED axioms={{axs.toList}}"
      catch ex =>
        if ex.isRuntime then throw ex
        {_LINE} s!"FPLUS FAILED {{← ex.toMessageData.toString}}"
      modifyThe Core.State fun s => {{ s with messages := msgs }}
  TelperionProbe.budget "ELAB" "FAILED" do
    forallTelescope ty fun xs body => do
      let c := body.consumeMData
      match TelperionS3.sides c with
      | none => {_LINE} s!"ELAB NA head={{TelperionS3.headName c}}"
      | some (l, r) =>
        if ← withTransparency .instances (isDefEq l r) then
          if c.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then {_LINE} "ELAB FLAG"
          else {_LINE} "ELAB CLOSED"
        else {_LINE} "ELAB PASS"
  TelperionProbe.budget "TRIV" "FAILED" do
    match ← TelperionS3.trivGoal ty n with
    | .error why => {_LINE} s!"TRIV NA {{why}}"
    | .ok (goal, k) =>
      let mut hit : Option (Nat × Array Name) := none
      let mut i := 0
      for tac in (← TelperionS3.trivBattery) do
        if hit.isNone then
          if let some axs := (← TelperionS3.trivOne info.levelParams goal k i tac) then
            hit := some (i, axs)
        i := i + 1
      match hit with
      | some (j, axs) => {_LINE} s!"TRIV FLAG {{j}} axioms={{axs.toList}}"
      | none => {_LINE} "TRIV NONE"
  TelperionProbe.budget "HEAD" "FAILED" do
    forallTelescope ty fun _ body => do
      {_LINE} s!"HEAD OK {{TelperionS3.headOf body}}"
  TelperionProbe.budget "V8" "FAILED" do
    let proved := !((← collectAxioms TelperionProbe.target).contains ``sorryAx)
    let s := ty.consumeMData
    if s.isConstOf ``False then
      if proved then {_LINE} "V8 INCONSISTENT expanded statement is False"
      else {_LINE} "V8 VACUOUS expanded statement is False (the proof uses sorryAx)"
    else if s.isConstOf ``True then
      {_LINE} "V8 VACUOUS expanded statement is True"
    else
      forallTelescope ty fun _ body => do
        if body.consumeMData.isConstOf ``True then {_LINE} "V8 VACUOUS conclusion is True"
        else {_LINE} "V8 PASS"
  TelperionProbe.budget "V5" "FAILED" do
    let (empty, unknown, skipped) ← forallTelescope ty fun xs _ => do
      let mut empty : Array String := #[]
      let mut unknown : Array String := #[]
      let mut skipped : Array String := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then continue
        let nm := toString d.userName
        if d.binderInfo.isInstImplicit || (← whnfR d.type).isSort then
          skipped := skipped.push nm
          continue
        match ← TelperionS3.attempt (TelperionS3.domain d.type) with
        | some 0 => empty := empty.push nm
        | some 1 => pure ()
        | _ => unknown := unknown.push nm
      return (empty, unknown, skipped)
    {_LINE} s!"V5 DONE empty={{";".intercalate empty.toList}} unknown={{";".intercalate unknown.toList}} skipped={{";".intercalate skipped.toList}}"
"""

_RUNTIME_LIST = "[" + ", ".join(f'"{k}"' for k in RUNTIME_KINDS) + "]"

# (probe text, its S3 replacement): each must occur exactly once in the probe's rendered callback.
PATCHES = (
    (f'        else {_LINE} s!"{{kind}} {{err}} {{msg}}"\n',
     f"        else if ex.isRuntime && {_RUNTIME_LIST}.contains kind then\n"
     f'          {_LINE} s!"{{kind}} RUNTIME {{msg}}"\n'
     f'        else {_LINE} s!"{{kind}} {{err}} {{msg}}"\n'),
    (f"      catch ex =>\n"
     f'        {_LINE} s!"FALSE FAILED {{← ex.toMessageData.toString}}"\n',
     f"      catch ex =>\n"
     f"        if ex.isRuntime then throw ex\n"
     f'        {_LINE} s!"FALSE FAILED {{← ex.toMessageData.toString}}"\n'),
    ('  TelperionProbe.budget "NEGATION" "UNAVAILABLE" do\n',
     '  let negCx ← IO.mkRef (none : Option (List String))\n'
     '  TelperionProbe.budget "NEGATION" "UNAVAILABLE" do\n'),
    (f'      | .failure cs => {_LINE} s!"NEGATION FAILURE {{"; ".intercalate cs}}"\n',
     f"      | .failure cs =>\n"
     f"        negCx.set (some cs)\n"
     f'        {_LINE} s!"NEGATION FAILURE {{"; ".intercalate cs}}"\n'),
    ("def TelperionProbe.target : Lean.Name := ",
     _HELPERS + "def TelperionProbe.target : Lean.Name := "),
)


def render_callback(theorem: str, witness: str | None) -> str:
    """The ONE replay callback of S3: ``negation_probe.render_callback(theorem, witness)`` with the PATCHES applied
    and the S3 sections (FPLUS, ELAB, TRIV; S3b: HEAD, V8, V5) appended to its body. ValueError for a name the probe refuses, or when a
    patch does not match the probe's text exactly once."""
    src = probe.render_callback(theorem, witness)
    for old, new in PATCHES:
        n = src.count(old)
        if n != 1:
            raise ValueError(f"S3 patch matches the probe's callback {n} times, not once: {old.strip()[:80]!r}")
        src = src.replace(old, new)
    return src + _SECTIONS


# ---------------------------------------------------------------- the columns (§2a)

def probe_lines(lines: list[str]) -> list[str]:
    """The lines as the probe itself prints them: a FALSE / NEGATION RUNTIME line becomes the probe's own FAILED /
    UNAVAILABLE line (what its budget prints for a runtime exception). classify() reads these."""
    out = []
    for ln in lines:
        m = re.match(r"(FALSE|NEGATION) RUNTIME\b(.*)$", ln)
        out.append(f"{m.group(1)} {_PROBE_FOLD[m.group(1)]}{m.group(2)}" if m else ln)
    return out


def _one(lines: list[str], kind: str, required: bool) -> tuple[tuple[str, str] | None, str | None]:
    """(kind's one result line, None) or (None, why the protocol is broken). For FALSE, NEGATION and WITNESS a
    TIMEOUT line makes the kind inconclusive and its other lines are not read, as classify() reads them; otherwise
    exactly one line (at most one when not `required`) with a known status."""
    res = probe._results(lines, kind)
    for st, rest in res:
        if st == "TIMEOUT" and kind in ("FALSE", "NEGATION", "WITNESS"):
            return (st, rest), None
    if not res:
        return None, (f"{kind} printed no result line" if required else None)
    if len(res) > 1:
        return None, f"{kind} printed {len(res)} result lines; refusing a duplicated protocol"
    if res[0][0] not in STATUSES[kind]:
        return None, f"{kind} printed an unknown status {res[0][0]!r}"
    return res[0], None


def _protocol_error(lines: list[str], witness: bool) -> tuple[str | None, dict]:
    """(why every Lean column is ERROR, or None; the result line of each kind)."""
    if "MISSING" in lines:
        return "the constant is not in the replayed module (unknown or private name)", {}
    if "UNFOLD_EXHAUSTED" in lines:
        return "the statement's non-library definitions did not unfold within 1000 steps", {}
    nothm = [ln for ln in lines if ln.startswith("NOTTHEOREM")]
    if nothm:
        return f"the target is a {nothm[0][len('NOTTHEOREM '):]}, not a theorem (NOTTHEOREM)", {}
    got: dict[str, tuple[str, str] | None] = {}
    prem = [m for m in (re.fullmatch(r"PREMISES (\d+)", ln) for ln in lines) if m]
    if len(prem) != 1 or sum(ln.startswith("PREMISES") for ln in lines) != 1:
        return f"printed {sum(ln.startswith('PREMISES') for ln in lines)} PREMISES lines (want exactly one, a count)", {}
    got["PREMISES"] = ("OK", prem[0].group(1))
    for kind in ("FALSE", "NEGATION", "ELAB", "TRIV", "HEAD", "V8", "V5"):
        got[kind], why = _one(lines, kind, required=True)
        if why:
            return why, {}
    for kind in ("WITNESS", "REDUCED", "ALLOW"):
        if not witness:
            if probe._results(lines, kind):
                return f"{kind} line without a witness", {}
            continue
        got[kind], why = _one(lines, kind, required=kind == "WITNESS")
        if why:
            return why, {}
    refuted = got["NEGATION"][0] == "FAILURE"
    if not refuted and probe._results(lines, "FPLUS"):
        return "FPLUS line without a NEGATION FAILURE", {}
    got["FPLUS"], why = _one(lines, "FPLUS", required=False)
    if why:
        return why, {}
    st, rest = got["ELAB"]
    if st == "NA" and not rest.startswith("head="):
        return f"ELAB NA without its head: {rest!r}", {}
    st, rest = got["HEAD"]
    if st == "OK" and not re.fullmatch(r"\S+", rest):
        return f"HEAD OK without one head name: {rest!r}", {}
    st, rest = got["V5"]
    if st == "DONE" and not _V5_DONE.fullmatch(rest):
        return f"V5 DONE malformed: {rest!r}", {}
    st, rest = got["TRIV"]
    if st == "NA" and rest not in V6_NA:
        return f"TRIV NA with an unknown reason {rest!r}", {}
    if st == "FLAG":
        m = re.match(r"(\d+) (axioms=\[[^\]]*\])$", rest)
        if not m or int(m.group(1)) >= len(TRIV_BATTERY):
            return f"TRIV FLAG names no battery tactic: {rest!r}", {}
    return None, got


def _all_error(detail: str) -> S3Columns:
    return S3Columns("ERROR", "ERROR", "ERROR", "ERROR", "ERROR", detail=detail, HEAD="ERROR", V5elab="ERROR",
                     V8elab="ERROR")


_V5_DONE = re.compile(r"empty=(\S*) unknown=(\S*) skipped=(\S*)")


def _names(field_: str) -> list[str]:
    return [n for n in field_.split(";") if n]


def _v5(line: tuple[str, str], notes: list[str]) -> str:
    """S3b §2c: VACUOUS[elab] if a binder is IsEmpty; else UNCHECKED[elab](<binders>) if some binder is neither IsEmpty
    nor Nonempty by synthInstance (or its own budget ran out, or synthInstance failed); else PASS[elab]. A section that
    did not finish is UNCHECKED, never PASS. Instance and Sort binders are skipped and listed."""
    st, rest = line
    if st != "DONE":
        notes.append(f"V5[elab] did not finish: {st} {rest[:200]}")
        return f"UNCHECKED[elab](V5 check did not finish: {st})"
    empty, unknown, skipped = (_names(g) for g in _V5_DONE.fullmatch(rest).groups())
    if skipped:
        notes.append(f"V5[elab] skipped (instance or Sort binders): {', '.join(skipped)}")
    if empty:
        notes.append(f"V5[elab] empty binder(s): {', '.join(empty)}")
        return "VACUOUS[elab]"
    if unknown:
        return f"UNCHECKED[elab]({', '.join(unknown)})"
    return "PASS[elab]"


def _head(line: tuple[str, str]) -> str:
    st, rest = line
    return rest if st == "OK" else f"UNREAD({st})"


def _unclean(rest: str) -> str:
    m = re.match(r"axioms=\[([^\]]*)\]", rest)
    if not m:
        return "no readable axiom list"
    return ", ".join(a.strip() for a in m.group(1).split(",") if a.strip() and a.strip() not in CLEAN_AXIOMS)


def _v3(line: tuple[str, str], notes: list[str], ex: list[str]) -> str:
    st, rest = line
    if st in ("TIMEOUT", "RUNTIME"):
        notes.append(f"probe 'false' {'timed out' if st == 'TIMEOUT' else 'hit a runtime limit'}: {rest[:300]}")
        ex.append(EXEMPT_INCONCLUSIVE)
        return "inconclusive"
    if st == "PROVED":
        if probe._axiom_problem("false", rest) is None:
            return "VACUOUS"
        ex.append(EXEMPT_UNCLEAN_FALSE)
        return f"inconclusive(False proved with unclean axioms: {_unclean(rest)})"
    if st == "INCOMPLETE":
        notes.append(f"probe 'false' left goals, metavariables or sorry ({rest}); not counted")
    return "PROBE_ONLY"


def _fplus(line: tuple[str, str] | None) -> str:
    if line is None:
        why = "no FPLUS result line"
    else:
        st, rest = line
        if st == "PROVED":
            why = probe._axiom_problem("fplus", rest)
            if why is None:
                return "REFUTED(kernel-checked)"
        elif st == "INCOMPLETE":
            why = f"the proof left metavariables or sorry ({rest})"
        elif st == "TIMEOUT":
            why = f"timed out at maxHeartbeats {HEARTBEATS}"
        elif st == "RUNTIME":
            why = f"runtime exception: {rest}"
        else:
            why = rest
    return f"REFUTED(evaluated; kernel check failed: {why[:300]})"


def _f(line: tuple[str, str], fplus: tuple[str, str] | None, notes: list[str], ex: list[str]) -> str:
    st, rest = line
    if st == "SUCCESS":
        return F_NOT_REFUTED
    if st == "FAILURE":
        notes.append(f"plausible found a counterexample (seed {PLAUSIBLE_SEED}): {rest}")
        return _fplus(fplus)
    if st == "NO_TESTABLE":
        return F_UNSEARCHED
    ex.append(EXEMPT_INCONCLUSIVE)
    if st == "GAVEUP":
        return f"inconclusive(plausible gave up after {rest}: {GAVEUP_REASON})"
    if st == "UNAVAILABLE":
        return f"inconclusive(not evaluable on replay: {rest[:300]})"
    notes.append(f"negation probe {'timed out' if st == 'TIMEOUT' else 'hit a runtime limit'}: {rest[:300]}")
    return "inconclusive"


def _v4(got: dict, lines: list[str], witness: bool, notes: list[str]) -> str:
    if not witness:
        notes.append("no witness supplied")
        return "PROBE_ONLY"
    st, rest = got["WITNESS"]
    if st == "FAILED":
        notes.append(f"the witness does not check: {rest[:500]}")
        return "ERROR"
    if st == "NOANTECEDENT":
        return "N/A(no Prop antecedents)"
    if st == "PROVED":
        bad = (probe._axiom_problem("witness", rest) or probe._reduced_problem(probe._results(lines, "REDUCED"))
               or probe._allow_problem(probe._results(lines, "ALLOW")))
        if bad is None:
            return "WITNESSED"
        notes.append(bad)
    elif st == "TIMEOUT":
        notes.append(f"probe 'witness' timed out at maxHeartbeats {HEARTBEATS} (inconclusive)")
    else:
        notes.append(f"probe 'witness' left metavariables or sorry ({rest}); not counted")
    return "PROBE_ONLY"


def _v6(line: tuple[str, str]) -> str:
    st, rest = line
    if st == "NONE":
        return "-"
    if st == "NA":
        return V6_NA[rest]
    if st == "FLAG":
        i, axioms = rest.split(" ", 1)
        bad = probe._axiom_problem("triv", axioms)
        if bad is None:
            return f"FLAG(conclusion provable without hypotheses: {TRIV_BATTERY[int(i)]})"
        return f"N/A(battery inconclusive: {bad[:200]})"
    if st in ("TIMEOUT", "RUNTIME"):                 # bb N-1: it ran, out of budget; not "did not run"
        return f"N/A(battery inconclusive: {st} {rest[:200]})"
    return f"N/A(battery did not run: {st} {rest[:200]})"


def columns(lines: list[str], witness: bool) -> S3Columns:
    """The S3 columns from the callback's lines (tag stripped), per the sheet's §2a table, then the classify()
    cross-check (`cross_check`); see the module docstring."""
    why, got = _protocol_error(lines, witness)
    if why:
        cols = _all_error(why)
    else:
        notes: list[str] = []
        ex: list[str] = []
        v8 = V8_ELAB_VALUES[got["V8"][0]]
        cols = S3Columns(F=_f(got["NEGATION"], got["FPLUS"], notes, ex), V3=_v3(got["FALSE"], notes, ex),
                         V4=_v4(got, lines, witness, notes), V1elab=V1_ELAB_VALUES[got["ELAB"][0]],
                         V6=_v6(got["TRIV"]), notes=notes, exemptions=list(dict.fromkeys(ex)),
                         HEAD=_head(got["HEAD"]), PREMISES=int(got["PREMISES"][1]), V5elab=_v5(got["V5"], notes),
                         V8elab=v8, alerts=[INCONSISTENT_ALERT] if v8.startswith("INCONSISTENT") else [])
    cols.verdict = probe.classify(probe_lines(lines), witness).verdict
    cols.discrepancy = cross_check(cols, cols.verdict)
    return cols


def expected_verdict(cols: S3Columns) -> str:
    """classify()'s verdict as the columns say it must be (sheet §2), read in classify's own order: ERROR iff some
    column is ERROR; then VACUOUS iff V3 = VACUOUS; then REFUTED iff F = REFUTED(...); then WITNESSED iff V4 =
    WITNESSED; else PROBE_ONLY (bb S-d: an unclean-axiom False and the inconclusive values have no verdict of their
    own, so they land here or on whatever the other columns give)."""
    if "ERROR" in (cols.F, cols.V3, cols.V4, cols.V1elab, cols.V6, cols.HEAD, cols.V5elab, cols.V8elab):
        return "ERROR"
    if cols.V3 == "VACUOUS":
        return "VACUOUS"
    if cols.F.startswith("REFUTED("):
        return "REFUTED"
    if cols.V4 == "WITNESSED":
        return "WITNESSED"
    return "PROBE_ONLY"


def cross_check(cols: S3Columns, verdict: str) -> str | None:
    """None when classify()'s `verdict` agrees with the columns, else the DISCREPANCY text."""
    want = expected_verdict(cols)
    if want == verdict:
        return None
    return (f"DISCREPANCY(S3 cross-check: columns give {want}, classify gives {verdict}; F={cols.F}, V3={cols.V3}, "
            f"V4={cols.V4})")


def require_agreement(cols: S3Columns) -> None:
    """Raise S3Discrepancy when the cross-check disagreed."""
    if cols.discrepancy:
        raise S3Discrepancy(cols.discrepancy)


def columns_from_replay(r: lean_replay.ReplayResult, spec: ProbeSpec) -> S3Columns:
    """The columns of a replay run of the S3 callback. A FAILED or ERROR replay makes every Lean column ERROR, with
    the probe's reading of why (classify_replay)."""
    if r.status != "OK":
        res = probe.classify_replay(r, spec)
        cols = _all_error(res.detail)
        cols.verdict = res.verdict
        cols.discrepancy = cross_check(cols, cols.verdict)
        return cols
    cols = columns(r.lines, spec.witness is not None)
    cols.olean_sha256, cols.axioms = r.olean_sha256, r.axioms
    return cols


def run_s3(spec: ProbeSpec, project=None, wrapper: list[str] | None = None, timeout: int = 1800, *,
           untrusted_paths=(), trusted_env=None, manifest=None, elan_home=None,
           memory_mb: int | None = lean_replay.DEFAULT_MEMORY_MB, allow_sorry: bool = False) -> S3Columns:
    """ONE replay of `spec.module` running the S3 callback (`render_callback`), as negation_probe.run_probe runs
    the probe's; see the module docstring. Applied by the caller to the rows the battery labels (the cited theorems
    of the emitter's theorem list), never to interior computation lemmas. `allow_sorry` (bb G-1) is passed to the
    replay: by default a target that uses sorryAx is refused there, and every Lean column is ERROR (on a real row a
    sorry is its own stop); only a planted zoo row (t_false) sets it."""
    try:
        callback = render_callback(spec.theorem, spec.witness)
    except ValueError as exc:
        return _all_error(str(exc))
    r = lean_replay.run_replay(spec.module, callback, project=project, untrusted_paths=untrusted_paths,
                               trusted_imports=spec.imports, trusted_env=trusted_env, manifest=manifest,
                               elan_home=elan_home, wrapper=wrapper, timeout=timeout, allow_sorry=allow_sorry,
                               memory_mb=memory_mb)
    return columns_from_replay(r, spec)


# ---------------------------------------------------------------- into the battery

def s3_row(theorem: str, cols: S3Columns, **python_cols) -> Row:
    """A battery Row whose Lean columns F, V3, V4 and V6 come from `cols`; the Python columns (V1[text], V2, V5, V8,
    V9, shape, emitter) are the caller's."""
    return Row(theorem, F=cols.F, V3=cols.V3, V4=cols.V4, V6=cols.V6, **python_cols)


def combine_v8(text_value: str, elab: str) -> str:
    """S3b §2b: V8[elab] replaces V8[text] in the label when present. A disagreement (text VACUOUS, elab PASS) is a
    DISCREPANCY that BLOCKS the label (fail closed, bb A-5)."""
    if not elab:
        return text_value
    if text_value.startswith("VACUOUS") and elab.startswith("PASS"):
        return f"DISCREPANCY(V8[text]={text_value}, V8[elab]={elab})"
    return elab


def combine_v5(text_value: str, elab: str) -> str:
    """S3b §2c: V5[elab] replaces V5[text] in the label when present; V5[text] is printed beside (report_lines)."""
    return elab or text_value


def battery_shape(theorem: str, cols: S3Columns, emitter: str | None = None, emit_shape: str | None = None) -> str:
    """S3b §2a: the shape from the Lean-side HEAD (decide_shape, with its registry cross-check when an emitter is
    named). An all-ERROR row stays `ordinary` (its ERROR columns block it); a HEAD that was not read is a DISCREPANCY
    that blocks, never a silent `ordinary`."""
    if cols.HEAD == "ERROR":
        return ORDINARY
    if not cols.HEAD or cols.HEAD.startswith("UNREAD("):
        return f"DISCREPANCY(HEAD not read: {cols.HEAD or 'no HEAD'})"
    return decide_shape(cols.HEAD, emitter, theorem if emitter is not None else None, emit_shape)


def battery_row(theorem: str, cols: S3Columns, text: str, *, emitter: str | None = None,
                emit_shape: str | None = None, artifact_hash: str = "-", records=(), **python_cols) -> Row:
    """The battery Row of one probed theorem (S3b). Every gating column is derived by the battery from the RAW probe
    values in `cols` (bb ruling 2da1831b R-3):
    - shape from HEAD (battery_shape: decide_shape and its registry cross-check);
    - V3 and V3[probe] by derive_v3 (on a refutation shape V3 needs a K3 record for THIS theorem at `artifact_hash`
      among `records`, else OPEN(no kernel record), and the false probe's own result is V3[probe]; on an ordinary
      shape the probe's value stands);
    - V3[premises] by derive_v3_premises, has_premises = PREMISES > 0 (the probe's bounded count);
    - V4 by derive_v4 (N/A(refutation) on a refutation shape);
    - V1[text] from `text`; V5 and V8 the [elab] values when present (combine_v5 / combine_v8, which keep the text
      value otherwise and turn a V8 text/elab disagreement into a blocking DISCREPANCY).
    F and V6 are the probe's. V2, V9 and anything else are the caller's (`python_cols`)."""
    shape = battery_shape(theorem, cols, emitter, emit_shape)
    v3 = derive_v3(shape, cols.V3, theorem, artifact_hash, records)
    return Row(theorem, F=cols.F, V3=v3.V3, V3p=v3.V3p, K3=v3.K3, V4=derive_v4(shape, cols.V4), V6=cols.V6,
               V1=v1_text(text).get(theorem, "NOT_RUN"),
               V5=combine_v5(v5_text(text).get(theorem, "UNCHECKED[text]"), cols.V5elab),
               V8=combine_v8(v8_text(text).get(theorem, "UNCHECKED[text]"), cols.V8elab),
               shape=shape, V3prem=derive_v3_premises(shape, (cols.PREMISES or 0) > 0, cols.V3), emitter=emitter,
               **python_cols)


def report_lines(theorem: str, cols: S3Columns, text: str, **kw) -> tuple[str, str]:
    """The two report lines of one row, in the registration's format (sheet §4): the columns, with V5[text] and
    V8[text] printed beside the [elab] values that replace them in the label, then the label."""
    row = battery_row(theorem, cols, text, **kw)
    head = (f"{theorem} | HEAD {cols.HEAD} | PREMISES {cols.PREMISES} | shape {row.shape} | "
            f"V5[text] {v5_text(text).get(theorem, 'UNCHECKED[text]')} | "
            f"V8[text] {v8_text(text).get(theorem, 'UNCHECKED[text]')} | V1[text] {row.V1}")
    return head, f"   LABEL: {s3_label(row, cols)}"


def s3_label(row: Row, cols: S3Columns) -> str:
    """The battery's label with V1[elab] printed beside it (non-gating, spec §2 / bb P-2). No label past a
    DISCREPANCY: S3Discrepancy is raised instead."""
    require_agreement(cols)
    return f"{label(row)} | V1[elab]={cols.V1elab}"


# ---------------------------------------------------------------- §4 the zoo (the sheet's table)

class ZooRow(NamedTuple):
    name: str
    lean: str
    witness: str | None = None
    allow_sorry: bool = False         # bb G-1: only the planted t_false carries a sorry

    @property
    def module(self) -> str:
        return f"S3Zoo_{self.name}"


ZOO = (
    ZooRow("t_refl", "theorem t_refl (x : ℕ) : x = x := rfl"),
    ZooRow("t_addzero", "theorem t_addzero (a : ℕ) : a + 0 = a := Nat.add_zero a"),
    ZooRow("t_closed", "theorem t_closed : (2 : ℕ) + 2 = 4 := rfl"),
    ZooRow("t_contra", "theorem t_contra (x : ℤ) (h1 : x < 0) (h2 : 0 < x) : x = 7 := by omega"),
    ZooRow("t_unsat", "theorem t_unsat (x : ℝ) (h : x * x < 0) : x = 1 := by nlinarith [mul_self_nonneg x]"),
    ZooRow("t_false", "theorem t_false : ∀ n : ℕ, n < 5 := sorry", allow_sorry=True),
    ZooRow("t_alone", "theorem t_alone (x : ℕ) (h : 3 < x) : 0 ≤ x := Nat.zero_le x", "⟨4, by norm_num, trivial⟩"),
    ZooRow("t_gen", "theorem t_gen (x : ℕ) (h : 3 < x) : 4 ≤ x := h", "⟨4, by norm_num, trivial⟩"),
    ZooRow("t_def", "def t_def : ℕ := 3"),
    ZooRow("t_real", "theorem t_real (x : ℝ) (h : 0 < x) : 0 < x * x := by positivity"),
    ZooRow("t_rare", "theorem t_rare (n : ℕ) (h : n = 123456789) : n % 2 = 1 := by subst h; norm_num"),
    # S3b zoo v2 (VACUITY_S3B_SHEET v0.3 §4)
    ZooRow("t_true_stub", "def StubP : Prop := True\ntheorem t_true_stub : StubP := trivial"),
    ZooRow("t_hidden_stub", "def HidP (n : ℕ) : Prop := 0 ≤ n → True\ntheorem t_hidden_stub : ∀ n, HidP n := fun _ _ => trivial"),
    ZooRow("t_list", "theorem t_list (l : List ℕ) : l.length ≤ l.length + 1 := Nat.le_succ _"),
    ZooRow("t_notform", "theorem t_notform : ¬ ((2 : ℕ) + 2 = 5) := by decide"),
    ZooRow("t_false_form", "theorem t_false_form (h : (1 : ℕ) = 2) : False := absurd h (by decide)"),
    ZooRow("t_fin0", "theorem t_fin0 (i : Fin 0) : (i : ℕ) = 7 := i.elim0"),
    ZooRow("t_fin_n", "theorem t_fin_n (n : ℕ) (i : Fin n) : (i : ℕ) < n := i.isLt"),
    ZooRow("t_rare_w", "theorem t_rare_w (n : ℕ) (h : n = 123456789) : n % 2 = 1 := by subst h; norm_num",
           "⟨123456789, rfl, trivial⟩"),
)
