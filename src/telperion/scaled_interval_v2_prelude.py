"""The ScaledIntervalV2 Lean prelude (W1a): inv, sqrt, pi and log by exp bracketing, on top of the UNCHANGED
ScaledInterval prelude (imported, never edited).

DRAFT, NOT COMPILED: b-1, a Lean block that is its own word of the user's, compiles it. Until then no
statement or proof below is checked, and only a compiled, controlled version is cited.
Statements: reviewed as text before b-1; that review is not part of this repository.
"""
from __future__ import annotations

import re

from .lean_lint import gated_text


def scaled_interval_v2_prelude_lean() -> str:
    """The full ``ScaledIntervalV2.lean`` module text."""
    return gated_text(_PRELUDE_V2, path="scaled_interval_v2_prelude.scaled_interval_v2_prelude_lean")


_BLOCK_START = re.compile(r"(def|theorem|lemma) ")
_CONTEXT_LINE = re.compile(r"(import |namespace |section\b|variable )")


def scaled_interval_v2_statement_blocks(lean: str | None = None) -> list[str]:
    """The prelude's statement text, block by block (a-4 c4, PIN-1; bb's n-1), from `lean` or the module's own text.

    In file order: each line that sets the statements' context (`import`, `namespace`, `section`, `variable`); each
    `def`, to the next blank line, comment or block; and each `theorem` or `lemma` from its keyword to its ` := by`.
    Doc comments, comments and proofs are not taken. A change to a proof moves the whole text's hash, not this one."""
    lines = (_PRELUDE_V2 if lean is None else lean).split("\n")
    blocks, i = [], 0
    while i < len(lines):
        line = lines[i]
        if _CONTEXT_LINE.match(line):
            blocks.append(line)
            i += 1
            continue
        if not _BLOCK_START.match(line):
            i += 1
            continue
        j, acc = i, []
        if line.startswith("def "):
            while j < len(lines) and lines[j].strip() and (j == i or not (
                    _BLOCK_START.match(lines[j]) or lines[j].startswith("/-") or _CONTEXT_LINE.match(lines[j]))):
                acc.append(lines[j])
                j += 1
        else:
            while True:
                if j >= len(lines):
                    raise ValueError(f"the statement at line {i + 1} has no ' := by'")
                acc.append(lines[j])
                j += 1
                if " := by" in acc[-1]:
                    acc[-1] = acc[-1][: acc[-1].index(" := by") + len(" := by")]
                    break
        blocks.append("\n".join(acc))
        i = j
    return blocks


_PRELUDE_V2 = r'''/-
ScaledIntervalV2 -- W1a extensions of Telperion's fixed-scale integer interval kernel:
`RI.inv`, `RI.sqrt`, `RI.pi` and `RI.logOK` (log by exp bracketing). Each operation is computable `ℤ`
arithmetic decided by `decide +kernel`; each `mem_*` lemma is stated once, in this draft, which has not
been compiled. The base prelude `ScaledInterval` is imported unchanged.

conjecture1_proved = False.
-/
import ScaledInterval

namespace ScaledInterval

/-! ### Operations -/

/-- `1/x` for a box with `0 < lo`: `⟨S*S / hi, S*S / lo + 1⟩`. -/
def RI.inv (S : ℤ) (a : RI) : RI := ⟨S * S / a.hi, S * S / a.lo + 1⟩

/-- `√x` for a box with `0 ≤ lo`: `S·√x = √(S·(S·x))`. -/
def RI.sqrt (S : ℤ) (a : RI) : RI := ⟨Int.sqrt (S * a.lo), Int.sqrt (S * a.hi) + 1⟩

/-- `π` from Mathlib's twenty-digit decimal bounds. -/
def RI.pi (S : ℤ) : RI :=
  ⟨S * 314159265358979323846 / 10 ^ 20, S * 314159265358979323847 / 10 ^ 20 + 1⟩

/-- Domain checks decided per node by the kernel (bb L-1). -/
def RI.posOK (a : RI) : Bool := decide (0 < a.lo)
def RI.nonnegOK (a : RI) : Bool := decide (0 ≤ a.lo)

/-- `log` by exp bracketing: `exp (A/S) ≤ x ≤ exp (B/S)`, decided through `RI.expR`. -/
def RI.logOK (S : ℤ) (a : RI) (A B : ℤ) (ka na kb nb : ℕ) (ra rb : ℤ) : Bool :=
  RI.expSmallOK S ⟨A, A⟩ ka && RI.expRemOK S na ra &&
  RI.expSmallOK S ⟨B, B⟩ kb && RI.expRemOK S nb rb &&
  decide ((RI.expR S ⟨A, A⟩ ka na ra).hi ≤ a.lo) &&
  decide (a.hi ≤ (RI.expR S ⟨B, B⟩ kb nb rb).lo)

/-! ### Soundness -/

section
variable {S : ℤ}

lemma RI.mem_point (hS : 0 < S) (A : ℤ) : (⟨A, A⟩ : RI).Mem S ((A : ℝ) / S) := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have e : (S : ℝ) * ((A : ℝ) / S) = A := by field_simp
  exact ⟨by rw [e], by rw [e]⟩

theorem RI.mem_inv (hS : 0 < S) {a : RI} {x : ℝ} (hlo : 0 < a.lo) (hx : a.Mem S x) :
    (RI.inv S a).Mem S x⁻¹ := by
  obtain ⟨h1, h2⟩ := hx
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo' : (0 : ℝ) < a.lo := by exact_mod_cast hlo
  have hSx : (0 : ℝ) < S * x := lt_of_lt_of_le hlo' h1
  have hx0 : 0 < x := pos_of_mul_pos_right hSx hS'.le
  have hhi : (0 : ℤ) < a.hi := by exact_mod_cast lt_of_lt_of_le hSx h2
  have e : (S : ℝ) * x⁻¹ = ((S : ℝ) * S) / ((S : ℝ) * x) := by field_simp
  have L := (div_floor_bounds (S * S) a.hi hhi).1
  have U := (div_floor_bounds (S * S) a.lo hlo).2
  push_cast at L U
  have q0 : (0 : ℤ) ≤ S * S / a.hi := Int.ediv_nonneg (by positivity) hhi.le
  have q1 : (0 : ℤ) ≤ S * S / a.lo + 1 := by
    have := Int.ediv_nonneg (by positivity : (0 : ℤ) ≤ S * S) hlo.le; omega
  constructor
  · show ((S * S / a.hi : ℤ) : ℝ) ≤ (S : ℝ) * x⁻¹
    rw [e, le_div_iff₀ hSx]
    calc ((S * S / a.hi : ℤ) : ℝ) * ((S : ℝ) * x)
        ≤ ((S * S / a.hi : ℤ) : ℝ) * a.hi := mul_le_mul_of_nonneg_left h2 (by exact_mod_cast q0)
      _ ≤ (S : ℝ) * S := L
  · show (S : ℝ) * x⁻¹ ≤ ((S * S / a.lo + 1 : ℤ) : ℝ)
    rw [e, div_le_iff₀ hSx]
    calc (S : ℝ) * S ≤ ((S * S / a.lo + 1 : ℤ) : ℝ) * a.lo := by push_cast; exact U
      _ ≤ ((S * S / a.lo + 1 : ℤ) : ℝ) * ((S : ℝ) * x) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast q1)

/-- √x at scale S. The hypothesis 0 ≤ a.lo is a guard by policy, not needed for truth: Real.sqrt and Int.sqrt
send a negative to 0, so the enclosure holds without it, but no certificate may enclose that junk value (M-2).
A node proves it by its decided nonnegOK fact. -/
theorem RI.mem_sqrt (hS : 0 < S) {a : RI} {x : ℝ} (hlo : 0 ≤ a.lo) (hx : a.Mem S x) :
    (RI.sqrt S a).Mem S (Real.sqrt x) := by
  obtain ⟨h1, h2⟩ := hx
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hSx : (0 : ℝ) ≤ S * x := le_trans (by exact_mod_cast hlo) h1
  have e : (S : ℝ) * Real.sqrt x = Real.sqrt ((S : ℝ) * ((S : ℝ) * x)) := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hS'.le]
  have nlo : (0 : ℤ) ≤ S * a.lo := mul_nonneg hS.le hlo
  have nhi : (0 : ℤ) ≤ S * a.hi := by
    have : (0 : ℝ) ≤ a.hi := le_trans hSx h2
    exact mul_nonneg hS.le (by exact_mod_cast this)
  constructor
  · show ((Int.sqrt (S * a.lo) : ℤ) : ℝ) ≤ (S : ℝ) * Real.sqrt x
    rw [e]
    have hsq : Int.sqrt (S * a.lo) * Int.sqrt (S * a.lo) ≤ S * a.lo := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = S * a.lo := ⟨_, Int.toNat_of_nonneg nlo⟩
      rw [← hn, Int.sqrt_natCast]
      exact_mod_cast Nat.sqrt_le n
    have hnn : (0 : ℤ) ≤ Int.sqrt (S * a.lo) := Int.sqrt_nonneg _
    apply Real.le_sqrt_of_sq_le
    have : ((Int.sqrt (S * a.lo) : ℤ) : ℝ) ^ 2 ≤ ((S * a.lo : ℤ) : ℝ) := by
      exact_mod_cast (by nlinarith [hsq] : Int.sqrt (S * a.lo) ^ 2 ≤ S * a.lo)
    push_cast at this
    nlinarith [h1, hS'.le]
  · show (S : ℝ) * Real.sqrt x ≤ ((Int.sqrt (S * a.hi) + 1 : ℤ) : ℝ)
    rw [e]
    have hlt : S * a.hi < (Int.sqrt (S * a.hi) + 1) * (Int.sqrt (S * a.hi) + 1) := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = S * a.hi := ⟨_, Int.toNat_of_nonneg nhi⟩
      have h := Nat.lt_succ_sqrt n
      rw [Nat.succ_eq_add_one] at h
      rw [← hn, Int.sqrt_natCast]
      exact_mod_cast h
    have hnn : (0 : ℝ) ≤ ((Int.sqrt (S * a.hi) + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by have := Int.sqrt_nonneg (S * a.hi); omega : (0 : ℤ) ≤ Int.sqrt (S * a.hi) + 1)
    rw [Real.sqrt_le_left hnn]   -- √y ≤ z ↔ y ≤ z^2 for z ≥ 0 (name TO CHECK)
    have : ((S * a.hi : ℤ) : ℝ) ≤ ((Int.sqrt (S * a.hi) + 1 : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [hlt] : S * a.hi ≤ (Int.sqrt (S * a.hi) + 1) ^ 2)
    push_cast at this ⊢
    nlinarith [h2, hS'.le]

theorem RI.mem_pi (hS : 0 < S) : (RI.pi S).Mem S Real.pi := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  -- 3.14159265358979323846 < π < 3.14159265358979323847 (Mathlib's decimal bounds; names TO CHECK)
  have h := RI.mem_ofRange (S := S) hS (by norm_num : 0 < 10 ^ 20) (by norm_num : 0 < 10 ^ 20)
    (p₁ := 314159265358979323846) (p₂ := 314159265358979323847) (x := Real.pi)
    (l := (314159265358979323846 : ℝ) / (10 ^ 20 : ℕ)) (u := (314159265358979323847 : ℝ) / (10 ^ 20 : ℕ))
    (by norm_num) (by norm_num) (by norm_num at hlo ⊢; linarith) (by norm_num at hhi ⊢; linarith)
  simpa [RI.pi, RI.ofRange] using h

theorem RI.mem_log (hS : 0 < S) {a : RI} {x : ℝ} (hx : a.Mem S x) {A B : ℤ} {ka na kb nb : ℕ}
    {ra rb : ℤ} (hok : RI.logOK S a A B ka na kb nb ra rb = true) :
    (⟨A, B⟩ : RI).Mem S (Real.log x) := by
  simp only [RI.logOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsa, hra⟩, hsb⟩, hrb⟩, hA⟩, hB⟩ := hok
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have EA := RI.mem_expR hS (RI.mem_point hS A) hsa hra
  have EB := RI.mem_expR hS (RI.mem_point hS B) hsb hrb
  -- S·exp(A/S) ≤ (expR ..).hi ≤ a.lo ≤ S·x, and S·x ≤ a.hi ≤ (expR ..).lo ≤ S·exp(B/S)
  have hxA : Real.exp ((A : ℝ) / S) ≤ x := by
    have : (S : ℝ) * Real.exp ((A : ℝ) / S) ≤ (S : ℝ) * x :=
      EA.2.trans ((by exact_mod_cast hA : ((RI.expR S ⟨A, A⟩ ka na ra).hi : ℝ) ≤ a.lo).trans hx.1)
    exact le_of_mul_le_mul_left this hS'
  have hxB : x ≤ Real.exp ((B : ℝ) / S) := by
    have : (S : ℝ) * x ≤ (S : ℝ) * Real.exp ((B : ℝ) / S) :=
      hx.2.trans ((by exact_mod_cast hB : (a.hi : ℝ) ≤ (RI.expR S ⟨B, B⟩ kb nb rb).lo).trans EB.1)
    exact le_of_mul_le_mul_left this hS'
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxA
  constructor
  · show (A : ℝ) ≤ (S : ℝ) * Real.log x
    have : (A : ℝ) / S ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxA
    rw [div_le_iff₀ hS'] at this; linarith
  · show (S : ℝ) * Real.log x ≤ B
    have : Real.log x ≤ (B : ℝ) / S := (Real.log_le_iff_le_exp hx0).2 hxB
    rw [le_div_iff₀ hS'] at this; linarith

end

end ScaledInterval
'''
