import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1
import Mathlib

/-!
H1 bounds the natural ceiling of x plus one by twice x when x is at least
two. H2 retains the logarithmic density budget for all progression lengths
at least five. The rounding estimate costs a factor of 16 in the fourth
power, and the budget has a factor of 32, giving the strict target bound.
The same rounding argument is also used in our four-term companion pair.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ x : ℝ, 2 ≤ x → (((⌈x⌉₊ + 1 : ℕ) : ℝ)) ≤ 2 * x

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ N : ℕ in atTop,
    32 * (r k N : ℝ) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1.H2 := by
  intro hround hbudget k hk
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget k hk, hlog.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with N hN hL hpos
  have hNP : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
  have hr : (0 : ℝ) ≤ (r k N : ℝ) := Nat.cast_nonneg _
  have hb := hround (Real.log (N : ℝ)) hL
  have hpow : ((((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) ≤
      16 * Real.log (N : ℝ) ^ 4 := by
    push_cast
    calc
      ((⌈Real.log (N : ℝ)⌉₊ : ℝ) + 1) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by simpa using hb) 4
      _ = 16 * Real.log (N : ℝ) ^ 4 := by ring
  have hd : (0 : ℝ) < ((((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) := by
    positivity
  apply (lt_div_iff₀ hd).2
  have hm := mul_le_mul_of_nonneg_left hpow hr
  nlinarith

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2
