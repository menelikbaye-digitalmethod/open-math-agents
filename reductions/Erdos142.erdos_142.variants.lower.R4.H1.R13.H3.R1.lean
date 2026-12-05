import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13
import Mathlib

/-!
H1 is a weighted p-series lemma: for every positive epsilon the product
j^epsilon * j^(-(1+2*epsilon)) is summable, since the combined exponent is
-(1+epsilon), strictly below -1. H2 retains an eventual pointwise dyadic
density bound with that exponent. Multiplying this bound by j^epsilon
and applying H1 proves weighted summability. No fixed power saving is
imposed: epsilon may depend on the progression length.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * (j : ℝ) ^ (-(1 + 2 * ε)))

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ (j : ℝ) ^ (-(1 + 2 * ε))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H3 := by
  intro hseries hpoint k hk
  obtain ⟨ε, hε, hb⟩ := hpoint k hk
  refine ⟨ε, hε, ?_⟩
  apply (hseries ε hε).of_norm_bounded_eventually_nat
  filter_upwards [hb] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (Nat.cast_nonneg j) ε)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1
