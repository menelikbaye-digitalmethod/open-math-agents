import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2

open Erdos142 Filter Real
open scoped BigOperators

/-- A logarithmic tail estimate for the harmonic sum of extremal densities. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2) *
        (log (N : ℝ)) ^ ε ≤ 1 / 8

/-- Partitioning into intervals of length L controls density at each scale.
Summing these comparisons gives a harmonic gain over the upper half of the log scales. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) * log (N : ℝ) ≤ 4 * (N : ℝ) *
        (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1.H2 := by
  intro htail hscale k hk hmod
  obtain ⟨ε, hpos, hsmall, ht⟩ := htail k hk hmod
  refine ⟨ε, hpos, hsmall, ?_⟩
  filter_upwards [ht, hscale k (by omega), eventually_ge_atTop (2 : ℕ)] with N hT hS hN
  intro M _ _ hsub hfree
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  apply (le_div_iff₀ (rpow_pos_of_pos hl _)).mpr
  rw [rpow_add hl, rpow_one]
  have h := mul_le_mul_of_nonneg_right (hS _ hsub hfree) (rpow_nonneg hl.le ε)
  have ht' := mul_le_mul_of_nonneg_left hT (show 0 ≤ 4 * (N : ℝ) by positivity)
  linarith only [h, ht']

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2
