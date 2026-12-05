import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1

open Erdos142 Filter Real
open scoped BigOperators

/-- A power saving beyond one logarithm for the extremal density. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop,
      (r k L : ℝ) ≤ L / (log (L : ℝ)) ^ (1 + δ)

/-- The logarithmic majorant on the upper square-root interval has
a power saving even after discarding any fixed initial segment. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
    M ≤ Nat.sqrt N + 1 ∧
    (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N,
      ((L : ℝ) / (log (L : ℝ)) ^ (1 + δ)) / (L : ℝ) ^ 2) *
        (log (N : ℝ)) ^ ε ≤ 1 / 8

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2.H1 := by
  intro density majorant k hk hmod
  obtain ⟨δ, hd, hL⟩ := density k hk hmod
  obtain ⟨M, hM⟩ := eventually_atTop.mp hL
  obtain ⟨ε, he, he1, hN⟩ := majorant δ hd M
  refine ⟨ε, he, he1, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hn hpos
  apply le_trans _ hn.2
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (log_nonneg (by exact_mod_cast hpos)) _)
  apply Finset.sum_le_sum
  intro L hmem
  exact div_le_div_of_nonneg_right (hM L (hn.1.trans (Finset.mem_Icc.mp hmem).1)) (sq_nonneg _)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1
