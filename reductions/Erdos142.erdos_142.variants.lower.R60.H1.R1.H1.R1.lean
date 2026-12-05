import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1

open Erdos142 Real

/-- At dyadic lengths the quasipolynomial progression bound gives stretched
exponential decay in the scale index. The prefactor covers small scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧ ∀ j : ℕ,
      (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ A * exp (-c * (j : ℝ) ^ ε)

/-- Stretched exponential decay dominates the quadratic weight, since
j to any positive power eventually dominates every multiple of log j. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε →
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * exp (-c * (j : ℝ) ^ ε))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1.H1 := by
  intro hd hs k hk hres
  obtain ⟨A, c, ε, hA, hc, hε, hbound⟩ := hd k hk hres
  let f (j : ℕ) := ((j : ℝ) + 1) ^ 2 * exp (-c * (j : ℝ) ^ ε)
  have hf : Summable f := hs c ε hc hε
  refine ⟨A * ∑' j, f j, fun t => ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range t, A * f j := by
      apply Finset.sum_le_sum
      intro j _
      simpa [f, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hbound j) (sq_nonneg ((j : ℝ) + 1))
    _ = A * ∑ j ∈ Finset.range t, f j := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum _ (fun j _ => by dsimp [f]; positivity)) hA.le

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1
