import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1

open Finset

/-- A cubic saving in the dyadic index for progression-free level sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (B : Finset ℕ), (B : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      (((B.filter fun n => Nat.log 2 n = j).card : ℝ) * ((j : ℝ) + 1) ^ 3)
        ≤ D * (2 : ℝ) ^ j

/-- A weighted finite sum over fibers with cubic decay is uniformly bounded,
by comparison with the sum of reciprocal squares. -/
def H2 : Prop :=
  ∀ (B : Finset ℕ) (f : ℕ → ℕ) (D : ℝ), 0 ≤ D →
    (∀ j : ℕ, ((B.filter fun n => f n = j).card : ℝ) * ((j : ℝ) + 1) ^ 3
      ≤ D * (2 : ℝ) ^ j) →
    (∑ n ∈ B, ((f n : ℝ) + 1) / (2 : ℝ) ^ f n) ≤ 2 * D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2.H1 := by
  intro hd hs k hk ho
  obtain ⟨D, hD, h⟩ := hd k hk ho
  exact ⟨2 * D, fun B hB => hs B (Nat.log 2) D hD (h B hB)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1
