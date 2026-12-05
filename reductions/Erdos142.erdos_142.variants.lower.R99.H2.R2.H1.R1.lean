import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1

open Erdos142 Real

/-- A logarithmic density saving on each dyadic interval. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∃ D : ℝ,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + 2 * δ)

/-- On shell j the increment is bounded by a constant times
(j+1)^δ / 2^j, leaving a summable power after the density saving. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ D : ℝ, ∃ C : ℝ, ∀ A : Finset ℕ,
    (∀ j : ℕ, ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
      D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + 2 * δ)) →
    ∑ n ∈ A, (log ((n : ℝ) + 2) ^ (1 + δ) -
      log ((n : ℝ) + 1) ^ (1 + δ)) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2.H1 := by
  rintro ⟨δ, hδ, hshell⟩ hsum
  refine ⟨δ, hδ, ?_⟩
  intro k hk hmod
  obtain ⟨D, hD⟩ := hshell k hk hmod
  obtain ⟨C, hC⟩ := hsum δ hδ D
  exact ⟨C, fun A hA ↦ hC A (hD A hA)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1
