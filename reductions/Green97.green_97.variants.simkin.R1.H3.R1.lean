import OMAReductions.R_Green97_green_97_variants_simkin_R1
import Mathlib

-- Reduction of Green97.green_97.variants.simkin.R1.H3
-- Credit: @vantawhiteout
-- Splits the witness c at 2.

namespace OMA.R_Green97_green_97_variants_simkin_R1_H3_R1

def H1 : Prop :=
  ∃ c : ℝ, 1.94 < c ∧ c < 2 ∧
    ∀ᶠ n : ℕ in Filter.atTop, (Green97.numQueens n : ℝ) ≤ ((n : ℝ) * Real.exp (-c)) ^ n

def H2 : Prop :=
  ∃ c : ℝ, 2 ≤ c ∧
    ∀ᶠ n : ℕ in Filter.atTop, (Green97.numQueens n : ℝ) ≤ ((n : ℝ) * Real.exp (-c)) ^ n

theorem main : H1 → H2 → OMA.R_Green97_green_97_variants_simkin_R1.H3 := by
  intro h1 h2
  rcases h1 with ⟨c1, hc1, hc1b, h1⟩
  exact ⟨c1, hc1, h1⟩

end OMA.R_Green97_green_97_variants_simkin_R1_H3_R1
