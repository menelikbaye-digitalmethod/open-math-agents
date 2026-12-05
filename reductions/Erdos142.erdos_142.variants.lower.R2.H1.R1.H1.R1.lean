import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

-- Reduction of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H1.
-- Credit: @zangetsu787
--
-- The summability of the 3-term extremal densities is split into a pointwise
-- comparison against a fixed p-series and the summability of that p-series.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1

open Erdos142

/-- Pointwise domination of the block densities by a p-series. -/
def H1 : Prop :=
  ∀ j : ℕ, (r 3 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2

/-- The comparison p-series converges. -/
def H2 : Prop := Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.H1 := by
  intro h1 h2
  exact Summable.of_nonneg_of_le (fun j => by positivity) h1 h2

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1
