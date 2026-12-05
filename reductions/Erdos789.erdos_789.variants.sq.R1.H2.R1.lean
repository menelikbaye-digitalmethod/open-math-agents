import OMAReductions.R_Erdos789_erdos_789_variants_sq_R1

-- Reduction Erdos789.erdos_789.variants.sq.R1.H2.R1 of step Erdos789.erdos_789.variants.sq.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Quadratic Reduction of Erdős Problem 789 (`R1.H2.R1`)

Reduces `OMA.R_Erdos789_erdos_789_variants_sq_R1.H2` (`Real.sqrt n =O[atTop] subsetSumThreshold n`)
completely out of `Real.sqrt`, `ℝ`, `=O[atTop]`, and `Filter.atTop` into the pure-`ℕ` quadratic
bound `n ≤ C * (Erdos789.subsetSumThreshold n) ^ 2` for all sufficiently large `n`.
-/

namespace OMA.R_Erdos789_erdos_789_variants_sq_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  (∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → n ≤ C * (Erdos789.subsetSumThreshold n) ^ 2) →
  (
    (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[atTop] fun n : ℕ ↦ (Erdos789.subsetSumThreshold n : ℝ)
  )

def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → n ≤ C * (Erdos789.subsetSumThreshold n) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos789_erdos_789_variants_sq_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos789_erdos_789_variants_sq_R1_H2_R1
