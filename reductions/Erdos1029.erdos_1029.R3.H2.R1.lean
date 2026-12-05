import OMAReductions.R_Erdos1029_erdos_1029_R3

-- Reduction Erdos1029.erdos_1029.R3.H2.R1 of step Erdos1029.erdos_1029.R3.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Fourth-Power & `Real.sqrt`-Free Reduction of Erdős Problem 1029 (`R3.H2.R1`)

Reduces `OMA.R_Erdos1029_erdos_1029_R3.H2` completely out of `Real.sqrt`, `ℝ`, and
`Filter.atTop`: raising both nonnegative sides of
`√√2 * R(k + 1, k) ≤ R(k + 1, k + 1)` to the fourth power reduces the second off-diagonal
Ramsey half-step losslessly to the pure-`ℕ` inequality
`2 * R(k + 1, k) ^ 4 ≤ R(k + 1, k + 1) ^ 4` for all `k ≥ K`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R3_H2_R1

open Filter

def H1 : Prop :=
  (∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    2 * (SimpleGraph.classicalRamsey (k + 1) k) ^ 4 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1)) ^ 4) →
  (
    ∀ᶠ k : ℕ in atTop,
      Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ≤
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ)
  )

def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    2 * (SimpleGraph.classicalRamsey (k + 1) k) ^ 4 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1)) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R3.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1029_erdos_1029_R3_H2_R1
