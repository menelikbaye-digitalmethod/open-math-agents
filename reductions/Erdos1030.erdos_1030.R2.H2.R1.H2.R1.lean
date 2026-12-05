import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1

-- Reduction Erdos1030.erdos_1030.R2.H2.R1.H2.R1 of step Erdos1030.erdos_1030.R2.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Formulation of Diagonal Ramsey Ratio Almost-Nonincreasing

Reduces `OMA.R_Erdos1030_erdos_1030_R2_H2_R1.H2` (the one-sided Fekete almost-nonincreasing
inequality `R(m + 1, m + 1) / R(m, m) ≤ R(k + 1, k + 1) / R(k, k) + δ`) completely out of `ℝ` and
division: using Erdős's 1947 lower bound `2 ^ ((k - 2) / 2) < R(k, k)` for `k ≥ 3`, it suffices
that for every integer precision `q ≥ 1`, eventually for `k ≤ m`,
`q * (R(m + 1, m + 1) * R(k, k)) ≤ q * (R(k + 1, k + 1) * R(m, m)) + R(m, m) * R(k, k)`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1

open Filter SimpleGraph
open scoped Topology

def H1 : Prop :=
  (∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) (m + 1) * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) (k + 1) * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k) →
  (
    ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
      (SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + δ
  )

def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) (m + 1) * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) (k + 1) * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1
