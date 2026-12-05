import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1

-- Reduction Erdos1030.erdos_1030.R1.H1.R1.H2.R1 of step Erdos1030.erdos_1030.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Formulation of Off-Diagonal Ramsey Ratio Almost-Nonincreasing

Reduces `OMA.R_Erdos1030_erdos_1030_R1_H1_R1.H2` (the one-sided Fekete almost-nonincreasing
inequality `R(m + 1, m) / R(m, m) ≤ R(k + 1, k) / R(k, k) + δ`) completely out of `ℝ` and
division: using `k ≤ R(k, k)` for `k ≥ 1`, it suffices that for every integer precision `q ≥ 1`,
eventually for `k ≤ m`,
`q * (R(m + 1, m) * R(k, k)) ≤ q * (R(k + 1, k) * R(m, m)) + R(m, m) * R(k, k)`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  (∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k) →
  (
    ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
      (SimpleGraph.classicalRamsey (m + 1) m : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + δ
  )

def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1
