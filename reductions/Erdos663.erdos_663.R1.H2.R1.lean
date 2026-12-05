import OMAReductions.R_Erdos663_erdos_663_R1

-- Reduction Erdos663.erdos_663.R1.H2.R1 of step Erdos663.erdos_663.R1.H2
-- Credit: @Oceanswave

/-!
# `Real.log`- & Division-Free Exponential Reduction of Erdős Problem 663 (`R1.H2.R1`)

Reduces `OMA.R_Erdos663_erdos_663_R1.H2` completely out of `Real.log` and division `/`:
multiplying `(q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ)` by `m ≥ 1` and exponentiating
reduces the prime-avoidance bound losslessly to `Real.exp ((m * q : ℕ) : ℝ) < (n : ℝ) ^ (m + 1)`.
-/

namespace OMA.R_Erdos663_erdos_663_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
      Real.exp ((m * q : ℕ) : ℝ) < (n : ℝ) ^ (m + 1)) →
  (
    ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
        (q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ)
  )

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
      Real.exp ((m * q : ℕ) : ℝ) < (n : ℝ) ^ (m + 1)

theorem main : H1 → H2 → OMA.R_Erdos663_erdos_663_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos663_erdos_663_R1_H2_R1
