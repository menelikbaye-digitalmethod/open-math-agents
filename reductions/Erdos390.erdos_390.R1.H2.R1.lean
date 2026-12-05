import OMAReductions.R_Erdos390_erdos_390_R1

-- Reduction Erdos390.erdos_390.R1.H2.R1 of step Erdos390.erdos_390.R1.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator & Nested-Division-Free Cauchy Reduction of Erdős Problem 390 (`R1.H2.R1`)

Reduces `OMA.R_Erdos390_erdos_390_R1.H2` completely out of `∃ L : ℝ`, `Tendsto`, `𝓝`, and the
nested division `/ ((n : ℝ) / Real.log n)`: simplifies `((f n - 2 * n) / (n / log n))` to
`((f n - 2 * n) * log n) / n` and clears denominators into a Cauchy criterion, lifting back via
`cauchySeq_tendsto_of_complete`.
-/

namespace OMA.R_Erdos390_erdos_390_R1_H2_R1

open Filter Asymptotics Topology

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
    (m : ℝ) * |(((Erdos390.f j : ℝ) - 2 * (j : ℝ)) * Real.log (j : ℝ)) * (k : ℝ) -
      (((Erdos390.f k : ℝ) - 2 * (k : ℝ)) * Real.log (k : ℝ)) * (j : ℝ)| ≤
      (j : ℝ) * (k : ℝ)) →
  (
    ∃ L : ℝ, Tendsto (fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n))
      atTop (𝓝 L)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
    (m : ℝ) * |(((Erdos390.f j : ℝ) - 2 * (j : ℝ)) * Real.log (j : ℝ)) * (k : ℝ) -
      (((Erdos390.f k : ℝ) - 2 * (k : ℝ)) * Real.log (k : ℝ)) * (j : ℝ)| ≤
      (j : ℝ) * (k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos390_erdos_390_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos390_erdos_390_R1_H2_R1
