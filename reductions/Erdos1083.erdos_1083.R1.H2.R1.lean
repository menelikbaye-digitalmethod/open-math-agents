import OMAReductions.R_Erdos1083_erdos_1083_R1

-- Reduction Erdos1083.erdos_1083.R1.H2.R1 of step Erdos1083.erdos_1083.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Higher-Dimensional Distinct Distances (`d ≥ 4`)

Reduces `OMA.R_Erdos1083_erdos_1083_R1.H2` (`n ^ (2 / d - ε) ≤ minimalDistinctDistances (ℝ^d) n`
for all `d ≥ 4` and `ε > 0`) completely out of `ℝ`, `ε > 0`, `Real.rpow`, `/`, and `∀ᶠ`:
it suffices that for every `d ≥ 4` and integer `m ≥ d`, eventually
`n ^ (2 * m - d) ≤ (minimalDistinctDistances (ℝ^d) n) ^ (m * d)`.
-/

namespace OMA.R_Erdos1083_erdos_1083_R1_H2_R1

open Filter Asymptotics
open scoped EuclideanGeometry

def H1 : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ m : ℕ, d ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ^ (2 * m - d) ≤ (minimalDistinctDistances (ℝ^d) n) ^ (m * d)) →
  (
    ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ)
  )

def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ m : ℕ, d ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ^ (2 * m - d) ≤ (minimalDistinctDistances (ℝ^d) n) ^ (m * d)

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1083_erdos_1083_R1_H2_R1
