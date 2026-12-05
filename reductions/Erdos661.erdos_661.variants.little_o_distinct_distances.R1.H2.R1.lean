import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1

-- Reduction Erdos661.erdos_661.variants.little_o_distinct_distances.R1.H2.R1 of step Erdos661.erdos_661.variants.little_o_distinct_distances.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Quadratic Binary-Log Reduction of Planar Distinct Distances (`Erdos661` / Problem 89)

Reduces `OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1.H2` (the planar
distinct-distances conjecture `c * (n / √(log n)) ≤ minimalDistinctDistances (ℝ²) (2 * n)`)
completely out of `ℝ`, `c > 0`, `Real.log`, `Real.sqrt`, `/`, and `∀ᶠ`: it suffices that
there exist `C ≥ 1` and `N₀` such that for all `n ≥ N₀`,
`n ^ 2 ≤ C * Nat.log 2 n * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)) ^ 2`.
-/

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
    n ^ 2 ≤ C * Nat.log 2 n * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)) ^ 2) →
  (
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ) / (n : ℝ).log.sqrt) ≤
        (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ)
  )

def H2 : Prop :=
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
    n ^ 2 ≤ C * Nat.log 2 n * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n)) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1
