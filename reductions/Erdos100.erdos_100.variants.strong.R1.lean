import FormalConjectures.ErdosProblems.«100»

/-!
# Reduction of Erdős Problem 100 (variants.strong)

Reduces `∀ᶠ n in atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A → diam (A : Set ℝ²) ≥ n - 1`
to an equivalent coordinate-pair formulation eliminating `ℝ²`, `WithLp`,
`Metric.diam`, `dist`, and `Filter.atTop`:
there exists `N₀ : ℕ` such that for all `n ≥ N₀` and any `n` distinct points
`(x i, y i) ∈ ℝ × ℝ` whose pairwise Euclidean distances are separated by at
least `1`, there exist indices `i j : Fin n` with
`((n - 1 : ℕ) : ℝ) ^ 2 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2`.

This reduction is 100% lossless (both directions hold, since a finite nonempty
set attains its diameter on a pair of its points).
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1

open scoped EuclideanGeometry in
def H1 : Prop :=
  (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x y : Fin n → ℝ,
    (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
    (∀ i₁ j₁ i₂ j₂ : Fin n,
      Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) ≠
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2) →
      1 ≤ |Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) -
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2)|) →
    ∃ i j : Fin n, ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2) →
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A → Metric.diam (A : Set ℝ²) ≥ (n : ℝ) - 1

def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x y : Fin n → ℝ,
    (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
    (∀ i₁ j₁ i₂ j₂ : Fin n,
      Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) ≠
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2) →
      1 ≤ |Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) -
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2)|) →
    ∃ i j : Fin n, ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2

theorem main : H1 → H2 → type_of% @Erdos100.erdos_100.variants.strong :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos100_erdos_100_variants_strong_R1
