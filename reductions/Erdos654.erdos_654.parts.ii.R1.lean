import FormalConjectures.ErdosProblems.«654»

-- Reduction Erdos654.erdos_654.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos654_erdos_654_parts_ii_R1

open Filter Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  (
  ∃ d N : ℕ, 1 ≤ d ∧ ∀ n : ℕ, N ≤ n →
    ∀ x y : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
      (∀ cx cy r2 : ℝ, (Finset.univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3) →
      ∃ i : Fin n,
        (d + 3) * n < 3 * d * ((Finset.univ.erase i).image fun j : Fin n =>
          (x j - x i) ^ 2 + (y j - y i) ^ 2).card
  ) →
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → NoFourConcyclic A →
    ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

def H2 : Prop :=
  ∃ d N : ℕ, 1 ≤ d ∧ ∀ n : ℕ, N ≤ n →
    ∀ x y : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
      (∀ cx cy r2 : ℝ, (Finset.univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3) →
      ∃ i : Fin n,
        (d + 3) * n < 3 * d * ((Finset.univ.erase i).image fun j : Fin n =>
          (x j - x i) ^ 2 + (y j - y i) ^ 2).card

theorem main : H1 → H2 → type_of% @Erdos654.erdos_654.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos654_erdos_654_parts_ii_R1
