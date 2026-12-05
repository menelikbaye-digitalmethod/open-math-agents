import FormalConjectures.ErdosProblems.«14»

open Asymptotics Filter
open scoped Classical

namespace OMA.R_Erdos14_erdos_14_parts_ii_R1

/-- Squaring `nonUniqueSumCount A N ≤ (1 / m) * Real.sqrt N` and unpacking `allUniqueSums A`
eliminates `IsLittleO`, `nonUniqueSumCount`, `allUniqueSums`, `squareRoot`, `Real.sqrt`, and
`ℝ`, reducing Erdős Problem 14(ii) to a pure-`ℕ` quadratic decay condition. -/
def H1 : Prop :=
  (∃ A : Set ℕ, ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m ^ 2 * ((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card ^ 2 ≤ N) →
  ∃ (A : Set ℕ), IsLittleO atTop (Erdos14.nonUniqueSumCount A) Erdos14.squareRoot

/-- There exists `A : Set ℕ` such that for every `m ≥ 1`, for all sufficiently large `N`,
`m ^ 2 * U(N) ^ 2 ≤ N`, where `U(N)` counts integers in `[1, N]` without a unique
representation as a sum of two elements of `A`. -/
def H2 : Prop :=
  ∃ A : Set ℕ, ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    m ^ 2 * ((Finset.Icc 1 N).filter (fun n =>
      ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
        ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card ^ 2 ≤ N

theorem main : H1 → H2 → type_of% @Erdos14.erdos_14.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos14_erdos_14_parts_ii_R1
