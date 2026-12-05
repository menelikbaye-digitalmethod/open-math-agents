import FormalConjectures.ErdosProblems.«14»

open Asymptotics Filter

open scoped Classical

namespace OMA.R_Erdos14_erdos_14_parts_i_R1

/-- Proving unconditionally that every `A : Set ℕ` omits at least one element of `{1, 2, 3, 4, 5, 6}`
from `allUniqueSums A` (resolving all `ε ≥ 1 / 2`) and clearing fractional exponents
`1 / 2 - 1 / m = (m - 2) / (2 * m)` for `m ≥ 3` eliminates `nonUniqueSumCount`, `allUniqueSums`,
`almostSquareRoot`, `≫`, `rpow`, and `ℝ`, reducing Erdős Problem 14(i) to pure-`ℕ` power bounds. -/
def H1 : Prop :=
  (∀ (A : Set ℕ) (m : ℕ), 3 ≤ m → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
      N ^ (m - 2) ≤ (C * ((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card) ^ (2 * m)) →
  ∀ A, ∀ ε > 0, Erdos14.nonUniqueSumCount A ≫ Erdos14.almostSquareRoot ε

/-- For every `A : Set ℕ` and every `m ≥ 3`, there exist `C ≥ 1` and `N₀` such that for all
`N ≥ N₀`, the count `U` of integers in `[1, N]` lacking a unique representation as a sum of
two elements of `A` satisfies `N ^ (m - 2) ≤ (C * U) ^ (2 * m)`. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (m : ℕ), 3 ≤ m → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
    N ^ (m - 2) ≤ (C * ((Finset.Icc 1 N).filter (fun n =>
      ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
        ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card) ^ (2 * m)

theorem main : H1 → H2 → type_of% @Erdos14.erdos_14.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos14_erdos_14_parts_i_R1
