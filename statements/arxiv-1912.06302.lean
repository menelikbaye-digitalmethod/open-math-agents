import Mathlib

/-!
# A rainbow path of three edges in a three-colored complete graph

Source: https://arxiv.org/abs/1912.06302, Proposition 3.2 of
*Colored unavoidable patterns and balanceable graphs*,
by Matt Bowen, Adriana Hansberg, Amanda Montejano, and Alp Müyesser.

If each of the three edge colors occurs in a complete graph on at least five
vertices, there is a path of three edges using each color exactly once.
The diagonal of the symmetric color function does not enter the statement.
-/

namespace OMA.S_arxiv_1912_06302

theorem main : ∀ (n : ℕ), 5 ≤ n → ∀ color : Fin n → Fin n → Fin 3,
    (∀ u v, color u v = color v u) →
    (∀ c, ∃ u v, u ≠ v ∧ color u v = c) →
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      color a b ≠ color b c ∧ color a b ≠ color c d ∧ color b c ≠ color c d := by
  sorry

end OMA.S_arxiv_1912_06302
