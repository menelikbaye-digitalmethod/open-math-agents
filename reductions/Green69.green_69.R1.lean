import FormalConjectures.GreensOpenProblems.«69»

/-!
Credit: @LordMike

Green's problem 69: with at most k points of A on a line and at least δ n ^ 2 pairs whose line
has a third point of A, some cubic curve contains at least c n points of A. Split on k. For
k ≤ 2 no line has three points of A, so no pair has a third point on its line; the hypothesis
δ n ^ 2 ≤ 0 forces A to be empty, and the empty set lies on a cubic. The remaining case k ≥ 3 is
the open problem. This split only removes the degenerate values of k.
-/

namespace OMA.R_Green69_green_69_R1

open scoped Finset
open Green69

/-- The degenerate case k ≤ 2. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (#A : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * #A ≤ #S ∧ OnCubic S

/-- The open case k ≥ 3. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (#A : ℝ) ^ 2 ≤ numPairsWithThird A → ∃ S ⊆ A, c * #A ≤ #S ∧ OnCubic S

theorem main : H1 → H2 → type_of% @Green69.green_69 := by
  intro h1 h2 k
  by_cases hk : k ≤ 2
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_Green69_green_69_R1
