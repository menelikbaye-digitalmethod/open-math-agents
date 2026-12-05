import Mathlib

/-!
The question concerns Roth's theorem on three-term arithmetic progressions and the arguments
behind it. This file states Roth's theorem itself: for every ε > 0 there is N such that for
n ≥ N, every A ⊆ {0, …, n - 1} with at least εn elements contains a three-term progression.

Source: https://mathoverflow.net/questions/484024
-/

namespace OMA.S_mo_484024

/-- Roth's theorem: dense subsets of {0, …, n - 1} contain three-term arithmetic progressions. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.range n →
    ε * n ≤ A.card → ¬ ThreeAPFree (A : Set ℕ) := by
  sorry

end OMA.S_mo_484024
