import Mathlib

/-!
# Transcendence of sums of reciprocals of factorials

Source: https://mathoverflow.net/questions/419523
Credit: @max-otc

The question asks whether there is an infinite set A of natural numbers such that
the sum of 1/n! over n in A is an algebraic real number.
Conventions: ℕ includes 0 (so 0! = 1 may be a term); the sum is a real tsum over the subtype A
(it always converges). Algebraic means algebraic over ℚ.
The claim is stated as asked (existence), with no stated expectation in the source.
-/

namespace OMA.S_mo_419523

/-- The sum of 1/n! over n in A, as a real number. -/
noncomputable def x (A : Set ℕ) : ℝ := ∑' n : A, (1 : ℝ) / ((n : ℕ).factorial : ℝ)

theorem main : ∃ A : Set ℕ, A.Infinite ∧ IsAlgebraic ℚ (x A) := by
  sorry

end OMA.S_mo_419523
