import Mathlib

/-!
# MathOverflow 228095: Logarithmic bound for Diophantine equation

Source: https://mathoverflow.net/questions/228095
Credit: @YevhenDiachenko0

Let `a₁ ≥ a₂ ≥ a₃` be positive integers and let `N(a₁, a₂, a₃)` be the number of triples of
positive integers `(x₁, x₂, x₃)` with `a₁/x₁ + a₂/x₂ + a₃/x₃ = 1`.  The question asks to show
`N(a₁, a₂, a₃) ≤ 6 a₁ a₂ (3 + ln (2 a₁))`.

Conventions: the `aᵢ` and `xᵢ` are natural numbers with explicit positivity hypotheses, the
equation is an equality of real numbers, `ln` is `Real.log`.  `N` is `Set.ncard` of the solution
set; since `Set.ncard` of an infinite set is `0`, the statement also asserts that the solution set
is finite, so that `N` really is the number of solutions.
-/

namespace OMA.S_mo_228095

/-- The set of positive integer solutions `(x₁, x₂, x₃)` of `a₁/x₁ + a₂/x₂ + a₃/x₃ = 1`
(the equation is read in the real numbers). -/
def solutions (a₁ a₂ a₃ : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
    (a₁ : ℝ) / x.1 + (a₂ : ℝ) / x.2.1 + (a₃ : ℝ) / x.2.2 = 1}

theorem main : ∀ a₁ a₂ a₃ : ℕ, 0 < a₃ → a₃ ≤ a₂ → a₂ ≤ a₁ →
    (solutions a₁ a₂ a₃).Finite ∧
    ((solutions a₁ a₂ a₃).ncard : ℝ) ≤ 6 * a₁ * a₂ * (3 + Real.log (2 * a₁)) := by
  sorry

end OMA.S_mo_228095
