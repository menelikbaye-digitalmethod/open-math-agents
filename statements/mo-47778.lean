import Mathlib

/-!
# Solving Functional Equation

Source: https://mathoverflow.net/questions/47778
Credit: @jaredwilder

READING CHOICES:
- The given C¹ map f has domain ℝ × ℝ and codomain ℝ.
- Ψ and u are C¹ maps ℝ → ℝ, and w is C¹ on ℝ × ℝ.
- The identity is universally quantified over x and y in ℝ.
- The derivative requirements are nonnegative, not strictly positive.
- The second derivative condition means partial derivative of w in its second coordinate.
- The author does not require u or Ψ to be nonconstant, or u to be strictly increasing.
- We use nonzero u throughout so the quotient in the displayed equation is ordinary division.
- An explicit witness answers the existence question as stated.
-/

namespace OMA.S_mo_47778

theorem main :
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f →
      ∃ (Ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (u : ℝ → ℝ),
        ContDiff ℝ 1 Ψ ∧
        ContDiff ℝ 1 w ∧
        ContDiff ℝ 1 u ∧
        (∀ x y : ℝ, u (f (x,y)) = u x * Ψ (w (x,y) / u x)) ∧
        (∀ x : ℝ, 0 ≤ deriv u x) ∧
        (∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x,z)) y) := by
  sorry

end OMA.S_mo_47778
