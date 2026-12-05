import Mathlib

/-!
# Closely related definitions with and without approximation built-in

Source: https://mathoverflow.net/questions/450807

A monotone additive function on the reals is recovered from its rational
values, in fact from its value at 1 alone. For unrestricted additive
functions, even knowing every rational value need not determine the value
at the square root of 2.
-/

namespace OMA.S_mo_450807

theorem main :
    (∀ f : ℝ →ₗ[ℚ] ℝ, Monotone f → ∀ x : ℝ, f x = x * f 1) ∧
    (∃ f g : ℝ →ₗ[ℚ] ℝ, (∀ q : ℚ, f (q : ℝ) = g (q : ℝ)) ∧
      f (Real.sqrt 2) ≠ g (Real.sqrt 2)) := by
  sorry

end OMA.S_mo_450807
