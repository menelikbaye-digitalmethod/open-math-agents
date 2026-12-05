import Mathlib

/-!
# Continuous linear recurrent relations

Source: https://mathoverflow.net/questions/232493
Credit: @yhay81

The question asks when a continuous `f : ℝ → ℝ` satisfying a linear relation between its
iterates `f_n(x) + a_{n-1} f_{n-1}(x) + ... + a_0 x = 0` must be linear. In a comment Fedor
Petrov gives an instance where this holds: the equation `f(f(x)) = f(x) + 2x` (characteristic
polynomial `t^2 - t - 2 = (t - 2)(t + 1)`, roots of opposite signs) forces `f(x) = -x` for all
`x` or `f(x) = 2x` for all `x`. This file states that claim.
-/

namespace OMA.S_mo_232493

theorem main :
    ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (f x) = f x + 2 * x) →
      (∀ x, f x = -x) ∨ (∀ x, f x = 2 * x) := by
  sorry

end OMA.S_mo_232493
