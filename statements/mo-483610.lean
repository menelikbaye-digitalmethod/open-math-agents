import Mathlib

/-!
# When is a first-order proportional delay differential equation equivalent to a higher-order ordinary differential equation?

Source: https://mathoverflow.net/questions/483610
Credit: @bry789123-star

The post states, as easily checked, that the proportional delay differential equation
`x f'(x) + 2x f'(x/2) + C + 4 f(x/2) - 5 f(x) = 0` with initial condition `f(0) = C` has the
solutions `f(x) = c₃ x³ + c₂ x² + c₁ x + C` for arbitrary `c₁, c₂, c₃`. Stated here: every such
cubic satisfies the initial condition and the equation at every real `x`.
The post's wider question (when such a delay equation is equivalent to a higher-order ODE)
is not what is stated.
-/

namespace OMA.S_mo_483610

theorem main : ∀ C c₁ c₂ c₃ : ℝ, ∀ f : ℝ → ℝ,
    (∀ x : ℝ, f x = c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + C) →
    f 0 = C ∧
      ∀ x : ℝ, x * deriv f x + 2 * x * deriv f (x / 2) + C + 4 * f (x / 2) - 5 * f x = 0 := by
  sorry

end OMA.S_mo_483610
