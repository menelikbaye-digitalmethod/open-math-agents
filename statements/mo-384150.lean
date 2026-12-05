import Mathlib

/-!
The question asks for a Taylor theorem for functions on embedded manifolds. This file states the
classical one-variable Taylor theorem with Lagrange remainder it generalizes: for f : ℝ → ℝ that is
Cⁿ on [x₀, x] with an (n + 1)-st derivative inside, f(x) - Tₙ(x) = f⁽ⁿ⁺¹⁾(ξ)(x - x₀)ⁿ⁺¹/(n + 1)!
for some ξ strictly between x₀ and x.

Source: https://mathoverflow.net/questions/384150
-/

namespace OMA.S_mo_384150

/-- Taylor's theorem with the Lagrange form of the remainder. -/
theorem main : ∀ (f : ℝ → ℝ) (x x₀ : ℝ) (n : ℕ), x₀ ≠ x → ContDiffOn ℝ n f (Set.uIcc x₀ x) →
    DifferentiableOn ℝ (iteratedDerivWithin n f (Set.uIcc x₀ x)) (Set.uIoo x₀ x) →
    ∃ x' ∈ Set.uIoo x₀ x, f x - taylorWithinEval f n (Set.uIcc x₀ x) x₀ x =
      iteratedDerivWithin (n + 1) f (Set.uIcc x₀ x) x' * (x - x₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  sorry

end OMA.S_mo_384150
