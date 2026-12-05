import Mathlib

/-!
The question asks for characterizations of C² convex functions. This file states the classical
second-derivative test: a twice differentiable f : ℝ → ℝ with f'' ≥ 0 everywhere is convex.

Source: https://mathoverflow.net/questions/434486
-/

namespace OMA.S_mo_434486

/-- A function with nonnegative second derivative is convex. -/
theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    (∀ x, 0 ≤ deriv^[2] f x) → ConvexOn ℝ Set.univ f := by
  sorry

end OMA.S_mo_434486
