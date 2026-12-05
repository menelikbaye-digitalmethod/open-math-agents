import Mathlib

/-!
# Smooth iterative square roots of affine maps

As a sufficient condition in the question, every real affine map
x ↦ ax + b with a ≥ 0 has an affine (hence continuously differentiable)
iterative square root f, satisfying f(f(x)) = ax + b for every real x.

Source: https://mathoverflow.net/questions/343020
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_343020

theorem main : ∀ a b : ℝ, 0 ≤ a → ∃ f : ℝ → ℝ,
    ContDiff ℝ 1 f ∧ ∀ x, f (f x) = a * x + b := by sorry

end OMA.S_mo_343020