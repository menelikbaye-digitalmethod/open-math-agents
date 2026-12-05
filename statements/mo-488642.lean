import Mathlib
/-! # Bott's Iteration Theorem for a Geodesic on an Ellipsoid
https://mathoverflow.net/questions/488642

For the equator's given index form, the normal Jacobi equation is
100 f'' + f = 0. A twisted Jacobi field with a tenth-root multiplier
witnesses the failure of the proposed vanishing hypothesis.
-/
namespace OMA.S_mo_488642

theorem main : ∃ (z : ℂ) (f v : ℝ → ℂ), z ^ 10 = 1 ∧ z ^ 2 ≠ 1 ∧ f 0 ≠ 0 ∧
  (∀ t, HasDerivAt f (v t) t ∧ HasDerivAt v (-f t / 100) t) ∧
  (∀ t, f (t + 2 * Real.pi) = z * f t ∧ v (t + 2 * Real.pi) = z * v t) := by sorry
end OMA.S_mo_488642
