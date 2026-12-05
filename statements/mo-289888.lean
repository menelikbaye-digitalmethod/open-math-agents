import Mathlib

/-!
The question asks for distance measures, such as the Kullback-Leibler divergence, that keep a form
of Pythagoras' theorem while breaking the triangle inequality. This file states the Euclidean
theorem they imitate: if x and y are orthogonal in ℝⁿ then ‖x + y‖² = ‖x‖² + ‖y‖².

Source: https://mathoverflow.net/questions/289888
-/

namespace OMA.S_mo_289888

/-- Pythagoras' theorem in ℝⁿ. -/
theorem main : ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)), inner ℝ x y = 0 →
    ‖x + y‖ * ‖x + y‖ = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ := by
  sorry

end OMA.S_mo_289888
