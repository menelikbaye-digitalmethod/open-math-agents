import Mathlib

/-!
# Uniform ellipticity of the weighted p-Laplacian

Source: https://mathoverflow.net/questions/344423
Credit: @harryxo

For real exponents p ≥ 2 and γ > -1, the question asks when the operator
obtained by multiplying the p-Laplacian by the gradient norm to the power γ
is uniformly elliptic. The answer is γ = 2 - p.

Formalization notes:
* The coefficient matrix in the given non-divergence formula is multiplied by
  the norm of the gradient to the power p - 2 + γ. The p - 2 term comes from
  the p-Laplacian itself.
* The coefficient formula uses a normalized gradient and is evaluated at
  nonzero gradients. The ellipticity constants are uniform over all such
  gradients, including ones with arbitrarily small or large positive norm.
* Uniform ellipticity of an operator linear in the Hessian is expressed by
  bounding the coefficient quadratic form above and below by positive
  multiples of the squared Euclidean norm. Equivalently, one tests the
  increment of the operator on positive rank-one Hessian increments.
-/

namespace OMA.S_mo_344423

/-- The weighted coefficient matrix evaluated on the rank-one increment from z. -/
noncomputable def weightedForm {n : ℕ} (p γ : ℝ) (y z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y‖ ^ (p - 2 + γ) * (‖z‖ ^ 2 + (p - 2) * (inner ℝ y z / ‖y‖) ^ 2)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (p γ : ℝ), 2 ≤ p → -1 < γ →
    ((∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → ∀ z : EuclideanSpace ℝ (Fin n),
        lower * ‖z‖ ^ 2 ≤ weightedForm p γ y z ∧ weightedForm p γ y z ≤ upper * ‖z‖ ^ 2) ↔
      γ = 2 - p) := by
  sorry

end OMA.S_mo_344423
