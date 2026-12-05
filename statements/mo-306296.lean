import Mathlib

open ProbabilityTheory

namespace OMA.S_mo_306296

/-- The preimage of a spherical cap of chordal radius `b` under radial projection. -/
private def radialCap {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b}

/-- MathOverflow 306296. For a centered Gaussian with positive diagonal
covariance, a spherical cap centered at the first coordinate direction is
maximal when that coordinate has the largest variance. -/
theorem main :
    ∀ (n : ℕ) (d : Fin (n + 1) → ℝ), Antitone d → (∀ i, 0 < d i) →
      ∀ (q : EuclideanSpace ℝ (Fin (n + 1))), ‖q‖ = 1 →
      ∀ b : ℝ, 0 < b → b < Real.sqrt 2 →
        ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal d) (radialCap q b) ≤
          ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal d)
            (radialCap (EuclideanSpace.single 0 1) b) := by
  sorry

end OMA.S_mo_306296
