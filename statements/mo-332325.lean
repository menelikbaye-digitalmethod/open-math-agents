import Mathlib

/-! Source: https://mathoverflow.net/questions/332325 -/

namespace OMA.S_mo_332325

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The maximum of a nonempty finite collection of Gaussian coordinates. -/
noncomputable def coordinateMax {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => x i)

/-- The variance of the maximum coordinate of a multivariate Gaussian is at most the trace of its covariance matrix, for any mean and positive semidefinite covariance. -/
theorem main : ∀ (d : ℕ) (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
  S.PosSemidef → variance (coordinateMax (d := d)) (multivariateGaussian μ S) ≤ Matrix.trace S := by sorry

end OMA.S_mo_332325
