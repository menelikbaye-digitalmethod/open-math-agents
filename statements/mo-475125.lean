import Mathlib

/-!
# A sphere integral for the nuclear norm under arbitrary Gaussian covariance

Source: https://mathoverflow.net/questions/475125

With the four entries in row-major order, the nuclear norm is the maximum of
two planar Euclidean norms. Its expectation under any centered Gaussian
covariance is a sphere integral evaluated after applying the covariance's
positive square root to each direction. The exact radial multiplier is
three quarters of the square root of twice pi. An operator-norm bound
quantifies the dependence on the covariance square root.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace OMA.S_mo_475125

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)

abbrev Sphere := Metric.sphere (0 : E) 1

def sphereMeasure : Measure Sphere := (volume : Measure E).toSphere

def nuclear (x : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 2 * |x 0 * x 3 - x 1 * x 2|)

def planar₁ (x : E) : ℝ := Real.sqrt ((x 0 + x 3) ^ 2 + (x 1 - x 2) ^ 2)

def planar₂ (x : E) : ℝ := Real.sqrt ((x 0 - x 3) ^ 2 + (x 1 + x 2) ^ 2)

def rootMap (S : Matrix (Fin 4) (Fin 4) ℝ) : E →L[ℝ] E :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

def sphereMean (T : E →L[ℝ] E) : ℝ :=
  (∫ u : Sphere, nuclear (T u) ∂sphereMeasure) / sphereMeasure.real Set.univ

theorem main :
    (∀ x : E, nuclear x = max (planar₁ x) (planar₂ x)) ∧
    (∀ (S : Matrix (Fin 4) (Fin 4) ℝ), S.PosSemidef →
      (∫ x, nuclear x ∂(multivariateGaussian (0 : E) S)) =
        (3 * Real.sqrt (2 * Real.pi) / 4) * sphereMean (rootMap S)) ∧
    (∀ (S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ), S₁.PosSemidef → S₂.PosSemidef →
      |(∫ x, nuclear x ∂(multivariateGaussian (0 : E) S₁)) -
        (∫ x, nuclear x ∂(multivariateGaussian (0 : E) S₂))| ≤
          (3 * Real.sqrt Real.pi / 2) * ‖rootMap S₁ - rootMap S₂‖) := by
  sorry

end
end OMA.S_mo_475125
