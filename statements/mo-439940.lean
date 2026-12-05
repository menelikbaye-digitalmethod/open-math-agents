import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# What are Stein's bounds for multivariate distributions?

Source: https://mathoverflow.net/questions/439940

This gives a total variation version of the requested Stein bound in every dimension.
The law of the integrable vector is an arbitrary probability measure with finite first
moment on `Fin d → ℝ`. The reference law is the product of the standard normal laws,
which has mean zero and identity covariance. Total variation is normalized as the
supremum over Borel sets of the absolute difference of their probabilities.

The first-order Stein operator is the divergence of a vector field minus its scalar
product with the argument. The test class has measurable components and measurable
diagonal partial derivatives, with a classical derivative along each coordinate line.
The bounds are componentwise: `√(π / 2)` for the field and `2` for the diagonal
partials. Only the diagonal partials occur in the operator.
-/

open MeasureTheory

namespace OMA.S_mo_439940

/-- The standard normal law on the line, given by its Lebesgue density. -/
noncomputable def normal1 : Measure ℝ :=
  volume.withDensity (fun x ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)))

/-- The mean-zero Gaussian law with identity covariance in dimension `d`. -/
noncomputable def standardNormal (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ ↦ normal1)

/-- Total variation with the supremum-over-events normalization. -/
noncomputable def tvDistance {d : ℕ} (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  ⨆ s : {s : Set (Fin d → ℝ) // MeasurableSet s}, |μ.real s.1 - ν.real s.1|

/-- Bounded vector fields with bounded classical diagonal partial derivatives. -/
structure SteinTest (d : ℕ) where
  field : (Fin d → ℝ) → Fin d → ℝ
  diagonal : (Fin d → ℝ) → Fin d → ℝ
  measurable_field : Measurable field
  measurable_diagonal : Measurable diagonal
  hasDerivAt_coordinate : ∀ x i,
    HasDerivAt (fun t : ℝ ↦ field (Function.update x i t) i) (diagonal x i) (x i)
  field_bound : ∀ x i, |field x i| ≤ Real.sqrt (Real.pi / 2)
  diagonal_bound : ∀ x i, |diagonal x i| ≤ 2

/-- The Gaussian Stein operator `div f - x · f`. -/
noncomputable def steinOperator {d : ℕ} (f : SteinTest d) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (f.diagonal x i - x i * f.field x i)

theorem main :
    ∀ (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      Integrable (fun x : (Fin d → ℝ) ↦ ‖x‖) μ →
      tvDistance μ (standardNormal d) ≤
        ⨆ f : SteinTest d, |∫ x, steinOperator f x ∂μ| := by
  sorry

end OMA.S_mo_439940
