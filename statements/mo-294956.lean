import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_294956

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def radialField {n : ℕ} (h : ℝ → ℝ) (x : Space n) : Space n :=
  h ‖x‖ • x

/-- MathOverflow 294956. A 1-Lipschitz function with gradient close to a
radial field in Gaussian L² is close to a radial function in Gaussian L².
The Gaussian is centered and its covariance is bounded above by the identity. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (μ : Measure (Space n)), IsGaussian μ →
        (∫ x : Space n, x ∂μ) = 0 →
        (∀ u : Space n, covarianceBilin μ u u ≤ ‖u‖ ^ 2) →
        ∀ (f : Space n → ℝ) (h : ℝ → ℝ) (ε : ℝ),
          0 ≤ ε → LipschitzWith 1 f →
          (∀ᵐ x ∂μ, DifferentiableAt ℝ f x) → AEMeasurable (radialField h) μ →
          eLpNorm (fun x => gradient f x - radialField h x) 2 μ ≤ ENNReal.ofReal ε →
          ∃ q : ℝ → ℝ, AEMeasurable (fun x : Space n => q ‖x‖) μ ∧
            eLpNorm (fun x => f x - q ‖x‖) 2 μ ≤ ENNReal.ofReal (C * ε) := by
  sorry

end OMA.S_mo_294956
