import Mathlib

/-!
# Does Gaussian smoothing preserve a negative log-Hessian lower bound?

https://mathoverflow.net/questions/422484

The question conjectures that a lower bound on the Hessian of the negative
logarithm of a positive density can only improve under Gaussian smoothing,
even when the density is not log-concave. The negative Hessian and its
symmetric lower bound are compared on every direction. Convolution of the
probability measures specifies the smoothed density.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace OMA.S_mo_422484

noncomputable def density {E : Type} [MeasurableSpace E]
    (m : Measure E) (p : E → ℝ) : Measure E :=
  m.withDensity (fun x => ENNReal.ofReal (p x))

noncomputable def curvature {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (x u : E) : ℝ :=
  -iteratedFDeriv ℝ 2 (fun y => Real.log (p y)) x (fun _ => u)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (m γ : Measure E) (p q : E → ℝ)
      (L : E →L[ℝ] E →L[ℝ] ℝ),
      m.IsAddHaarMeasure → IsGaussian γ → (∫ x, x ∂γ) = 0 →
      (∀ u ≠ 0, 0 < covarianceBilin γ u u) →
      (∀ u v, L u v = L v u) → (∃ u, L u u < 0) →
      ContDiff ℝ 2 p → (∀ x, 0 < p x) → IsProbabilityMeasure (density m p) →
      (∃ x u, curvature p x u < 0) →
      (∀ x u, L u u ≤ curvature p x u) →
      ContDiff ℝ 2 q → (∀ x, 0 < q x) →
      density m q = density m p ∗ γ →
      ∀ x u, L u u ≤ curvature q x u := by
  sorry

end OMA.S_mo_422484
