import Mathlib

/-! Source: https://mathoverflow.net/questions/98263 -/

open MeasureTheory
open scoped FourierTransform

namespace OMA.S_mo_98263

/-- A certified global Fourier bound from samples on a finite frequency net.
The first moment controls the sampling error, and the integral norm of the
derivative controls the frequencies outside the sampled band. -/
theorem main : ∀ (f : ℝ → ℂ), Integrable f → Differentiable ℝ f →
    Integrable (deriv f) → Integrable (fun x : ℝ => x • f x) →
    ∀ (R δ M : ℝ) (samples : Finset ℝ), 0 < R →
      (∀ y : ℝ, |y| ≤ R → ∃ s ∈ samples, |y - s| ≤ δ) →
      (∀ s ∈ samples, ‖𝓕 f s‖ ≤ M) →
      ∀ y : ℝ, ‖𝓕 f y‖ ≤ max
        (M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ)
        ((∫ x : ℝ, ‖deriv f x‖) / (2 * Real.pi * R)) := by sorry

end OMA.S_mo_98263
