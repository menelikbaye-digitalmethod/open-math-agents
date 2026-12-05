import Mathlib
/-! # Subordination identity and heat operator
https://mathoverflow.net/questions/149393

A positive transfer result for estimates with Hilbert-space input, in the spectral representation of the nonnegative operator. `a` denotes the spectral value of √(-Δ), `T` the synthesis into physical space (or an observation after synthesis), and `E` the target normed space. A Poisson bound on all square-integrable spectral data gives a heat bound at any positive time. -/
namespace OMA.S_mo_149393
open MeasureTheory
theorem main : ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (a : X → ℝ), Measurable a → (∀ x, 0 ≤ a x) →
    ∀ (T : (X → ℂ) → E) (s t C : ℝ), 0 < s → 0 < t → 0 ≤ C →
    (∀ f : X → ℂ, AEStronglyMeasurable f μ → Integrable (fun x => ‖f x‖^2) μ →
      ‖T (fun x => (Real.exp (-s * a x) : ℂ) * f x)‖ ≤ C * Real.sqrt (∫ x, ‖f x‖^2 ∂μ)) →
    ∀ f : X → ℂ, AEStronglyMeasurable f μ → Integrable (fun x => ‖f x‖^2) μ →
      ‖T (fun x => (Real.exp (-t * (a x)^2) : ℂ) * f x)‖ ≤
      C * Real.exp (s^2 / (4*t)) * Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by sorry
end OMA.S_mo_149393
