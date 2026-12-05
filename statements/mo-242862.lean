import Mathlib

open MeasureTheory

namespace OMA.S_mo_242862

/-- https://mathoverflow.net/questions/242862
A probability measure supported in a coordinate plane has Fourier transform
identically one along the normal line. Thus dimension alone cannot force
Fourier decay without an additional nondegeneracy assumption. The statement
is for arbitrary probability measures and does not formalize surface measure.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ],
    (∀ᵐ x ∂μ, x 0 = 0) → ∀ t : ℝ,
    (∫ x, Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ)) ∂μ) = 1 := by
  sorry

end OMA.S_mo_242862