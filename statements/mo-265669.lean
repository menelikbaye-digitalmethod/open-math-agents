import Mathlib

namespace OMA.S_mo_265669

open MeasureTheory

/-- Fourier transform on the real line, in the angular frequency convention. -/
noncomputable def transform (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (((-t * x : ℝ) : ℂ) * Complex.I) * f x

theorem main : ∀ f g : ℝ → ℂ, Integrable f → Integrable g →
    (∀ t : ℝ, transform f t = transform g t) → f =ᵐ[volume] g := by
  sorry

end OMA.S_mo_265669
