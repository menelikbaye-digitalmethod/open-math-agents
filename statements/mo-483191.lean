import Mathlib

/-! Source: https://mathoverflow.net/questions/483191 -/

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.S_mo_483191

noncomputable def sineKernel (x y : ℝ) : ℝ :=
  if y = 0 then x else Real.sin (2 * Real.pi * y * x) / (2 * Real.pi * y)

/-- For even real inputs, positivity of every cumulative Fourier integral
is equivalent to a bound on explicit sinc-weighted integrals of the input. -/
theorem main : ∀ (f : ℝ → ℝ), Function.Even f → Continuous f →
    Integrable f → Integrable (𝓕 (fun y => (f y : ℂ))) →
    (∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).im = 0) ∧
    ((∀ x : ℝ, 0 ≤ ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re) ↔
    (∀ x : ℝ, 0 ≤ x → |∫ y, f y * sineKernel x y| ≤ f 0 / 2)) := by sorry

end OMA.S_mo_483191
