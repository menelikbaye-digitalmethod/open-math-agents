import Mathlib

/-! # The log kernel and Bochner Theorem
Source: https://mathoverflow.net/questions/80562

For ordinary Lebesgue integration, no measure represents the logarithmic
kernel even on the punctured interval `(0, 1/2]`. Thus this also rules out an
infinite Radon measure if its displayed Fourier integrals are understood as
ordinary integrals.
-/
namespace OMA.S_mo_80562
open MeasureTheory

theorem main : ¬ ∃ η : Measure ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂η) =
          (Real.log (1 / |x|) : ℂ) := by
  sorry
end OMA.S_mo_80562
