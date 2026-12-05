import Mathlib

/-! # Decouple system of SDEs / handle scaling problem
Source: https://mathoverflow.net/questions/232727
-/
namespace OMA.S_mo_232727

/-- Itô characteristics relative to the specified driver: the first vector is the
coefficient of `dt` and the second vector is the coefficient of the common `dB`. -/
def coeffs (x y : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((-y * x, -2 * y^2), (x^2, 2*x*y))

/-- Can the same system be written with the y-equation driven by functions of
x alone? The x-equation and the Brownian driver are unchanged. No constraint
on the initial state is specified, so this is an identity of SDE coefficients. -/
theorem main : ∃ f g : ℝ → ℝ, ∀ x y : ℝ,
    coeffs x y = ((-y*x, f x), (x^2, g x)) := by
  sorry

end OMA.S_mo_232727
