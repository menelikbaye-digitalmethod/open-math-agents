import Mathlib

/-!
The question asks about pointwise convergence of trigonometric series. This file states the classical
case where convergence holds everywhere: if the Fourier coefficients of a continuous function f on
the circle ℝ/Tℤ are summable, the Fourier series of f converges to f(x) at every point x.

Source: https://mathoverflow.net/questions/417438
-/

namespace OMA.S_mo_417438

/-- A continuous function with summable Fourier coefficients is the sum of its Fourier series. -/
theorem main : ∀ (T : ℝ) [Fact (0 < T)] (f : C(AddCircle T, ℂ)), Summable (fourierCoeff f) →
    ∀ x : AddCircle T, HasSum (fun i : ℤ => fourierCoeff f i • fourier i x) (f x) := by
  sorry

end OMA.S_mo_417438
