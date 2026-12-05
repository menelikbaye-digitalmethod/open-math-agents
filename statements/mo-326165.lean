import Mathlib

/-!
Source: https://mathoverflow.net/questions/326165

For negative nonintegral order, which linear combination of the even Kummer
solution and the generalized Hermite function has derivative tending to zero
at negative infinity? With s equal to minus the order, moment is the usual
Laplace integral on the positive half-line. The normalized even sum is
M(s/2, 1/2, x²), and the reflected integral divided by Γ(s) is H of order
minus s. The equation and the criterion are stated for all real coefficients.
Carlo Beenakker answered the question on MathOverflow using asymptotics.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_326165

open MeasureTheory Real Set Filter
open scoped Topology

noncomputable def moment (s x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * exp (-t^2 + 2*x*t)

noncomputable def hermiteSolution (ell a₁ a₂ x : ℝ) : ℝ :=
  a₁ * ((moment (-ell) x + moment (-ell) (-x)) / Gamma (-ell / 2)) +
  a₂ * (moment (-ell) (-x) / Gamma (-ell))

theorem main : ∀ ell : ℝ, ell < 0 → (∀ k : ℤ, ell ≠ (k : ℝ)) → ∀ a₁ a₂ : ℝ,
    let y := hermiteSolution ell a₁ a₂
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
      (∀ x, deriv (deriv y) x - 2*x*deriv y x + 2*ell*y x = 0) ∧
      (Tendsto (deriv y) atBot (𝓝 0) ↔ a₁ * Gamma (-ell) + a₂ * Gamma (-ell / 2) = 0) := by
  sorry

end OMA.S_mo_326165
