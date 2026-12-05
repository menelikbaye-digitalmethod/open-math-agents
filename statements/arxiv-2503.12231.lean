import Mathlib

/-!
# First integral of the traveling-wave profile equation

Umar Muhammad Dauda and Lawal Ja'afaru,
*Spectral Analysis and Stability of Wave Equations with Dispersive Nonlinearity*,
the first integration in Analytical & Spectral Approaches, pp. 5–6.
https://arxiv.org/abs/2503.12231

After dropping the power nonlinearity and using the traveling coordinate, the
profile equation is the derivative of a cubic polynomial in the profile slope.
For a Schwartz profile, decay of the slope forces the integration constant to vanish.
-/

namespace OMA.S_arxiv_2503_12231

theorem main : ∀ (φ : SchwartzMap ℝ ℂ) (c : ℝ) (α₁ α₂ : ℂ),
    (∀ x, ((c : ℂ) ^ 2 - α₁) * deriv (deriv φ) x -
      α₂ * (deriv φ x) ^ 2 * deriv (deriv φ) x = 0) →
    ∀ x, ((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3 = 0 := by
  sorry

end OMA.S_arxiv_2503_12231
