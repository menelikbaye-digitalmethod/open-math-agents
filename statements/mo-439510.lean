import Mathlib

/-!
# An integral of products of integrated Airy functions

Source: https://mathoverflow.net/questions/439510
Credit: Sudharsan Rajendiran

The question asks to show that
  I = ∫₀^∞ √x e^{-(4/3) x^{3/2}} (∫₀^x Ai(t) dt) (∫₀^x Bi(t) dt) dx
    = 1/3 - (∛(2√3 + 3) + ∛(2√3 - 3)) / (√3 · 3^{5/3}),
where Ai and Bi are the Airy functions (numerically both sides are about 0.08935).

Formalization conventions:
* Mathlib has no Airy functions, so Ai and Bi are characterised as the solutions of the
  Airy equation y'' = x y on ℝ with their standard initial values
  Ai(0) = 1/(3^{2/3} Γ(2/3)), Ai'(0) = -1/(3^{1/3} Γ(1/3)),
  Bi(0) = 1/(3^{1/6} Γ(2/3)), Bi'(0) = 3^{1/6}/Γ(1/3).
  By uniqueness for linear ODEs these hypotheses determine Ai and Bi.
* The outer integral is the Lebesgue integral over (0, ∞); the inner ones are interval integrals.
* Real powers and cube roots of positive reals are written with Real.rpow (2√3 - 3 > 0).
-/

namespace OMA.S_mo_439510

/-- y solves the Airy equation y'' = x y on ℝ (and is twice continuously differentiable). -/
def AirySol (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ x : ℝ, deriv (deriv y) x = x * y x

/-- The integrand √x e^{-(4/3) x^{3/2}} (∫₀^x Ai) (∫₀^x Bi). -/
noncomputable def integrand (Ai Bi : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt x * Real.exp (-(4 / 3) * x ^ ((3 : ℝ) / 2)) *
    ((∫ t in (0 : ℝ)..x, Ai t) * (∫ t in (0 : ℝ)..x, Bi t))

theorem main :
    ∀ Ai Bi : ℝ → ℝ,
      AirySol Ai → AirySol Bi →
      Ai 0 = 1 / ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3)) →
      deriv Ai 0 = -1 / ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3)) →
      Bi 0 = 1 / ((3 : ℝ) ^ ((1 : ℝ) / 6) * Real.Gamma (2 / 3)) →
      deriv Bi 0 = (3 : ℝ) ^ ((1 : ℝ) / 6) / Real.Gamma (1 / 3) →
      (∫ x in Set.Ioi (0 : ℝ), integrand Ai Bi x) =
        1 / 3 - ((2 * Real.sqrt 3 + 3) ^ ((1 : ℝ) / 3) + (2 * Real.sqrt 3 - 3) ^ ((1 : ℝ) / 3)) /
          (Real.sqrt 3 * (3 : ℝ) ^ ((5 : ℝ) / 3)) := by
  sorry

end OMA.S_mo_439510
