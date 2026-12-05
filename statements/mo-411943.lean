import Mathlib

/-!
# Extreme reciprocal derivatives at zeros of the Riemann zeta function

Source: https://mathoverflow.net/questions/411943
Credit: @romechenko

For simple nontrivial zeros the absolute residue of 1/ζ is the
reciprocal of the absolute derivative. The conjectured extreme
growth T^(1/3 + o(1)) is attributed to Gonek in the discussion.
Complex conjugation makes positive ordinates sufficient.
-/

namespace OMA.S_mo_411943

def IsZeroUpTo (T : ℝ) (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0

noncomputable def inverseDerivative (ρ : ℂ) : ℝ :=
  ‖deriv riemannZeta ρ‖⁻¹

theorem main :
    RiemannHypothesis →
      (∀ ρ : ℂ, IsZeroUpTo ρ.im ρ → deriv riemannZeta ρ ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          (∀ ρ : ℂ, IsZeroUpTo T ρ → inverseDerivative ρ ≤ T ^ (1 / 3 + ε)) ∧
          (∃ ρ : ℂ, IsZeroUpTo T ρ ∧ T ^ (1 / 3 - ε) ≤ inverseDerivative ρ) := by
  sorry

end OMA.S_mo_411943
