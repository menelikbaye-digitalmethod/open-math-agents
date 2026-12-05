import Mathlib

/-!
# The proposed inverse-linear formula for the unit-modulus threshold

Source: https://mathoverflow.net/questions/331202 (Daniel Soudry, CC BY-SA 4.0)

This states the exact equivalence proposed in the question for positive
parameters and natural polynomial exponents.
-/

namespace OMA.S_mo_331202

def p (t : ℕ) (m a : ℝ) (z : ℂ) : ℂ :=
  z ^ (t + 1) - (1 + (m : ℂ)) * z ^ t + (m : ℂ) * z ^ (t - 1) + (1 - (m : ℂ)) * (a : ℂ)

def MaxRootUnit (t : ℕ) (m a : ℝ) : Prop :=
  (∃ z : ℂ, p t m a z = 0 ∧ ‖z‖ = 1) ∧
  ∀ z : ℂ, p t m a z = 0 → ‖z‖ ≤ 1

theorem main : ∃ slope : ℝ → ℝ, (∀ m ∈ Set.Ioo (0 : ℝ) 1, 0 < slope m) ∧
    MonotoneOn slope (Set.Ioo 0 1) ∧
    ∀ (t : ℕ) (m a : ℝ), 1 < t → 0 < m → m < 1 → 0 < a →
    (MaxRootUnit t m a ↔ 1 / a = slope m * ((t : ℝ) - 1) + 1) := by
  sorry

end OMA.S_mo_331202
