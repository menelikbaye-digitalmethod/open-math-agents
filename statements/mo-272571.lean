import Mathlib

/-!
# Positivity of an expression in the expected waiting time

Source: https://mathoverflow.net/questions/272571
-/

namespace OMA.S_mo_272571

theorem main :
    ∀ (B : ℕ) (ρ z : ℝ), 1 ≤ B → 0 < ρ → ρ < (B : ℝ) →
      0 ≤ z → z < 1 → z ^ (B + 1) - (ρ + 1) * z + ρ = 0 →
      0 < ((B : ℝ) + 1) * (2 * (B : ℝ) + 1) * z ^ B -
          ((B : ℝ) + 2) * (ρ + 1) * z -
          2 * ((B : ℝ) + 1) * ((B : ℝ) - 1) * ((ρ + 1) * z - ρ) +
          ((B : ℝ) - 1) * (ρ + 1) := by sorry

end OMA.S_mo_272571
