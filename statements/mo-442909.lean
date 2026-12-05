import Mathlib

namespace OMA.S_mo_442909

theorem main : ∀ (p : ℕ) [Fact p.Prime] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℤ_[p] Γ₀),
    (∀ x, v x ≤ 1) → IsOpen {x | v x < 1} →
      ((∀ x y, v x ≤ v y ↔ ‖x‖ ≤ ‖y‖) ∨
        ∀ x y, v x ≤ v y ↔ (IsUnit y ∨ ¬ IsUnit x)) := by
  sorry

end OMA.S_mo_442909
