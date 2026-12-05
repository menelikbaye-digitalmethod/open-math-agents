import Mathlib

namespace OMA.S_mo_455180

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∃ q : ZMod p → ZMod p, Function.Surjective q ∧
      ∀ t, 2 * q t ^ 2 - 1 = q (2 * t)) ↔ p = 2 := by sorry

end OMA.S_mo_455180
