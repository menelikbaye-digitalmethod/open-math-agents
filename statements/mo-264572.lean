import Mathlib

namespace OMA.S_mo_264572

/-- MathOverflow 264572, the eventual floor equality in Galperin's
billiard construction with mass ratio 100^N. -/
theorem main :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ⌊Real.pi / Real.arctan (1 / (10 : ℝ) ^ N)⌋ =
        ⌊Real.pi / (1 / (10 : ℝ) ^ N)⌋ := by
  sorry

end OMA.S_mo_264572
