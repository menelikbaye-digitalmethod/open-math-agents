import Mathlib

namespace OMA.S_mo_428296

/-- The positive part is continuous and equals one half of a number plus its absolute value. -/
theorem main : ∀ a : ℝ, 0 < a → a < Real.exp 1 →
    ∃ w ∈ Set.Ioo (0 : ℝ) 1,
      w * Real.exp w = a ∧ (∀ z : ℝ, z * Real.exp z = a → z = w) ∧
      (∫ x : ℝ in 0..1, max (a * Real.exp (-x) - x) 0) = a - w - w^2 / 2 := by
  sorry

end OMA.S_mo_428296
