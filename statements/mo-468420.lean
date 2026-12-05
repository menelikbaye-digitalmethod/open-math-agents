import Mathlib

/-!
# Aligning frequencies
Source: https://mathoverflow.net/questions/468420
A positive integer alignment time bounded by the number of phase boxes suffices,
even without the restrictions on the frequencies.
-/

namespace OMA.S_mo_468420

theorem main : ∀ (n : ℕ) (ω : Fin n → ℝ) (δ : ℝ), 0 < δ →
    ∃ t : ℕ, 0 < t ∧ t ≤ ⌈2 * Real.pi / δ⌉₊ ^ n ∧
      ∀ i, ∃ z : ℤ, |(t : ℝ) * ω i - 2 * Real.pi * z| < δ := by
  sorry

end OMA.S_mo_468420
