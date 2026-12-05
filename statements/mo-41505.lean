import Mathlib

open scoped ENNReal ContDiff

namespace OMA.S_mo_41505

/-- Monomorphisms in geometry. https://mathoverflow.net/questions/41505
The cube map is a smooth monomorphism of the real line, but it is not an
immersion, since its derivative vanishes at zero. -/
theorem main :
    let f : ℝ → ℝ := fun x => x ^ 3
    (ContDiff ℝ ∞ f) ∧
    (∀ g h : ℝ → ℝ, (f ∘ g = f ∘ h) → g = h) ∧
    (HasDerivAt f 0 0) ∧
    (¬ (∀ x : ℝ, ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt f c x)) := by
  sorry

end OMA.S_mo_41505
