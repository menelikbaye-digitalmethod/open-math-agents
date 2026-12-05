import Mathlib

/-!
The question asks for a version of Rolle's theorem for sections of a vector bundle. This file
states the classical theorem it generalizes: if f : ℝ → ℝ is continuous on [a, b], has derivative
f' x at every x in (a, b), and f a = f b, then f' c = 0 for some c in (a, b).

Source: https://mathoverflow.net/questions/182682
-/

namespace OMA.S_mo_182682

/-- Rolle's theorem. -/
theorem main : ∀ (f f' : ℝ → ℝ) (a b : ℝ), a < b → ContinuousOn f (Set.Icc a b) → f a = f b →
    (∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) → ∃ c ∈ Set.Ioo a b, f' c = 0 := by
  sorry

end OMA.S_mo_182682
