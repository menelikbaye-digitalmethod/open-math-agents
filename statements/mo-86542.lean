import Mathlib

/-!
The question asks how sequential compactness of a convex set relates to its extreme points. This
file states the classical existence result behind such relations: a nonempty compact set in a real
normed space has an extreme point.

Source: https://mathoverflow.net/questions/86542
-/

namespace OMA.S_mo_86542

/-- A nonempty compact set has an extreme point. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E),
    IsCompact s → s.Nonempty → (s.extremePoints ℝ).Nonempty := by
  sorry

end OMA.S_mo_86542
