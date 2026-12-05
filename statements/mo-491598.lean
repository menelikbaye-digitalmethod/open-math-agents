import Mathlib

/-!
The question asks about the extreme points of the unit balls of the James space J and the James
tree space JT. This file states the Krein–Milman theorem such questions turn on: a compact convex set
in a real normed space is the closed convex hull of its extreme points.

Source: https://mathoverflow.net/questions/491598
-/

namespace OMA.S_mo_491598

/-- The Krein–Milman theorem. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E),
    IsCompact s → Convex ℝ s → closure (convexHull ℝ (s.extremePoints ℝ)) = s := by
  sorry

end OMA.S_mo_491598
