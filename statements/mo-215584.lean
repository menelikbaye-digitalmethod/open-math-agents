import Mathlib

/-!
The question asks for an algorithm that writes a point of a bounded polyhedron as a convex
combination of its extreme points. This file states the theorem that guarantees such combinations,
Krein-Milman in ℝⁿ: a compact convex set is the closure of the convex hull of its extreme points.

Source: https://mathoverflow.net/questions/215584
-/

namespace OMA.S_mo_215584

/-- Krein-Milman in ℝⁿ. -/
theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → Convex ℝ K →
    closure (convexHull ℝ (K.extremePoints ℝ)) = K := by
  sorry

end OMA.S_mo_215584
