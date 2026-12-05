import Mathlib

/-!
# A compact metric space with a fixed-point-free continuous map

Source: https://mathoverflow.net/questions/363036
Credit: @marcusbuffett
-/

namespace OMA.S_mo_363036

/-- The compactness and continuity conditions alone do not give a metric-space
version of Schauder's theorem. The convex structure in the theorem matters. -/
theorem main :
    ∃ (X : Type) (_ : MetricSpace X), Nonempty X ∧
      IsCompact (Set.univ : Set X) ∧ ∃ f : X → X, Continuous f ∧ ∀ x, f x ≠ x := by
  sorry

end OMA.S_mo_363036
