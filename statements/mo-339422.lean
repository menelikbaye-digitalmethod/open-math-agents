import Mathlib

/-! # Rough classification of Peano Curves
https://mathoverflow.net/questions/339422
-/
namespace OMA.S_mo_339422

abbrev Square := unitInterval × unitInterval

/-- The coincidence relation is a complete invariant up to homeomorphism of the square. -/
theorem main : ∀ p q : C(unitInterval, Square), Function.Surjective p → Function.Surjective q →
    ((∀ s t, p s = p t ↔ q s = q t) ↔ ∃ h : Square ≃ₜ Square, ∀ t, h (p t) = q t) := by sorry
end OMA.S_mo_339422
