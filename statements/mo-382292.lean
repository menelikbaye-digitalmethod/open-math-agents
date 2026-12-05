import Mathlib

namespace OMA.S_mo_382292

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def piercedBy (F : Finset (Set Plane)) (k : ℕ) : Prop :=
  ∃ p : Fin k → Plane, ∀ A ∈ F, ∃ i : Fin k, p i ∈ A

/-- MathOverflow 382292 (https://mathoverflow.net/questions/382292/).
If every 100-member subfamily of a finite family of planar convex
sets can be pierced by two points, then the whole family can be
pierced by three points. The size assumption ensures that the
100-member subfamily condition is nonvacuous. -/
theorem main :
    ∀ F : Finset (Set Plane), 100 ≤ F.card →
      (∀ A ∈ F, Convex ℝ A) →
      (∀ G : Finset (Set Plane), G ⊆ F → G.card = 100 → piercedBy G 2) →
      piercedBy F 3 := by
  sorry

end OMA.S_mo_382292
