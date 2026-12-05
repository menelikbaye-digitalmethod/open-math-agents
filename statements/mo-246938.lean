import Mathlib

/-! # Facet counting argument for polytopes
https://mathoverflow.net/questions/246938 -/
namespace OMA.S_mo_246938
abbrev Plane := ℝ × ℝ
/-- Maximal nondegenerate straight pieces of a one-dimensional polyhedron.
On the hull side even the entire segment is counted. -/
def straightFacets (s : Set Plane) : Set (Set Plane) :=
  {e | (∃ a b : Plane, a ≠ b ∧ e = segment ℝ a b) ∧ e ⊆ s ∧
    ∀ a b : Plane, a ≠ b → e ⊆ segment ℝ a b → segment ℝ a b ⊆ s → segment ℝ a b ⊆ e}
/-- Necessary zero-dimensional instance of the proposed bound: two singleton
polyhedra and an embedded two-edge PL interval as cobordism. The intersection
condition ensures the edges meet only at their common vertex. Its boundary
is the pair of outer vertices. Both hull endpoints are credited on the right. -/
theorem main : ∀ p q r : Plane, p ≠ q → q ≠ r → p ≠ r →
  segment ℝ p q ∩ segment ℝ q r = {q} →
  (straightFacets (segment ℝ p q ∪ segment ℝ q r)).ncard + 2 ≤
  (straightFacets (convexHull ℝ ({p, r} : Set Plane))).ncard + 2 := by sorry
end OMA.S_mo_246938
