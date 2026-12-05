import Mathlib

/-!
# Packing at most N triangles in the closed unit disk

Source: https://mathoverflow.net/questions/163893
Credit: @strickvl

The proposed value is the area of the regular inscribed (N+2)-gon. Degenerate
triangles have empty interior and zero area, so N slots also allow fewer triangles.
-/

namespace OMA.S_mo_163893

abbrev Point := EuclideanSpace ℝ (Fin 2)

noncomputable def triangleArea (v : Fin 3 → Point) : ℝ :=
  |(v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 1 1 - v 0 1) * (v 2 0 - v 0 0)| / 2

def packingAreas (N : ℕ) : Set ℝ :=
  {a | ∃ v : Fin N → Fin 3 → Point,
    (∀ i j, ‖v i j‖ ≤ 1) ∧
    (∀ i j, i ≠ j → Disjoint (interior (convexHull ℝ (Set.range (v i))))
      (interior (convexHull ℝ (Set.range (v j))))) ∧
    a = ∑ i, triangleArea (v i)}

theorem main : ∀ N : ℕ, 0 < N →
    IsGreatest (packingAreas N)
      (((N : ℝ) + 2) / 2 * Real.sin (2 * Real.pi / ((N : ℝ) + 2))) := by
  sorry

end OMA.S_mo_163893
