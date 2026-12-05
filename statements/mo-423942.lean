import Mathlib

/-!
# Tiling the plane with triangles of fixed inradius and circumradius

Source: https://mathoverflow.net/questions/423942
Credit: @davidNbreslauer
-/

namespace OMA.S_mo_423942

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Can every such pair of radii be realized by a tiling using each
triangle shape at most once? -/
theorem main :
    ∀ r R : ℝ, 0 < r → 0 < R → r < R / 2 →
      ∃ tiles : Set (Affine.Triangle ℝ Plane),
        (∀ t ∈ tiles, t.inradius = r ∧ t.circumradius = R) ∧
        (∀ x : Plane, ∃ t ∈ tiles, x ∈ t.closedInterior) ∧
        tiles.Pairwise (fun t u => Disjoint t.interior u.interior) ∧
        tiles.Pairwise (fun t u =>
          ∀ e : Plane ≃ᵢ Plane, e '' t.closedInterior ≠ u.closedInterior) := by
  sorry

end OMA.S_mo_423942
