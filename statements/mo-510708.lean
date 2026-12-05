import Mathlib

/-!
# A planar monotile forcing distinct tile orientations

Source: https://mathoverflow.net/questions/510708.

A tile is a compact set that is the closure of its nonempty interior.
A tiling is a cover by congruent copies with disjoint interiors. As in
the question, two copies have the same orientation if one is a translate
of the other.
-/

namespace OMA.S_mo_510708

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def TilesPlane (shape : Set Plane) (tiles : Set (Set Plane)) : Prop :=
  (∀ tile ∈ tiles, ∃ f : Plane ≃ᵢ Plane, tile = f '' shape) ∧
    ⋃₀ tiles = Set.univ ∧
    ∀ U ∈ tiles, ∀ V ∈ tiles, U ≠ V → Disjoint (interior U) (interior V)

theorem main :
    ∃ shape : Set Plane, IsCompact shape ∧ (interior shape).Nonempty ∧
      closure (interior shape) = shape ∧
      (∃ tiles, TilesPlane shape tiles) ∧
      ∀ tiles, TilesPlane shape tiles →
        ∀ U ∈ tiles, ∀ V ∈ tiles, U ≠ V → ∀ v : Plane, (fun x => x + v) '' U ≠ V := by
  sorry

end OMA.S_mo_510708
