import Mathlib

/-!
# MathOverflow 452963: a 4-dimensional packing where every sphere touches 24 others is D4

Source: https://mathoverflow.net/questions/452963
Credit: Sudharsan Rajendiran

The question asks whether a packing of equal non-overlapping spheres in `ℝ^4` in which every sphere
touches 24 others is necessarily the `D_4` lattice packing, up to translation, rotation and
rescaling. The answer points to the recent proof that the 24-cell configuration is the unique
kissing configuration in dimension 4 and sketches why every such packing is then `D_4`; we state this
positive answer.

Conventions: we normalise the radius to `1`, so a packing is a nonempty set `C` of centres in
`EuclideanSpace ℝ (Fin 4)` with pairwise distances at least `2`, and two spheres touch when their
centres are at distance exactly `2`. Every sphere touching 24 others means that for each centre
exactly 24 other centres are at distance `2`. The `D_4` lattice is the set of integer vectors with even
coordinate sum; its minimal distance is `√2`, so the claim is that `C` is the image of `√2 • D_4`
under an isometry of `ℝ^4` (translations, rotations and reflections).
-/

namespace OMA.S_mo_452963

/-- The `D_4` lattice: integer vectors in `ℝ^4` whose coordinate sum is even. -/
def D4 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | (∀ i, ∃ n : ℤ, x i = n) ∧ ∃ m : ℤ, ∑ i, x i = 2 * m}

/-- A packing of unit-radius spheres: centres at pairwise distance at least `2`. -/
def IsUnitPacking (C : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

theorem main :
    ∀ C : Set (EuclideanSpace ℝ (Fin 4)), C.Nonempty → IsUnitPacking C →
      (∀ x ∈ C, {y | y ∈ C ∧ dist x y = 2}.ncard = 24) →
        ∃ f : EuclideanSpace ℝ (Fin 4) ≃ᵢ EuclideanSpace ℝ (Fin 4),
          C = f '' ((fun v => Real.sqrt 2 • v) '' D4) := by
  sorry

end OMA.S_mo_452963
