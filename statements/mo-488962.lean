import Mathlib

/-!
# Bijective voxel surface compression

Source: https://mathoverflow.net/questions/488962
Credit: @Air-crypto

A filling records which of the 64 voxels are solid. A solid voxel is visible
if there is a coordinate axis and a direction in which all voxels strictly
between it and the boundary are empty. The image of the visibility map
consists of the distinct surface patterns. Its cardinality determines the
minimum number of bits required by any lossless encoding of those patterns.
-/

namespace OMA.S_mo_488962

abbrev Voxel := Fin 3 → Fin 4
abbrev Filling := Voxel → Bool

def Clear (f : Filling) (x : Voxel) (i : Fin 3) (high : Bool) : Prop :=
  ∀ a : Fin 4, (if high then x i < a else a < x i) →
    f (Function.update x i a) = false

noncomputable def surface (f : Filling) : Filling := by
  classical
  exact fun x => decide (f x = true ∧ ∃ i high, Clear f x i high)

theorem main : Nat.card (Set.range surface) = 15023027536701423616 := by
  sorry

end OMA.S_mo_488962
