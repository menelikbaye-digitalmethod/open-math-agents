import Mathlib

/-!
# Finite groups $G$ such that every Galois extension of group $G$ is totally real

Source: https://mathoverflow.net/questions/415945
Credit: @yhay81

The question asks for the finite groups `G` such that every Galois extension `L/ℚ` with Galois
group `G` is totally real. As its first example it states (with a short argument via a real
root of the minimal polynomial of a primitive element) that every group of odd order has this
property.

That example is stated here: a number field `L` that is Galois over `ℚ` with Galois group of
odd order is totally real (every infinite place of `L` is real).

Not stated here: the characterization asked for, the asker's theorem on nontrivial `2`-groups
over real number fields, and the remark that the same holds over any real base field.
-/

namespace OMA.S_mo_415945

theorem main :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Odd (Nat.card (L ≃ₐ[ℚ] L)) → NumberField.IsTotallyReal L := by
  sorry

end OMA.S_mo_415945
