import Mathlib

/-!
# The double cover of the symplectic group as a Galois group

Source: https://mathoverflow.net/questions/275684 (Shawn, 2017-07-18; CC BY-SA).
Credit: @Toolbloxindex

“Is the double cover of $Sp_6(\mathbb F_2)(=PSp_6(\mathbb F_2))$ known as a Galois group over $\mathbb Q$?” The proposition asks whether some finite Galois extension of the rationals has automorphism group isomorphic to the non-split central double cover of this symplectic group.

Conventions: The base field is Lean's `ℚ` and the coefficient field of the symplectic group
is `ZMod 2`. Mathlib's `Matrix.symplecticGroup` with index type `Fin 3` uses two blocks of
three coordinates and the standard alternating form. The double cover is characterized
on the automorphism group itself by a surjective group homomorphism to this symplectic
group with central kernel of cardinality two and with no homomorphic right inverse.
The extension is a field in `Type` with a rational algebra structure, `FiniteDimensional ℚ L`,
and `IsGalois ℚ L`. Its group is Mathlib's `L ≃ₐ[ℚ] L` under composition.

Not stated here: The background group invariants, the Weyl-group and spin-group
descriptions of the cover, the application to Chevalley-group representations,
the non-splitting of the torus-normalizer sequence, the realization of the base
symplectic group, and the proposed lifting and polynomial constructions.
-/

namespace OMA.S_mo_275684

/-- The symplectic group in dimension six over the field of two elements. -/
abbrev Sp6F2 := ↥(Matrix.symplecticGroup (Fin 3) (ZMod 2))

theorem main :
    ∃ (L : Type) (field : Field L),
      letI := field
      ∃ algebra : Algebra ℚ L,
        letI := algebra
        FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
          ∃ π : (L ≃ₐ[ℚ] L) →* Sp6F2,
            Function.Surjective π ∧
              Nat.card π.ker = 2 ∧
              π.ker ≤ Subgroup.center (L ≃ₐ[ℚ] L) ∧
              (¬ ∃ s : Sp6F2 →* (L ≃ₐ[ℚ] L), π.comp s = MonoidHom.id Sp6F2) := by
  sorry

end OMA.S_mo_275684
