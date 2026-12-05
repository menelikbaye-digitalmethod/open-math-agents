import Mathlib

/-!
# Homotopy equivalence of mapping cones

Source: https://mathoverflow.net/questions/119513
Credit: @harryxo

Given homotopy equivalences from X₁ to X₁′ and X₂ to X₂′ and a map f from X₁
to X₂, the question asks for the induced homotopy equivalence from the cone
of f to the cone of the composite of the first inverse, f and the second
forward map.

Formalization notes

* An additive category is expressed by `Preadditive`, `HasZeroObject` and
  `HasBinaryBiproducts`. Reversing the integer grading turns the chain
  complexes of the question into the cochain complexes used in Mathlib.
* `HomotopyEquiv` records the chain maps and both inverse homotopies. The
  homotopy for the cone square is the reverse of the first inverse homotopy
  postcomposed with f and the second forward map.
* In the cone summand order X₁[1] ⊕ X₂, Mathlib's `mapOfHomotopy` has the
  two given forward maps on the diagonal. The off-diagonal entry from
  X₁[1] to X₂′ is the chosen square homotopy, with the sign convention of
  `CochainComplex.HomComplex.Cochain.equivHomotopy`. The other entry is zero.
* `main` says that this specified forward cone map admits a homotopy
  inverse. The question gives no numerical examples.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_119513

/-- The cone square is filled by whiskering the first inverse homotopy. -/
def squareHomotopy {C : Type*} [Category C] [Preadditive C]
    {X₁ X₁' X₂ X₂' : CochainComplex C ℤ}
    (e₁ : HomotopyEquiv X₁ X₁') (e₂ : HomotopyEquiv X₂ X₂') (f : X₁ ⟶ X₂) :
    Homotopy (f ≫ e₂.hom) (e₁.hom ≫ e₁.inv ≫ f ≫ e₂.hom) := by
  exact (e₁.homotopyHomInvId.compRightId (f ≫ e₂.hom)).symm.trans
    (Homotopy.ofEq (Category.assoc _ _ _))

theorem main : ∀ {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {X₁ X₁' X₂ X₂' : CochainComplex C ℤ}
    (e₁ : HomotopyEquiv X₁ X₁') (e₂ : HomotopyEquiv X₂ X₂') (f : X₁ ⟶ X₂),
    ∃ e : HomotopyEquiv (CochainComplex.mappingCone f)
        (CochainComplex.mappingCone (e₁.inv ≫ f ≫ e₂.hom)),
      e.hom = CochainComplex.mappingCone.mapOfHomotopy (squareHomotopy e₁ e₂ f) := by
  sorry

end OMA.S_mo_119513
