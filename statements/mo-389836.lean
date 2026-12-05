import Mathlib
/-! # Is the category of quasi-coherent sheaves not a topos?
https://mathoverflow.net/questions/389836

Use the affine Serre presentation of QCoh(Spec R): the result holds for every
category equivalent to R-modules. We rule out even the hom-set bijections
required for exponentials, without requiring their naturality.
-/
namespace OMA.S_mo_389836
open CategoryTheory CategoryTheory.Limits
universe u v w
theorem main : ∀ (R : Type u) [CommRing R] [Nontrivial R] (C : Type v) [Category.{w} C],
    (ModuleCat.{u} R ≌ C) → ∀ [HasBinaryProducts C],
    ¬ (∀ A B : C, ∃ E : C, ∀ X : C, Nonempty (((X ⨯ A) ⟶ B) ≃ (X ⟶ E))) := by sorry
end OMA.S_mo_389836
