import Mathlib

/-! Source: https://mathoverflow.net/questions/144385
Credit: @parton69
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_144385

/-- The inverse image of an open locale map has a left adjoint
satisfying Frobenius reciprocity. -/
def IsOpenInverseImage {X A : Frm} (u : X ⟶ A) : Prop :=
  ∃ direct : A → X, GaloisConnection direct u ∧
    ∀ (v : A) (w : X), direct (v ⊓ u w) = direct v ⊓ w

/-- In the opposite category of frames, a localic surjection is an
injective frame homomorphism and pullbacks are pushouts. The two
pushouts below have the same object and legs through the comparison
map, so the comparison after base change is an isomorphism. -/
theorem main : ∃ (X X' B A C : Frm.{0}) (g : X ⟶ X') (b : X ⟶ B) (a : X ⟶ A)
    (f : B ⟶ A) (i : A ⟶ C) (j : X' ⟶ C),
    Function.Injective g ∧ IsOpenInverseImage b ∧ IsOpenInverseImage a ∧
    b ≫ f = a ∧ IsPushout a g i j ∧ IsPushout b g (f ≫ i) j ∧ ¬ IsIso f := by sorry

end OMA.S_mo_144385
