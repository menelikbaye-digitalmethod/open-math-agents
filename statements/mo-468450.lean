import Mathlib

open CategoryTheory

namespace OMA.S_mo_468450

theorem main : ∀ {C : Type*} [Category C] (X Y : C)
    (g : (Z : C) → (Z ⟶ X) → (Z ⟶ Y))
    (hg : ∀ {W Z : C} (h : W ⟶ Z) (f : Z ⟶ X), g W (h ≫ f) = h ≫ g Z f),
    ∃! f : X ⟶ Y, ∀ (Z : C) (h : Z ⟶ X), g Z h = h ≫ f := by
  sorry

end OMA.S_mo_468450
