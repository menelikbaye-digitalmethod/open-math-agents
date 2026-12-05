import Mathlib

/-!
# Braidings and Isomorphism Classes in a Monoidal Category

Source: https://mathoverflow.net/questions/106442
Credit: @marcusbuffett
-/

namespace OMA.S_mo_106442

open scoped BigOperators

open CategoryTheory MonoidalCategory

def BraidRelation {C : Type 1} [Category.{0} C] [MonoidalCategory C] {X : C}
    (r : X ⊗ X ⟶ X ⊗ X) : Prop :=
  let left := r ⊗ₘ 𝟙 X
  let right := (α_ X X X).hom ≫ (𝟙 X ⊗ₘ r) ≫ (α_ X X X).inv
  left ≫ right ≫ left = right ≫ left ≫ right

def TransportBraid {C : Type 1} [Category.{0} C] [MonoidalCategory C] {X Y : C}
    (r : X ⊗ X ⟶ X ⊗ X) (e : X ≅ Y) : Y ⊗ Y ⟶ Y ⊗ Y :=
  (e.inv ⊗ₘ e.inv) ≫ r ≫ (e.hom ⊗ₘ e.hom)

-- Canonical transport means that the induced operator is independent of
-- the isomorphism chosen to identify an object with X.
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] (X : C)
      (r : X ⊗ X ⟶ X ⊗ X), BraidRelation r →
      ∀ (Y : C) (f g : X ≅ Y), TransportBraid r f = TransportBraid r g := by
  sorry

end OMA.S_mo_106442
