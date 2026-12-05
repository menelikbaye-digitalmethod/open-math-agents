import Mathlib

/-!
# Objects whose representable presheaf is a fibration

Source: https://mathoverflow.net/questions/415363
Credit: @marcusbuffett
-/

namespace OMA.S_mo_415363

open scoped BigOperators

open CategoryTheory

universe u v

/-- Lifting up to identification of the prescribed set. The last condition
is the cartesian universal property for the representable presheaf. -/
def HasRepresentableLifts (C : Type v) [Category.{u} C] (X : C) : Prop :=
  ∀ (A : C) (Y' : Type u) (f' : Y' → (A ⟶ X)),
    ∃ (Y : C) (f : A ⟶ Y) (i : (Y ⟶ X) ≃ Y'),
      (∀ a, f ≫ a = f' (i a)) ∧
      ∀ (Z : C) (g : A ⟶ Z) (v' : (Z ⟶ X) → (Y ⟶ X)),
        (∀ a, f ≫ v' a = g ≫ a) →
          ∃! v : Y ⟶ Z, f ≫ v = g ∧ ∀ a, v' a = v ≫ a

/-- A representable presheaf of a small category cannot lift every map
of sets into its values, even up to identification of the domains. -/
theorem main : (∀ (C : Type u) [Category.{u} C] (X : C),
    ¬ HasRepresentableLifts C X) ∧
    HasRepresentableLifts (Type u)ᵒᵖ (Opposite.op (PUnit : Type u)) := by
  sorry

end OMA.S_mo_415363
