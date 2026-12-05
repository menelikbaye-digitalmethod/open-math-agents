import Mathlib

/-!
# Category with two types of morphisms and a weak transitive-like relationship between them

Source: https://mathoverflow.net/questions/438528

Two predicates on the arrows of a common category describe two wide
subcategories when each contains identities and is closed under composition.
-/
namespace OMA.S_mo_438528

open CategoryTheory

theorem main :
    ∀ (C : Type*) [Category C]
      (A B : ∀ {X Y : C}, (X ⟶ Y) → Prop),
      (∀ X : C, A (𝟙 X)) →
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        A f → A g → A (f ≫ g)) →
      (∀ X : C, B (𝟙 X)) →
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        B f → B g → B (f ≫ g)) →
      ((∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
          A f → B g → A (f ≫ g)) ↔
        (∀ {X Y : C} (g : X ⟶ Y), B g → A g)) := by
  sorry

end OMA.S_mo_438528
