import Mathlib

/-! # Johnstone's Elephant - Lemma C2.1.7 confusion
Source: https://mathoverflow.net/questions/430049

The composite sieve is the intersection. The descent step in the argument needs
only separatedness for the pullbacks of R, not that the intersection is covering.
This is stated independently of a chosen coverage, so applies to any sifted
coverage for which those separatedness assumptions hold.
-/
namespace OMA.S_mo_430049
open CategoryTheory
universe u v w

theorem main : ∀ {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)
    {X : C} (R S : Sieve X),
    (∀ {Y : C} (h : Y ⟶ X),
      ((R ⊓ S) h ↔ ∃ (Z : C) (f : Z ⟶ X) (g : Y ⟶ Z),
        R f ∧ (S.pullback f) g ∧ g ≫ f = h)) ∧
    ((Presieve.IsSheafFor P (R ⊓ S).arrows) →
      (∀ {Y : C} (g : Y ⟶ X), S g →
        Presieve.IsSeparatedFor P (R.pullback g).arrows) →
      Presieve.IsSheafFor P S.arrows) := by sorry
end OMA.S_mo_430049
