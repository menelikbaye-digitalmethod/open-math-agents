import Mathlib
/-! # What should be the definition of a functor approximator?
https://mathoverflow.net/questions/513086

Obstruction to the proposed distance: even just diagonal vanishing and strict
positivity off isomorphism classes force the endpoints of every arrow to be
isomorphic, for either variance on the product category.
-/
namespace OMA.S_mo_513086
open CategoryTheory
universe u v w
theorem main : ∀ (C : Type u) [Category.{v} C] (P : Type w) [PartialOrder P] (z : P),
  ((∃ d : (C × C) ⥤ P, (∀ X, d.obj (X,X) = z) ∧
    ∀ X Y, ¬ Nonempty (X ≅ Y) → z < d.obj (X,Y)) ∨
   (∃ d : (C × C)ᵒᵖ ⥤ P, (∀ X, d.obj (Opposite.op (X,X)) = z) ∧
    ∀ X Y, ¬ Nonempty (X ≅ Y) → z < d.obj (Opposite.op (X,Y)))) →
  ∀ X Y : C, Nonempty (X ⟶ Y) → Nonempty (X ≅ Y) := by sorry
end OMA.S_mo_513086
