import Mathlib
/-! # A class of Grothendieck categories
Source: https://mathoverflow.net/questions/335936

A generator test for the property in question. It holds in every abelian
category with a separator, so in particular in Grothendieck categories.
A simple subquotient means a simple quotient of a subobject.
-/
namespace OMA.S_mo_335936
open CategoryTheory CategoryTheory.Limits
universe v u
def HasSimpleSubquotient {C : Type u} [Category.{v} C] [Abelian C] (X : C) : Prop :=
  ∃ (Y S : C) (i : Y ⟶ X) (p : Y ⟶ S), Mono i ∧ Epi p ∧ Simple S

theorem main : ∀ {C : Type u} [Category.{v} C] [Abelian C] (G : C),
    IsSeparator G →
    ((∀ X : C, ¬ IsZero X → HasSimpleSubquotient X) ↔
      (∀ (Q : C) (q : G ⟶ Q), Epi q → ¬ IsZero Q → HasSimpleSubquotient Q)) := by
  sorry
end OMA.S_mo_335936
