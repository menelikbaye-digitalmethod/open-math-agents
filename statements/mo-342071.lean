import Mathlib

/-! # Internal and external perspectives in Set
Source: https://mathoverflow.net/questions/342071

A precise semantic formulation: arbitrary predicates, represented by subobjects,
are ordered by implication exactly when their global points are so ordered.
This holds in every category with a subobject classifier whose terminal object
is a generator. Thus it applies to interpretations of arbitrary formulas, not
only to the surjectivity formula. The second clause verifies the generator
condition for Set; the last gives the surjectivity example explicitly.
This concerns categorical internal logic, not absoluteness between models of
set theory.
-/
namespace OMA.S_mo_342071
open CategoryTheory Limits
universe u v

theorem main :
    (∀ {C : Type u} [Category.{v} C] (c : Subobject.Classifier C),
      (∀ {X Y : C} (f g : X ⟶ Y),
        (∀ p : c.Ω₀ ⟶ X, p ≫ f = p ≫ g) → f = g) →
      ∀ {A B X : C} (m : A ⟶ X) (n : B ⟶ X) [Mono m] [Mono n],
        (∃ k : A ⟶ B, k ≫ n = m) ↔
        (∀ p : c.Ω₀ ⟶ X, (∃ a : c.Ω₀ ⟶ A, a ≫ m = p) →
          ∃ b : c.Ω₀ ⟶ B, b ≫ n = p)) ∧
    (∀ {X Y : Type u} (f g : X ⟶ Y),
      (∀ p : PUnit ⟶ X, p ≫ f = p ≫ g) → f = g) ∧
    (∀ {X Y : Type u} (f : X ⟶ Y),
      (Epi f ↔ Function.Surjective (ConcreteCategory.hom f)) ∧
      (Function.Surjective (ConcreteCategory.hom f) ↔
        Function.Surjective (fun p : PUnit ⟶ X => p ≫ f))) := by sorry
end OMA.S_mo_342071
