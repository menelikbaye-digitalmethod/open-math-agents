import Mathlib

/-!
# Indecomposable binary relations

Source: https://mathoverflow.net/questions/506854
Credit: @max-otc

A relation R on X is shrinkable to A ⊆ X if there is an injection f : X → A with R x y ↔ R (f x) (f y).
R is indecomposable if for every A ⊆ X, R is shrinkable to A or to Xᶜ-complement of A (X \ A).
Claim as asked (the positive direction): for every infinite X and indecomposable R, there is A ⊆ X
such that R is shrinkable to both A and X \ A.
Conventions: the injection is a map f : X → X that is injective with range contained in A.
X ranges over an arbitrary universe-polymorphic type, so any cardinality is covered.
-/

namespace OMA.S_mo_506854

universe u

/-- `R` is shrinkable to `A`: an injection `f : X → X` with range inside `A` preserving and reflecting `R`. -/
def Shrinkable {X : Type u} (R : X → X → Prop) (A : Set X) : Prop :=
  ∃ f : X → X, Function.Injective f ∧ (∀ x, f x ∈ A) ∧ ∀ x y, R x y ↔ R (f x) (f y)

/-- `R` is indecomposable: for every `A`, `R` is shrinkable to `A` or to its complement. -/
def Indecomposable {X : Type u} (R : X → X → Prop) : Prop :=
  ∀ A : Set X, Shrinkable R A ∨ Shrinkable R Aᶜ

theorem main : ∀ (X : Type u) (R : X → X → Prop), Infinite X → Indecomposable R →
    ∃ A : Set X, Shrinkable R A ∧ Shrinkable R Aᶜ := by
  sorry

end OMA.S_mo_506854
