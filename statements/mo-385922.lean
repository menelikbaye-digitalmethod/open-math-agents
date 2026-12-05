import Mathlib
/-! # Internalizing 'topology on a set'
https://mathoverflow.net/questions/385922

In the topos of C₂-sets take its regular object `Bool` with generator `not`.
Its power object is the powerset with generator inverse image under `not`;
its external subobjects are exactly the invariant subsets. Restriction of
internal closures to the subobject poset need not distinguish them.
We also classify the stronger, all-inverse-images compatibility in Set.
-/
namespace OMA.S_mo_385922

def Closure {α : Type} (c : Set α → Set α) : Prop :=
  (∀ A, A ⊆ c A) ∧ Monotone c ∧ ∀ A, c (c A) = c A

theorem main :
  (∃ c d : Set Bool → Set Bool, Closure c ∧ Closure d ∧ c ≠ d ∧
    (∀ A, c (Bool.not ⁻¹' A) = Bool.not ⁻¹' c A) ∧
    (∀ A, d (Bool.not ⁻¹' A) = Bool.not ⁻¹' d A) ∧
    ∀ A, Bool.not ⁻¹' A = A → c A = d A) ∧
  (∀ C : ∀ α : Type, Set α → Set α, (∀ α, Closure (C α)) →
    (∀ (α β : Type) (f : α → β) A, C α (f ⁻¹' A) = f ⁻¹' C β A) →
    (∀ α A, C α A = A) ∨ (∀ α A, C α A = Set.univ)) := by sorry
end OMA.S_mo_385922
