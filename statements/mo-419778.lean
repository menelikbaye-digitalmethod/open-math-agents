import Mathlib

/-! # If NF is consistent, then is this form of Extensionality consistent with Stratified Comprehension?
https://mathoverflow.net/questions/419778

We show outright incompatibility, using only the stratified instances for the universal set, empty set and singletons. `C` ranges over the available class extensions; no fullness assumption on the class semantics is needed. The graphs are unpointed directed graphs, as in the displayed axiom.
-/
namespace OMA.S_mo_419778

 def closure {D : Type*} (E : D → D → Prop) (C : Set (Set D)) (x : D) : Set D :=
  {y | y = x ∨ ∀ T ∈ C, (∀ a b, E a b → b ∈ T → a ∈ T) → (∀ a, E a x → a ∈ T) → y ∈ T}

 def GraphIso {D : Type*} (E : D → D → Prop) (C : Set (Set D)) (x y : D) : Prop :=
  ∃ f : closure E C x ≃ closure E C y, ∀ a b, E a.val b.val ↔ E (f a).val (f b).val

 theorem main : ∀ (D : Type*) (E : D → D → Prop) (C : Set (Set D)),
    (∃ v, ∀ a, E a v) → (∃ z, ∀ a, ¬ E a z) →
    (∀ v, ∃ s, ∀ a, E a s ↔ a = v) →
    ¬ (∀ x y, GraphIso E C x y → x = y) := by sorry
end OMA.S_mo_419778
