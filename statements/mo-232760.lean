import Mathlib

namespace OMA.S_mo_232760

/-- Abstract notion of definability in a first-order structure. -/
structure Definability where
  IsDefinableSet : {α : Type} → Set α → Prop
  IsDefinableRel : {α β : Type} → (α → β → Prop) → Prop
  IsDefinableFun : {α β : Type} → (α → β) → Prop
  definable_range : ∀ {α β : Type} (f : α → β), IsDefinableFun f → IsDefinableSet (Set.range f)
  definable_kernel : ∀ {X Y : Type} (φ : X → Y → Prop),
    IsDefinableRel φ → IsDefinableRel (fun y₁ y₂ => ∀ x, φ x y₁ ↔ φ x y₂)
  definable_exists_preimage : ∀ {X Y Z : Type} (f : Y → Z) (φ : X → Y → Prop),
    IsDefinableFun f → IsDefinableRel φ → IsDefinableRel (fun x z => ∃ y, f y = z ∧ φ x y)

/-- Uniform elimination of imaginaries: every definable equivalence relation is the kernel
of a definable function. -/
def UniformEI (D : Definability) : Prop :=
  ∀ {Y : Type} (E : Y → Y → Prop),
    Equivalence E →
    D.IsDefinableRel E →
    ∃ (Z : Type) (f : Y → Z),
      D.IsDefinableFun f ∧
      (∀ a b, E a b ↔ f a = f b)

/-- The corrected uniform quotient principle: for every definable formula `φ(x,y)` there is
a definable set `Z` and a definable formula `θ(x,z)` such that for every `y` there is a unique
`z ∈ Z` with `φ(x,y) ↔ θ(x,z)` for all `x`. -/
def UniformQuotientPrinciple (D : Definability) : Prop :=
  ∀ {X Y : Type} (φ : X → Y → Prop),
    D.IsDefinableRel φ →
    ∃ (Z : Type) (Zdef : Set Z) (θ : X → Z → Prop),
      D.IsDefinableSet Zdef ∧
      D.IsDefinableRel θ ∧
      ∀ y : Y, ∃! z : Z, z ∈ Zdef ∧ ∀ x : X, φ x y ↔ θ x z

/-- Uniform elimination of imaginaries implies the corrected uniform quotient principle. -/
theorem main : ∀ (D : Definability), UniformEI D → UniformQuotientPrinciple D := by
  sorry

end OMA.S_mo_232760
