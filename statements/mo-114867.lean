import Mathlib.Topology.Basic
import Mathlib.Topology.Sets.Closeds

open Set TopologicalSpace

namespace OMA.S_mo_114867

def IsIrreducibleSubset {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ F₁ F₂ : Set X,
    IsClosed F₁ → IsClosed F₂ →
    A ⊆ F₁ ∪ F₂ → A ⊆ F₁ ∨ A ⊆ F₂

theorem main : ∀ {X : Type*} [TopologicalSpace X] (A : Set X),
    IsIrreducibleSubset A ↔
      ∀ U V : Set X,
        IsOpen U → IsOpen V →
        (A ∩ U).Nonempty → (A ∩ V).Nonempty →
        (A ∩ U ∩ V).Nonempty := by
  sorry

end OMA.S_mo_114867
