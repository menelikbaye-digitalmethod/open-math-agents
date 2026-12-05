import Mathlib

namespace OMA.S_mo_308953

/-- A zero set in the ambient space. -/
def ZeroSet {X : Type} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∃ g : X → ℝ, Continuous g ∧ Z = {x | g x = 0}

/-- MO 308953. On each component slice of A, every continuous real-valued
function taking only zero and one is constant exactly when the slice cannot be
covered by two disjoint ambient zero sets that both meet it. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] (A : Set X),
      (∀ (x : X) (f : X → ℝ), Continuous f →
        (∀ y ∈ A ∩ connectedComponent x, f y = 0 ∨ f y = 1) →
        ∀ y ∈ A ∩ connectedComponent x, ∀ z ∈ A ∩ connectedComponent x, f y = f z) ↔
      (∀ (x : X) (U V : Set X), ZeroSet U → ZeroSet V → Disjoint U V →
        A ∩ connectedComponent x ⊆ U ∪ V →
        A ∩ connectedComponent x ⊆ U ∨ A ∩ connectedComponent x ⊆ V) := by sorry

end OMA.S_mo_308953
