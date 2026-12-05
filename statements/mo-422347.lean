import Mathlib

/-! # Continuous analogue for Szpilrajn Theorem: complete preorder extends a continuous preorder
Source: https://mathoverflow.net/questions/422347

A sufficient topological condition is discreteness. We preserve both weak and strict comparisons.
-/
namespace OMA.S_mo_422347

theorem main : ∀ (X : Type*) [Nonempty X] [TopologicalSpace X] [DiscreteTopology X] [Preorder X],
    ∃ s : X → X → Prop, IsPreorder X s ∧ (∀ x y, s x y ∨ s y x) ∧
      (∀ x y : X, x ≤ y → s x y) ∧ (∀ x y : X, x < y → ¬ s y x) ∧
      IsClopen {p : X × X | s p.1 p.2} := by sorry

end OMA.S_mo_422347
