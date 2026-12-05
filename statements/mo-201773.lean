import Mathlib

/-! Source: https://mathoverflow.net/questions/201773 -/

namespace OMA.S_mo_201773

/-- In a Noetherian space, a connected component is irreducible precisely
when it is one of the irreducible components and that component meets no
other irreducible component. This applies to varieties in the Zariski topology. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] (x : X),
    IsIrreducible (connectedComponent x) ↔
      ∃ Z ∈ irreducibleComponents X, x ∈ Z ∧
        ∀ W ∈ irreducibleComponents X, W ≠ Z → Disjoint W Z := by sorry

end OMA.S_mo_201773
