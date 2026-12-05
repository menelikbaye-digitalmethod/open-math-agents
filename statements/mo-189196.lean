import Mathlib

/-!
The question asks in what sense bounded distributive lattices are uniquely represented. The classical
finite case is stated here, Birkhoff's representation theorem: a finite distributive lattice is
isomorphic to the lattice of down-sets of its poset of join-irreducible elements.

Source: https://mathoverflow.net/questions/189196
-/

namespace OMA.S_mo_189196

/-- Birkhoff's representation theorem for finite distributive lattices. -/
theorem main : ∀ (α : Type) [DistribLattice α] [Fintype α] [DecidablePred (SupIrred : α → Prop)] [OrderBot α],
    Nonempty (α ≃o LowerSet {a : α // SupIrred a}) := by
  sorry

end OMA.S_mo_189196
