import Mathlib

/-! # Ways in which Ω is special as a frame
Source: https://mathoverflow.net/questions/514710

A distinction is join-generation by the top element: every truth value is a
join of copies of top, but this property fails for the powerset frame on Bool.
The indexing type may be any small type.
-/
namespace OMA.S_mo_514710

def TopJoinGenerated (L : Type) [CompleteLattice L] : Prop :=
  ∀ x : L, ∃ I : Type, x = ⨆ (_ : I), (⊤ : L)

theorem main : TopJoinGenerated Prop ∧ ¬ TopJoinGenerated (Set Bool) := by
  sorry

end OMA.S_mo_514710
