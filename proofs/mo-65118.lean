import OMAStatements.S_mo_65118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  constructor
  · rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.card_set_walk_length_eq]
    unfold OMA.S_mo_65118.simplePathCount OMA.S_mo_65118.repeatedWalkCount
    rw [Finset.card_filter_add_card_filter_not, Nat.cast_id]
  · unfold OMA.S_mo_65118.simplePathCount
    symm
    apply Fintype.card_of_subtype
    intro w
    simp [SimpleGraph.mem_finsetWalkLength_iff, and_comm]
