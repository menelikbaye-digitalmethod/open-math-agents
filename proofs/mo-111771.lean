import OMAStatements.S_mo_111771

-- Original orbit bound by @ivillar; statement by @etaubman, citing Will Sawin.
-- Count the ambient function space directly using Nat.card_fun.
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_111771.main := by
  refine ⟨fun k l => 2 ^ (k * l), ?_⟩
  intro G _ _ H k l _ _ hG
  rw [MulAction.index_stabilizer]
  simpa [Set, Nat.card_fun, Nat.card_eq_fintype_card, hG] using
    Set.ncard_le_card (MulAction.orbit (MulAut G) (H : Set G))
