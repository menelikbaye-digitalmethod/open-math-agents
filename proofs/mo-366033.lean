import OMAStatements.S_mo_366033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366033.main := by
  intro n k K _ c
  have := Finset.card_filter_add_card_filter_not (s := c) (· ∈ K.faces)
  have : c.card = n.choose (k + 1) := by simp [c]
  omega
