import OMAStatements.S_oeis_a142240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a142240.main := by
  intro n hn
  unfold OMA.S_oeis_a142240.a
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Nat.le_add_right 2 _)
