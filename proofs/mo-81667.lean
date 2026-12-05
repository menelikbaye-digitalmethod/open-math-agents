import OMAStatements.S_mo_81667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81667.main := by
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨a, b, c, d, h⟩
