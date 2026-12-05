import OMAStatements.S_mo_161803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161803.main := by
  constructor
  · unfold Nat.Perfect; exact ⟨by decide, by norm_num⟩
  · unfold Nat.Perfect; exact ⟨by decide, by norm_num⟩
