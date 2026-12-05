import OMAStatements.S_mo_487522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487522.main := by
  rw [show ((1728 : ℂ) - 1729)⁻¹ = -1 by norm_num]
  exact isIntegral_one.neg
