import OMAStatements.S_mo_233720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233720.main := by
  intro E F _ _ _ _ d ψ η horth
  constructor
  · rw [norm_add_sq_real, horth]
    ring
  · intro hzero
    rw [hzero, add_zero]
