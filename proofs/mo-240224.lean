import OMAStatements.S_mo_240224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240224.main := by
  intro K _ μ
  refine ⟨μ.toAddMonoidHom + μ.toAddMonoidHom, ?_, ?_⟩
  · intro x
    simp [two_mul]
  · norm_num
