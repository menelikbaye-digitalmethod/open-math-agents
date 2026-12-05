import OMAStatements.S_mo_463895
import Mathlib

open OMA.S_mo_463895

/-- Direct computation of the 2 by 2 matrices; the linear independence is read off entries (0,0)
and (0,1). -/
theorem OMA.solution : type_of% @OMA.S_mo_463895.main := by
  intro q
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [M] at h00 h01
    exact ⟨h00, h01⟩
