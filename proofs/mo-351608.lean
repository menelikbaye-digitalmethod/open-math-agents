import OMAStatements.S_mo_351608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 := congrArg Complex.im this
    norm_num at h2
  · have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
  · have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 := congrArg Complex.im this
    norm_num at h2
