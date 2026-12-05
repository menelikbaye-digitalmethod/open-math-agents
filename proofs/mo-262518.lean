import OMAStatements.S_mo_262518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262518.main := by
  intro h
  apply h !![1, 0; 0, 1] !![2, 0; 0, 1] !![1, 1; 0, 1]
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    simp [OMA.S_mo_262518.M, Matrix.det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e00 := congrFun (congrFun hg 0) 0
    have e01 := congrFun (congrFun hg 0) 1
    have e11 := congrFun (congrFun hg 1) 1
    simp [Fin.sum_univ_three] at e00 e01 e11
    intro i
    fin_cases i <;> simp <;> linarith
