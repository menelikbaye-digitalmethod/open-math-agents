import OMAStatements.S_mo_461266
import Mathlib

open OMA.S_mo_461266

theorem OMA.solution : type_of% @OMA.S_mo_461266.main := by
  intro n V _ _ a ha
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [liftOp, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply]
    apply Finset.sum_comm
  · intro W _ _ f u
    constructor <;> funext j <;> simp [liftOp]
  · intro u hu
    funext i
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : a j i = 0
    · simp [Matrix.conjTranspose_apply, hz]
    · have h := (ha j i hz).1
      have hj : u j = 0 := by
        by_contra hn
        have := (hu j hn).1
        omega
      simp [hj]
