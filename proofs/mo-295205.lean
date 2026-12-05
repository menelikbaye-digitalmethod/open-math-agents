import OMAStatements.S_mo_295205
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_295205.main := by
  intro K _ n hn A B C D hA hB hC hD h
  obtain ⟨t,u,v,hu,hv,ha,hd⟩ := h
  refine ⟨Matrix.vecMulVec u v, ?_, Matrix.rank_vecMulVec_le u v, ?_⟩
  · obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hh
      exact hu (funext hh)
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    intro he
    exact mul_ne_zero hi hj (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) he)
  · rw [sub_eq_zero, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, ha, hd, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
