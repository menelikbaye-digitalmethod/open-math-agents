import OMAStatements.S_mo_325899

open OMA.S_mo_325899

theorem OMA.solution : type_of% @OMA.S_mo_325899.main := by
  constructor
  · intro a b c d
    funext i
    fin_cases i <;>
      simp [transition, mVec, pVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · intro x
    simp [funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      transition, Matrix.diagonal_apply]
    intro h₀
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
