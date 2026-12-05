import OMAStatements.S_mo_309114

namespace MO309114Proof

open Matrix

theorem main_proof : type_of% @OMA.S_mo_309114.main := by
  intro h
  have key := h 2 !![1, 0; 0, 2] !![2, 1; 1, 2]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by
      intro v
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by
      intro v
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)])
  have hq : ∀ v : Fin 2 → ℝ,
      0 ≤ v ⬝ᵥ ((!![1, 0; 0, 2] * !![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
    intro v
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (3 * v 0 + 8 * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hs := congrFun (congrFun (key.mp hq) 0) 1
  simp [mul_apply, Fin.sum_univ_two, transpose_apply] at hs

end MO309114Proof

theorem OMA.solution : type_of% @OMA.S_mo_309114.main := MO309114Proof.main_proof
