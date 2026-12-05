import OMAStatements.S_arxiv_2208_12912

/-!
For `R ∈ SO(3)` the adjugate of `R` is `Rᵀ`, i.e. every entry of `R` equals its cofactor; this gives
`R (x × y) = (R x) × (R y)`. Together with `R Rᵀ = 1` and `a ⬝ Rᵀ v = (R a) ⬝ v` the formula follows.
-/

namespace A220812912

open Matrix

theorem cross_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) (hdet : R.det = 1)
    (x y : Fin 3 → ℝ) : R *ᵥ (x ⨯₃ y) = (R *ᵥ x) ⨯₃ (R *ᵥ y) := by
  have hadj : R.adjugate = Rᵀ := by
    have h := Matrix.mul_adjugate R
    rw [hdet, one_smul] at h
    calc R.adjugate = (Rᵀ * R) * R.adjugate := by rw [hR, Matrix.one_mul]
      _ = Rᵀ * (R * R.adjugate) := Matrix.mul_assoc _ _ _
      _ = Rᵀ := by rw [h, Matrix.mul_one]
  rw [Matrix.adjugate_fin_three] at hadj
  have e00 := congrFun (congrFun hadj 0) 0
  have e01 := congrFun (congrFun hadj 0) 1
  have e02 := congrFun (congrFun hadj 0) 2
  have e10 := congrFun (congrFun hadj 1) 0
  have e11 := congrFun (congrFun hadj 1) 1
  have e12 := congrFun (congrFun hadj 1) 2
  have e20 := congrFun (congrFun hadj 2) 0
  have e21 := congrFun (congrFun hadj 2) 1
  have e22 := congrFun (congrFun hadj 2) 2
  simp [Matrix.transpose_apply] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (-(x 1 * y 2 - x 2 * y 1)) * e00 + (-(x 2 * y 0 - x 0 * y 2)) * e10
      + (-(x 0 * y 1 - x 1 * y 0)) * e20
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (-(x 1 * y 2 - x 2 * y 1)) * e01 + (-(x 2 * y 0 - x 0 * y 2)) * e11
      + (-(x 0 * y 1 - x 1 * y 0)) * e21
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (-(x 1 * y 2 - x 2 * y 1)) * e02 + (-(x 2 * y 0 - x 0 * y 2)) * e12
      + (-(x 0 * y 1 - x 1 * y 0)) * e22

end A220812912

open Matrix OMA.S_arxiv_2208_12912 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12912.main := by
  intro R hR a ha θ v
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR
  obtain ⟨hO, hdet⟩ := hR
  have hRtR : Rᵀ * R = 1 := mul_eq_one_comm.mp hO
  have hc := A220812912.cross_mulVec R hRtR hdet a (Rᵀ *ᵥ v)
  have hv : R *ᵥ (Rᵀ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  have hd : a ⬝ᵥ (Rᵀ *ᵥ v) = (R *ᵥ a) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold rotate
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hc, hv, hd]
