import OMAStatements.S_mo_321384

open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_321384

open OMA.S_mo_321384

def original : Matrix (Fin 3) (Fin 3) ℝ := !![4, 1, 0; 0, 0, 1; 1, 0, 0]

def scaling : Fin 3 → ℝ := ![2, 1, 4]

noncomputable def improved : Matrix (Fin 3) (Fin 3) ℝ := !![4, 1/2, 0; 0, 0, 4; 1/2, 0, 0]

lemma vecCons_two {α : Type*} (a : α) (v : Fin 2 → α) :
    Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl

lemma scaling_nonzero (i : Fin 3) : scaling i ≠ 0 := by
  fin_cases i <;> norm_num [scaling]

lemma improved_eq : diagonalSimilarity original scaling = improved := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonalSimilarity, original, scaling, improved]

lemma frobenius_min (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) :
    frobeniusSq original ≤ frobeniusSq (diagonalSimilarity original d) := by
  let a := (d 1 / d 0) ^ 2
  let b := (d 2 / d 1) ^ 2
  let c := (d 0 / d 2) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  have hp : a * b * c = 1 := by
    dsimp [a, b, c]
    field_simp [hd]
  have ham := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc, hp, Real.one_rpow] at ham
  have hf : frobeniusSq (diagonalSimilarity original d) = 16 + a + b + c := by
    norm_num [frobeniusSq, diagonalSimilarity, original, Fin.sum_univ_three, vecCons_two, hd, a, b, c]
  rw [hf]
  norm_num [frobeniusSq, original, Fin.sum_univ_three, vecCons_two]
  linarith

lemma original_lower : (103 : ℝ) / 25 ≤ ‖original‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he : ‖e‖ ^ 2 = 1 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, e, Fin.sum_univ_three, vecCons_two]
  have he1 : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) original e‖ := by
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      norm_num [e, original, Fin.sum_univ_three, vecCons_two, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct]
    _ ≤ _ := by simpa [he1] using (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) original).le_opNorm e

lemma improved_upper : ‖improved‖ ≤ (41 : ℝ) / 10 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro e
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_three, vecCons_two, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, improved]
  nlinarith only [sq_nonneg (e.ofLp 0 / 2 - 4 * e.ofLp 1),
    sq_nonneg (e.ofLp 0), sq_nonneg (e.ofLp 1), sq_nonneg (e.ofLp 2)]

lemma similarity_smul (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    diagonalSimilarity (r • A) d = r • diagonalSimilarity A d := by
  ext i j
  simp [diagonalSimilarity, mul_assoc]

lemma frobenius_smul (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusSq (r • A) = r ^ 2 * frobeniusSq A := by
  simp [frobeniusSq, mul_pow, Finset.mul_sum]

end OMA.P_mo_321384

open OMA.S_mo_321384 OMA.P_mo_321384

theorem OMA.solution : type_of% @OMA.S_mo_321384.main := by
  intro C hC
  let r : ℝ := 100 * (C + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r • original, scaling, scaling_nonzero, ?_, ?_⟩
  · intro d hd
    rw [similarity_smul, frobenius_smul, frobenius_smul]
    exact mul_le_mul_of_nonneg_left (frobenius_min d hd) (sq_nonneg _)
  · rw [similarity_smul, improved_eq, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hlow := mul_le_mul_of_nonneg_left original_lower hr.le
    have hupp := mul_le_mul_of_nonneg_left improved_upper hr.le
    dsimp [r] at *
    linarith
