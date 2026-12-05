import OMAStatements.S_mo_277190

open OMA.S_mo_277190 Matrix Polynomial
open scoped Polynomial ComplexOrder

private lemma cp_blk {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (fromBlocks 0 A B 0).charpoly = (A * B).charpoly.comp (X ^ 2) := by
  refine mul_right_cancel₀ (pow_ne_zero n (X_ne_zero : (X : ℂ[X]) ≠ 0)) (Polynomial.funext fun t => ?_)
  let S := Matrix.scalar (Fin n) t
  have h1 : Matrix.scalar (Fin n ⊕ Fin n) t - fromBlocks 0 A B 0 = fromBlocks S (-A) (-B) S := by
    ext (i | i) (j | j) <;> simp [S, Matrix.scalar_apply, diagonal_apply, fromBlocks]
  have h2 : fromBlocks S (-A) (-B) S * fromBlocks S 0 B 1 = fromBlocks (Matrix.scalar (Fin n) (t ^ 2) - A * B) (-A) 0 S := by
    rw [fromBlocks_multiply]; congr 1 <;> simp [S, sq, map_mul, sub_eq_add_neg]
    ext i j; simp [diagonal_mul, mul_diagonal, mul_comm]
  have hd := congrArg det h2
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, mul_one, det_fromBlocks_zero₂₁] at hd
  simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_charpoly, h1]
  simpa [S, Matrix.scalar_apply] using hd

theorem OMA.solution : type_of% @OMA.S_mo_277190.main := by
  refine ⟨fun n M => ?_, !![1, 1; 0, 1], ?_, ?_⟩
  · let h := posSemidef_self_mul_conjTranspose M
    rw [dilation, cp_blk, h.isHermitian.charpoly_eq, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hs : (singular M i : ℂ) ^ 2 = (h.isHermitian.eigenvalues i : ℂ) := mod_cast Real.sq_sqrt (h.eigenvalues_nonneg i)
    simp only [sub_comp, X_comp, C_comp]; change X ^ 2 - C (h.isHermitian.eigenvalues i : ℂ) = _
    rw [← hs, map_pow]; ring
  · rw [charpoly_fin_two]; norm_num [trace_fin_two, det_fin_two]; simp only [C_ofNat]; ring
  · have hq : (dilation !![1, 1; 0, 1]).charpoly = X ^ 4 - 3 * X ^ 2 + 1 := by
      rw [dilation, cp_blk, show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = !![2, 1; 1, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two], charpoly_fin_two]
      norm_num [trace_fin_two, det_fin_two, add_comp, sub_comp, mul_comp, pow_comp]; simp only [C_ofNat]; ring
    rw [hq, separable_def]
    refine ⟨C (1 / 10 : ℂ) * (10 - 12 * X ^ 2), C (1 / 10 : ℂ) * (3 * X ^ 3 - 7 * X), ?_⟩
    rw [show derivative (X ^ 4 - 3 * X ^ 2 + 1 : ℂ[X]) = 4 * X ^ 3 - 6 * X by simp [derivative_pow, C_ofNat]; ring]
    trans C (1 / 10 : ℂ) * 10
    · ring
    · trans C ((1 / 10 : ℂ) * 10)
      · rw [map_mul, C_ofNat]
      · norm_num
