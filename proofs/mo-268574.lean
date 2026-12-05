import OMAStatements.S_mo_268574

/-!
# mo-268574: no bound on the shortest null vector in terms of the signature

Take `p = 1`, `q = 2`, `J = diag(1, -1, -1)` (determinant `1`) and, for `t ≥ 1`,
`A_t = diag(t⁻², t, t)` (positive definite, determinant `1`). A nonzero integer null vector
`v = (x, y, z)` has `x² = y² + z²`, so `x ≠ 0` and `x² ≥ 1`. Then
`(v, v)_{A_t} = x²/t² + t (y² + z²) = x² (t⁻² + t) ≥ t`. Taking `t > B(1, 2)` contradicts any
proposed bound `B`.
-/

namespace Sol268574

open OMA.S_mo_268574 Matrix

lemma signature_one_two_det : (signatureMatrix 1 2).det = 1 := by
  simp [signatureMatrix, det_diagonal, Fin.prod_univ_three]

lemma qf_diagonal (d : Fin 3 → ℝ) (v : Fin 3 → ℤ) :
    qf (diagonal d) v = d 0 * (v 0 : ℝ) ^ 2 + d 1 * (v 1 : ℝ) ^ 2 + d 2 * (v 2 : ℝ) ^ 2 := by
  simp only [qf, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  ring

lemma signature_eq : signatureMatrix 1 2 = diagonal ![1, -1, -1] := by
  unfold signatureMatrix
  congr 1
  funext i
  fin_cases i <;> simp

end Sol268574

open Sol268574 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268574.main) := by
  rintro ⟨B, hB⟩
  set t : ℝ := max (B 1 2) 0 + 1 with ht
  have ht1 : 1 ≤ t := by
    have := le_max_right (B 1 2) 0
    linarith
  have htpos : 0 < t := by linarith
  have htB : B 1 2 < t := by
    have := le_max_left (B 1 2) 0
    linarith
  have hpd : (Matrix.diagonal ![t⁻¹ ^ 2, t, t]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [htpos]
  have hdet : (Matrix.diagonal ![t⁻¹ ^ 2, t, t]).det = 1 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
    field_simp
  obtain ⟨v, hv0, hnull, hle⟩ :=
    hB 1 2 le_rfl (by norm_num) signature_one_two_det _ hpd hdet
  rw [signature_eq] at hnull
  have hnull' := hnull
  rw [qf_diagonal] at hnull'
  rw [qf_diagonal] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul, neg_one_mul] at hnull' hle
  -- the first coordinate is nonzero
  have hx : (v 0 : ℝ) ≠ 0 := by
    intro hx0
    apply hv0
    have h12 : (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (v 1 : ℝ), sq_nonneg (v 2 : ℝ)]
    have h1 : (v 1 : ℝ) = 0 := by nlinarith [sq_nonneg (v 1 : ℝ), sq_nonneg (v 2 : ℝ)]
    have h2 : (v 2 : ℝ) = 0 := by nlinarith [sq_nonneg (v 1 : ℝ), sq_nonneg (v 2 : ℝ)]
    funext i
    fin_cases i
    · exact_mod_cast hx0
    · exact_mod_cast h1
    · exact_mod_cast h2
  have hx1 : (1 : ℝ) ≤ (v 0 : ℝ) ^ 2 := by
    have hz : v 0 ≠ 0 := by exact_mod_cast hx
    have : (1 : ℤ) ≤ v 0 ^ 2 := by
      have := pow_pos (abs_pos.mpr hz) 2
      rw [sq_abs] at this
      omega
    exact_mod_cast this
  have hyz : (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 = (v 0 : ℝ) ^ 2 := by linarith
  have hq : t * (v 0 : ℝ) ^ 2 ≤ t⁻¹ ^ 2 * (v 0 : ℝ) ^ 2 + t * (v 1 : ℝ) ^ 2 + t * (v 2 : ℝ) ^ 2 := by
    have : 0 ≤ t⁻¹ ^ 2 * (v 0 : ℝ) ^ 2 := by positivity
    nlinarith
  nlinarith
