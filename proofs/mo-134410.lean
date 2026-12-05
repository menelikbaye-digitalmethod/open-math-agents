import OMAStatements.S_mo_134410

open OMA.S_mo_134410 Matrix

private lemma rot (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : b < t) :
    ∃ R : Two, R * Rᵀ = 1 ∧ (∀ i, |R i i| < 1) ∧
      Polynomial.X ∣ ((diagTwo a b) ^ 2 + t • (R * diagTwo a b + diagTwo a b * Rᵀ)).charpoly := by
  let r := (t * (a - b) - a * b) / (t * (a + b))
  have hp : 0 < t * (a + b) := mul_pos (hb.trans ht) (add_pos ha hb)
  have hlo : -1 < r := (lt_div_iff₀ hp).2 (by nlinarith [mul_pos ha (show 0 < 2 * t - b by linarith)])
  have hhi : r < 1 := (div_lt_iff₀ hp).2 (by nlinarith [mul_pos hb (show 0 < 2 * t + a by linarith)])
  let s := √(1 - r ^ 2)
  have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.2 hhi) (show 0 < 1 + r by linarith)])
  have hr : a * b + t * (a + b) * r = t * (a - b) := by dsimp [r]; field_simp [(hb.trans ht).ne', (add_pos ha hb).ne']; ring
  let R : Two := !![r, -s; s, r]
  refine ⟨R, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [R, mul_apply, Fin.sum_univ_two, one_apply] <;> nlinarith [hs],
    fun i => by fin_cases i <;> simpa [R] using abs_lt.2 ⟨hlo, hhi⟩, ?_⟩
  let H := (diagTwo a b) ^ 2 + t • (R * diagTwo a b + diagTwo a b * Rᵀ)
  have hd : H.det = 0 := by
    rw [det_fin_two]; simp only [H, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    norm_num [R, diagTwo]; linear_combination -(t * (a - b)) ^ 2 * hs + (a * b + t * (a + b) * r + t * (a - b)) * hr
  rw [show ((diagTwo a b) ^ 2 + _) = H from rfl, charpoly_fin_two, hd, map_zero, add_zero]
  exact ⟨Polynomial.X - Polynomial.C H.trace, by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_134410.main := by
  intro a b c d ha hb hc hd t ht
  obtain ⟨R, hR, dR, vR⟩ := rot a b t ha hb (by linarith)
  obtain ⟨S, hS, dS, vS⟩ := rot c d t hc hd (by linarith)
  refine ⟨joinBlocks R S, by simp [joinBlocks, fromBlocks_transpose, fromBlocks_multiply, hR, hS],
    by rintro (i | i); exacts [dR i, dS i], ?_⟩
  simpa only [joinBlocks, sq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul,
    transpose_zero, mul_zero, zero_mul, add_zero, zero_add, smul_zero, charpoly_fromBlocks_zero₁₂] using mul_dvd_mul vR vS
