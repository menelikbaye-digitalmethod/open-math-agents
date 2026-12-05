import OMAStatements.S_mo_478522

open Matrix OMA.S_mo_478522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478522.main) := fun h => by
  let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 5 / 8; 0, 1, 3 / 4; 5 / 8, 3 / 4, 1]
  have hp : C.PosDef := PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v hv => by
    simp [mulVec, dotProduct, Fin.sum_univ_three, C]; by_contra! h
    have h2 : v 2 = 0 := by by_contra hh; nlinarith [sq_nonneg (v 0 + 5 / 8 * v 2), sq_nonneg (v 1 + 3 / 4 * v 2), sq_pos_of_ne_zero hh]
    rw [h2] at h
    have h0 : v 0 = 0 := by by_contra hh; nlinarith [sq_pos_of_ne_zero hh, sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by by_contra hh; nlinarith [sq_pos_of_ne_zero hh, sq_nonneg (v 0)]
    exact hv (by ext i; fin_cases i <;> assumption)
  have hc := h 3 C (by ext i j; fin_cases i <;> fin_cases j <;> rfl) hp
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [C]) (fun i => by fin_cases i <;> rfl)
  let x : Fin 3 → ℝ := ![1 / 5, 1 / 5, 3 / 5]; let y : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
  have hm := hc.2 (⟨fun i => by fin_cases i <;> norm_num [x], by norm_num [x, Fin.sum_univ_three, Matrix.cons_val_two]⟩ : x ∈ simplex 3)
    (⟨fun i => by fin_cases i <;> norm_num [y], by norm_num [y, Fin.sum_univ_three, Matrix.cons_val_two]⟩ : y ∈ simplex 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [entropy, C, x, y, Fin.sum_univ_three, Pi.add_apply, Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul] at hm
  have he := Real.log_lt_log (by norm_num : 0 < (23 / 40 : ℝ) * (13 / 20) * (7 / 8) ^ 3 * (21 / 40) ^ 2 * (11 / 20) ^ 2 * (3 / 4))
    (by norm_num : (23 / 40 : ℝ) * (13 / 20) * (7 / 8) ^ 3 * (21 / 40) ^ 2 * (11 / 20) ^ 2 * (3 / 4) < (11 / 20) ^ 3 * (3 / 5) ^ 3 * (13 / 16) ^ 4)
  simp (disch := norm_num) only [Real.log_mul, Real.log_pow] at he; norm_num at he; linarith
