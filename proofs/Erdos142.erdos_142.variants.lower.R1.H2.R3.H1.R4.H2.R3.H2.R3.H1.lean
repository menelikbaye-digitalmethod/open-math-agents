import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3.H1 := by
  intro A B x N hA hB hx hexp
  have hxB : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx (by linarith)
  have h4le : (4 : ℝ) ≤ max A 4 * x ^ B := by
    have hm : (4 : ℝ) ≤ max A 4 := le_max_right A 4
    nlinarith
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (50 : ℝ) ≤ Real.exp 4 := by
    have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have hsq : (7.38 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((Real.exp 1) ^ 2)]
  have h50R : (50 : ℝ) ≤ (N : ℝ) := le_trans (he4.trans (Real.exp_le_exp.mpr h4le)) hexp
  exact_mod_cast h50R
