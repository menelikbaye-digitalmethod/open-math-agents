import OMAStatements.S_arxiv_1901_05276

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_05276.main := by
  intro lam z hlam hz
  have hzn : (2 : ℝ) ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hzpos : (0 : ℝ) < ‖z‖ := by linarith
  set w : ℂ := Complex.exp (-z) / z with hw
  have hE : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by
    rw [Complex.norm_exp]; simp
  have he2 : Real.exp (-z.re) ≤ 1 / 7 := by
    have h1 : Real.exp (-z.re) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (7 : ℝ) < Real.exp 2 := by
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 := Real.exp_one_gt_d9
      rw [h3]; nlinarith
    have h5 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    have h6 : (Real.exp 2)⁻¹ ≤ 1 / 7 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2.le
    linarith
  have hwn : ‖w‖ * ‖z‖ = Real.exp (-z.re) := by
    rw [hw, norm_div, hE]; field_simp
  have hw1 : ‖w‖ ≤ 1 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have hb : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
  have hprod : ‖z * (Complex.exp w - 1)‖ ≤ 2 / 7 := by
    rw [norm_mul]
    have h0 : ‖z‖ * ‖Complex.exp w - 1‖ ≤ ‖z‖ * (2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left hb hzpos.le
    nlinarith
  have hre : -(2 / 7 : ℝ) ≤ (z * (Complex.exp w - 1)).re := by
    have h1 := Complex.abs_re_le_norm (z * (Complex.exp w - 1))
    have h2 := neg_abs_le (z * (Complex.exp w - 1)).re
    linarith
  have hf : (OMA.S_arxiv_1901_05276.f lam z).re
      = lam * (z.re + (z * (Complex.exp w - 1)).re) := by
    have : OMA.S_arxiv_1901_05276.f lam z = (lam : ℂ) * (z + z * (Complex.exp w - 1)) := by
      unfold OMA.S_arxiv_1901_05276.f; rw [← hw]; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re]
  rw [hf]
  nlinarith
