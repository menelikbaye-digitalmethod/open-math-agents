import OMAStatements.S_mo_509987

open Complex ModularForm Function OMA.S_mo_509987
open UpperHalfPlane (upperHalfPlaneSet)

private theorem im_xy (x y : ℝ) : (atXY x y).im = y := by simp [atXY]

private theorem qp (y : ℝ) : Periodic.qParam 1 (atXY 0 y) =
    (Real.exp (-2 * Real.pi * y) : ℂ) := by
  rw [Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  simp [atXY, mul_assoc, mul_left_comm Complex.I, I_mul_I]

private theorem factor_im (y : ℝ) (hy : 0 < y) (n : ℕ) :
    ‖1 - eta_q n (atXY 0 y)‖ = 1 - Real.exp (-2 * Real.pi * y) ^ (n+1) := by
  have hlt : Real.exp (-2 * Real.pi * y) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [mul_pos Real.pi_pos hy]
  have hn : 0 ≤ 1 - Real.exp (-2 * Real.pi * y) ^ (n+1) := by
    exact sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hlt.le)
  unfold eta_q
  rw [qp]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg hn]

private theorem prodNorm (z : ℂ) (hz : 0 < z.im) :
    Multipliable (fun n => ‖1 - eta_q n z‖) :=
  (multipliable_one_sub_pow (Periodic.norm_qParam_lt_one (by norm_num) hz)).norm

private theorem etanorm (z : ℂ) (hz : 0 < z.im) :
    ‖ModularForm.eta z‖ = Real.exp (-2 * Real.pi * z.im / 24) * ∏' n, ‖1 - eta_q n z‖ := by
  rw [ModularForm.eta, norm_mul, Periodic.norm_qParam,
    (multipliable_one_sub_pow (Periodic.norm_qParam_lt_one (by norm_num) hz)).norm_tprod]

private theorem normProd_le (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (h : ∀ n, ‖1 - eta_q n z‖ ≤ ‖1 - eta_q n w‖) :
    (∏' n, ‖1 - eta_q n z‖) ≤ ∏' n, ‖1 - eta_q n w‖ := by
  apply le_of_tendsto_of_tendsto' (prodNorm z hz).hasProd (prodNorm w hw).hasProd
  intro s
  apply Finset.prod_le_prod
  · exact fun n _ => norm_nonneg _
  · exact fun n _ => h n

private theorem minY (y : ℝ) (hy : 0 < y) (x : ℝ) : ‖ModularForm.eta (atXY 0 y)‖ ≤ ‖ModularForm.eta (atXY x y)‖ := by
  have h0 : 0 < (atXY 0 y).im := by simpa [im_xy] using hy
  have hx : 0 < (atXY x y).im := by simpa [im_xy] using hy
  rw [etanorm _ h0, etanorm _ hx, im_xy, im_xy]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply normProd_le _ _ h0 hx
  intro n
  rw [factor_im _ hy]
  have hh := norm_sub_norm_le (1 : ℂ) (eta_q n (atXY x y))
  simpa only [norm_one, eta_q, norm_pow, Periodic.norm_qParam, im_xy, div_one] using hh

private theorem coeffMono (y₁ y₂ : ℝ) (h1 : 0 < y₁) (h12 : y₁ ≤ y₂) :
    (∏' n, ‖1 - eta_q n (atXY 0 y₁)‖) ≤ ∏' n, ‖1 - eta_q n (atXY 0 y₂)‖ := by
  have h2 := h1.trans_le h12
  apply normProd_le (atXY 0 y₁) (atXY 0 y₂) (by simpa [im_xy]) (by simpa [im_xy])
  intro n
  rw [factor_im _ h1, factor_im _ h2]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ Real.pi * (y₂-y₁) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h12)
  linarith only [h]

private theorem norm_sqrt' (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow, ← Complex.norm_cpow_real]
  congr 1
  norm_num

private theorem etaInv (y : ℝ) (hy : 0 < y) :
    ‖ModularForm.eta (atXY 0 y)‖ = ‖ModularForm.eta (atXY 0 y⁻¹)‖ / Real.sqrt y := by
  have hm : atXY 0 y ∈ upperHalfPlaneSet := by change 0 < (atXY 0 y).im; simpa [im_xy]
  have trans := eta_comp_eq_csqrt_I_inv hm
  have hinv : -1 / atXY 0 y = atXY 0 y⁻¹ := by
    have hc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    unfold atXY
    push_cast
    simp only [ofReal_zero, zero_add]
    field_simp [hc, I_ne_zero]
    simp [mul_assoc, I_mul_I]
  change ModularForm.eta (-1 / atXY 0 y) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (atXY 0 y) * ModularForm.eta (atXY 0 y)) at trans
  rw [hinv] at trans
  have h := congrArg (fun z : ℂ => ‖z‖) trans
  simp only [norm_mul, norm_inv, norm_sqrt', norm_I, Real.sqrt_one, inv_one, one_mul] at h
  have hnorm : ‖atXY 0 y‖ = y := by simp [atXY, norm_mul, abs_of_pos hy]
  rw [hnorm] at h
  exact (eq_div_iff (Real.sqrt_pos.2 hy).ne').2 (by rw [mul_comm]; exact h.symm)

theorem OMA.solution : type_of% @OMA.S_mo_509987.main := by
  constructor
  · intro y hy
    rw [← etaInv _ hy]
    exact ⟨⟨0, rfl⟩, by rintro _ ⟨x, rfl⟩; exact minY y hy x⟩
  have hI : I ∈ upperHalfPlaneSet := by simp
  have hc : 0 < lowerConstant := mul_pos (norm_pos_iff.mpr (eta_ne_zero hI)) (Real.exp_pos _)
  refine ⟨hc, ?_⟩
  intro x y hy hy1
  have hyi : 0 < y⁻¹ := inv_pos.mpr hy
  have hyi1 : 1 ≤ y⁻¹ := by rwa [le_inv_comm₀ zero_lt_one hy, inv_one]
  have hI' : atXY 0 1 = I := by simp [atXY]
  have hprod := coeffMono 1 y⁻¹ zero_lt_one hyi1
  have hconst : lowerConstant = ∏' n, ‖1 - eta_q n (atXY 0 1)‖ := by
    unfold lowerConstant
    rw [← hI', etanorm _ (by simp [im_xy]), im_xy]
    rw [mul_comm _ (Real.exp (Real.pi / 12)), ← mul_assoc, ← Real.exp_add]
    rw [show Real.pi / 12 + -2 * Real.pi * 1 / 24 = 0 by ring, Real.exp_zero, one_mul]
  rw [hconst]
  apply le_trans _ (minY y hy x)
  rw [etaInv _ hy, etanorm _ (by simpa [im_xy] using hyi), im_xy]
  have he : -2 * Real.pi * y⁻¹ / 24 = -(Real.pi / (12 * y)) := by ring
  rw [he, mul_comm (Real.exp _)]
  exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hy)).2
    (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le)
