import OMAStatements.S_mo_454834


theorem OMA.solution : type_of% @OMA.S_mo_454834.main := by
  intro a b c d h
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra! hxab
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb] at h
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    by_contra! hxcd
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    simp [hc, hd] at h
  have rowNorm (x y : ℝ) :
      ‖(x : ℂ) * Complex.I + y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [add_comm, Complex.norm_add_mul_I, add_comm]
  rw [norm_div, rowNorm, rowNorm, Real.sqrt_div hcd.le]
  field_simp [(Real.sqrt_pos.2 hab).ne', (Real.sqrt_pos.2 hcd).ne']
