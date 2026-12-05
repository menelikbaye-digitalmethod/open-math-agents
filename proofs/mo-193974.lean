import OMAStatements.S_mo_193974

-- Credit: @faddat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193974.main) := by
  intro h
  have h5 : Real.cos (Real.pi / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have e1 : Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) = (1 + √5) / 4 := by
    rw [← h5, ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    ring
  have e2 : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = (√5 - 1) / 4 := by
    have : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = Real.cos (2 * (Real.pi / 5)) := by
      rw [← Real.cos_pi_div_two_sub]
      congr 1
      push_cast
      ring
    rw [this, Real.cos_two_mul, h5]
    nlinarith [hs5]
  have key := h (1 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ⟨1, -1, 1 / 2, Or.inl one_ne_zero, by
      rw [e1, e2]
      push_cast
      ring⟩
  norm_num at key
