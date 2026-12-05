import OMAStatements.S_mo_435313

theorem OMA.solution : type_of% @OMA.S_mo_435313.main := by
  intro x y
  have hp (a : ℝ) : Real.rpow |a| (3 / 2) = (Real.sqrt |a|) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]
    norm_num
  rw [hp x, hp y]
  constructor
  · intro h
    exact ⟨Real.sqrt |x|, Real.sqrt |y|, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y), h⟩
  · rintro ⟨u, v, hu, hv, hux, hvy, h⟩
    have hu' : u = Real.sqrt |x| := by
      have h1 := Real.sq_sqrt (abs_nonneg x)
      have h2 := Real.sqrt_nonneg |x|
      nlinarith
    have hv' : v = Real.sqrt |y| := by
      have h1 := Real.sq_sqrt (abs_nonneg y)
      have h2 := Real.sqrt_nonneg |y|
      nlinarith
    simpa [hu', hv'] using h