import OMAStatements.S_mse_3754342

open OMA.S_mse_3754342 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3754342.main) := by
  intro h
  have f n : ⌊(10 : ℝ)^n⌋ = 10^n := by exact_mod_cast Int.floor_intCast (R := ℝ) (10^n)
  have d n : denominator 2 2 n = 2 := by
    induction n <;> norm_num [denominator, decimalDigit, f, *]
    simp [Int.pow_succ]
  obtain ⟨L, hL, hi⟩ := h 2 2 (by decide) (by decide)
  exact hi ⟨1, (tendsto_nhds_unique hL (by
    convert tendsto_const_nhds (x := ((1 : ℚ) : ℝ)) using 1
    ext n; norm_num [quotient,d])).symm⟩
