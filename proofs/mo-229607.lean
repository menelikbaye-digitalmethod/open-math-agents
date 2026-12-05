import OMAStatements.S_mo_229607

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_229607.main := by
  intro F h0 hF
  have c0 : coeff 0 F = 0 := by simpa using h0
  have c1 := congrArg (coeff 1) hF
  have c2 := congrArg (coeff 2) hF
  have c3 := congrArg (coeff 3) hF
  have c4 := congrArg (coeff 4) hF
  have c5 := congrArg (coeff 5) hF
  have c6 := congrArg (coeff 6) hF
  simp [pow_succ, coeff_X, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, c0]
    at c1 c2 c3 c4 c5 c6
  norm_num at c1
  norm_num [c1] at c2
  norm_num [c1, c2] at c3
  norm_num [c1, c2, c3] at c4
  norm_num [c1, c2, c3, c4] at c5
  norm_num [c1, c2, c3, c4, c5] at c6
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try (intro n h₁ h₂; interval_cases n)
  all_goals norm_num [Nat.factorial, c1, c2, c3, c4, c5, c6]
