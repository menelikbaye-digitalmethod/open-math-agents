import OMAReductions.R_oeis_a146304_R1

-- Step oeis-a146304.R1.H1: hypothesis H1 of reduction oeis-a146304.R1

/-! IsBigO.of_bound with the given constant, eventually for n >= N. -/

theorem OMA.solution : OMA.R_oeis_a146304_R1.H1 := by
  rintro ⟨C, N, h⟩
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact_mod_cast h n hn
