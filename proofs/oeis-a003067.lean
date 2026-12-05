import OMAStatements.S_oeis_a003067

open OMA.S_oeis_a003067 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a003067.main := fun h => by
  have hc := congrArg (coeff 20) h
  rw [show ∀ f : ℚ⟦X⟧, f * (X - 1) ^ 2 = f * X ^ 2 - f * X ^ 1 - f * X ^ 1 + f from fun f => by ring, ← map_ofNat C 2] at hc
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C] at hc
  norm_num [a, st, round_eq] at hc
