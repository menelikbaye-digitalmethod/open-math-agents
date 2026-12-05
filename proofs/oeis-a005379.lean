import OMAStatements.S_oeis_a005379

open OMA.S_oeis_a005379 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005379.main) := by
  intro h
  have t := congrArg (coeff 34) h
  rw [show gf * ((1-X^8)*(1-X)) = gf-gf*X^1-gf*X^8+gf*X^9 by ring,mul_comm (X^2)] at t
  simp only [map_add,map_sub,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_one,gf,coeff_mk] at t
  revert t
  decide +kernel
