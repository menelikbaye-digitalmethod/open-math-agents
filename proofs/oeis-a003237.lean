import OMAStatements.S_oeis_a003237

open OMA.S_oeis_a003237 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003237.main) := by
  intro h
  rw [← map_ofNat (C : ℤ →+* PowerSeries ℤ) 2, ← map_ofNat (C : ℤ →+* PowerSeries ℤ) 3] at h
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc, ← pow_succ'] at h
  have shift (f : PowerSeries ℤ) : coeff 12 (f * X) = coeff 11 f := coeff_succ_mul_X 11 f
  have h12 := congrArg (coeff 12) h
  simp only [map_add, map_sub, shift, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_X, coeff_X_pow] at h12
  norm_num [show a 13 = 366 by decide, show a 12 = 204 by decide,
    show a 11 = 110 by decide, show a 8 = 19 by decide] at h12
