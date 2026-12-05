import OMAStatements.S_oeis_a279498

/-! Shortening of the A279498 disproof: compare the coefficient of X^10 in the
generating-function identity with the recurrence at n = 10. -/

open OMA.S_oeis_a279498 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279498.main) := fun ⟨r, h⟩ => by
  have h := congrArg (coeff 10) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 10 (by omega)]
