import OMAStatements.S_oeis_a290414

/-!
# A290414: the conjectured package is inconsistent

The denominator of the generating function is the characteristic polynomial of the claimed
recurrence, so the coefficient of `X ^ 9` of the generating-function identity says that
`a 9 - 2 a 8 - 3 a 7 + 6 a 6 + 2 a 5 - 4 a 4 = -4`, while the recurrence at `n = 9` says that
the same expression is `0`.
-/

open OMA.S_oeis_a290414 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290414.main) := by
  rintro ⟨h, -, -, r⟩
  have h := congrArg (coeff 9) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 9 (by norm_num)]
