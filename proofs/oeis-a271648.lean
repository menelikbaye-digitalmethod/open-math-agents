import OMAStatements.S_oeis_a271648

/-!
# A271648: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 7*X^1 + 21*X^2 - 35*X^3 + 35*X^4 - 21*X^5 + 7*X^6 - X^7`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 8` of the generating-function identity says that
`a 8 - 7 a 7 + 21 a 6 - 35 a 5 + 35 a 4 - 21 a 3 + 7 a 2 - a 1 = 1`,
while the recurrence at `n = 8` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a271648 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271648.main) := by
  rintro ⟨r, h⟩
  have h := congrArg (coeff 8) h
  simp [
    show (1 - X) ^ 7 = (1 - 7*X^1 + 21*X^2 - 35*X^3 + 35*X^4 - 21*X^5 + 7*X^6 - X^7 : ℤ⟦X⟧) by ring,
    mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at h
  linarith [r 8 (by norm_num)]
