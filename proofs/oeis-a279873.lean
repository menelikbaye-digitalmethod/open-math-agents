import OMAStatements.S_oeis_a279873
import Mathlib

/-!
# A279873: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - X^2 - 10000*X^4 + 10000*X^6`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 14` of the generating-function identity says that
`a 14 - a 12 - 10000 a 10 + 10000 a 8 = 10000`,
while the recurrence at `n = 14` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a279873 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279873.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 14) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 14 (by norm_num)]
