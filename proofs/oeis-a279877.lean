import OMAStatements.S_oeis_a279877
import Mathlib

/-!
# A279877: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 111*X^2 + 1110*X^4 - 1000*X^6`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 8` of the generating-function identity says that
`a 8 - 111 a 6 + 1110 a 4 - 1000 a 2 = 1000`,
while the recurrence at `n = 8` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a279877 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279877.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 8) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 8 (by norm_num)]
