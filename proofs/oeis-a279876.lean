import OMAStatements.S_oeis_a279876
import Mathlib

/-!
# A279876: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 4*X^2 - X^4 + 4*X^6`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 14` of the generating-function identity says that
`a 14 - 4 a 12 - a 10 + 4 a 8 = 1024`,
while the recurrence at `n = 14` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a279876 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279876.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 14) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 14 (by norm_num)]
