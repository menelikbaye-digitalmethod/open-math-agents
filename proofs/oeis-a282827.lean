import OMAStatements.S_oeis_a282827
import Mathlib

/-!
# A282827: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 100*X^2 - X^8 + 100*X^10`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 17` of the generating-function identity says that
`a 17 - 100 a 15 - a 9 + 100 a 7 = -1000000000000`,
while the recurrence at `n = 17` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a282827 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282827.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 17) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 17 (by norm_num)]
