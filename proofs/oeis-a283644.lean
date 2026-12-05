import OMAStatements.S_oeis_a283644
import Mathlib

/-!
# A283644: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 10*X^1 - X^8 + 10*X^9`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 12` of the generating-function identity says that
`a 12 - 10 a 11 - a 4 + 10 a 3 = -100000000`,
while the recurrence at `n = 12` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a283644 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283644.main) := by
  rintro ⟨h, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 12) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 12 (by norm_num)]
