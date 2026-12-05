import OMAStatements.S_oeis_a272567
import Mathlib

/-!
# A272567: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 + X^1 - 2*X^2 - 2*X^3 + X^4 + X^5`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 10` of the generating-function identity says that
`a 10 + a 9 - 2 a 8 - 2 a 7 + a 6 + a 5 = -4`,
while the recurrence at `n = 10` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a272567 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272567.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 10) h
  simp [show (1 - X) ^ 2 * (1 + X) ^ 3 = (1 + X^1 - 2*X^2 - 2*X^3 + X^4 + X^5 : ℤ⟦X⟧) by ring,
    mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at h
  linarith [r 10 (by norm_num)]
