import OMAStatements.S_oeis_a266595
import Mathlib

/-!
# A266595: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 2*X^2 + X^4`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 5` of the generating-function identity says that
`a 5 - 2 a 3 + a 1 = -3`,
while the recurrence at `n = 5` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a266595 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266595.main) := by
  rintro ⟨-, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 5) h
  simp [show (1 - X) ^ 2 * (1 + X) ^ 2 = (1 - 2*X^2 + X^4 : ℤ⟦X⟧) by ring, mul_add, mul_sub,
    ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at h
  linarith [r 5 (by norm_num)]
