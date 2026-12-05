import OMAStatements.S_oeis_a272566
import Mathlib

/-!
# A272566: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - X^1 - 3*X^2 + 3*X^3 + 3*X^4 - 3*X^5 - X^6 + X^7`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 11` of the generating-function identity says that
`a 11 - a 10 - 3 a 9 + 3 a 8 + 3 a 7 - 3 a 6 - a 5 + a 4 = -4`,
while the recurrence at `n = 11` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a272566 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272566.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 11) h
  have r := r 11 (by norm_num)
  simp [
    show (1 - X) ^ 4 * (1 + X) ^ 3 = (1 - X^1 - 3*X^2 + 3*X^3 + 3*X^4 - 3*X^5 - X^6 + X^7 : ℤ⟦X⟧) by ring,
    mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at h r
  linarith
