import OMAStatements.S_oeis_a270079
import Mathlib

/-!
# A270079: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - X^1 - X^2 + X^3 - X^4 + X^5 + X^6 - X^7`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 12` of the generating-function identity says that
`a 12 - a 11 - a 10 + a 9 - a 8 + a 7 + a 6 - a 5 = -4`,
while the recurrence at `n = 12` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a270079 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270079.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 12) h
  simp [
    show (1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) = (1 - X^1 - X^2 + X^3 - X^4 + X^5 + X^6 - X^7 : ℤ⟦X⟧) by ring,
    mul_add, mul_sub, coeff_mul_X_pow', ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 12 (by norm_num)]
