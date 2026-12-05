import OMAStatements.S_oeis_a271489
import Mathlib

/-!
# A271489: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 2*X^3 - X^6 - X^9`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 13` of the generating-function identity says that
`a 13 - 2 a 10 - a 7 - a 4 = -1`,
while the recurrence at `n = 13` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a271489 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271489.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 13) h
  simp [mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat (C : ℤ →+* _),
    -eq_intCast] at h
  linarith [r 13 (by norm_num)]
