import OMAStatements.S_oeis_a288763
import Mathlib

/-!
# A288763: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 5*X^2 + 4*X^4`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 9` of the generating-function identity says that
`a 9 - 5 a 7 + 4 a 5 = 64`,
while the recurrence at `n = 9` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a288763 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288763.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 9) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 9 (by norm_num)]
