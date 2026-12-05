import OMAStatements.S_oeis_a283350
import Mathlib

/-!
# A283350: the conjectured package is inconsistent

The denominator of the generating function expands to
`1 - 2*X^1 - X^2 + 2*X^3`,
which is the characteristic polynomial of the claimed recurrence.
So the coefficient of `X ^ 6` of the generating-function identity says that
`a 6 - 2 a 5 - a 4 + 2 a 3 = 16`,
while the recurrence at `n = 6` says that the same expression is `0`.
No value of the sequence has to be computed.
-/

open OMA.S_oeis_a283350 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283350.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  have h := congrArg (coeff 6) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 6 (by norm_num)]
