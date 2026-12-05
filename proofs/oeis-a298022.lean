import OMAStatements.S_oeis_a298022
import Mathlib

/-!
# A298022: the conjectured package is inconsistent

The denominator of the generating function, `(1-X)^2 (1+X+X^2) = 1 - X - X^3 + X^4`, is the
characteristic polynomial of the claimed recurrence.  So the coefficient of `X ^ 8` of the
generating-function identity reads `a 8 - a 7 - a 5 + a 4 = -2`, while the recurrence at `n = 8`
says that the same expression is `0`.  No value of the sequence has to be computed.
-/

open OMA.S_oeis_a298022 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298022.main) := by
  rintro ⟨h, r, -⟩
  have h := congrArg (coeff 8) h
  simp [show (1-X)^2*(1+X+X^2) = (1 - X^1 - X^3 + X^4 : ℤ⟦X⟧) by ring, mul_add, mul_sub,
    coeff_mul_X_pow', ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 8 (by norm_num)]
