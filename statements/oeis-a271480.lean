import Mathlib

/-!
# A271480: Dimension of n-qubit subspace H^{MPS}_{2,n} for bond dimension 2.

Source: https://oeis.org/A271480
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 4, 8, 16, 30, 53, 88, 139, 210, 306, 432, 594, 798, 1051, 1360.
The entry records the following conjectures (Colin Barker, Apr 26 2016):
  (F1) a(n) = (93+3*(-1)^n+88*n+4*n^2+8*n^3+2*n^4)/96.
  (F2) a(n) = 4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6) for n>5.
  (F3) G.f.: (1-2*x+x^2+2*x^3-x^4) / ((1-x)^5*(1+x)).

Reading: the sequence is taken to be the one given by the conjectured closed form (F1) (the
division is exact, so the integer quotient is used), and the theorem states that the conjectured
recurrence (F2) and the conjectured generating function (F3) describe this same sequence; (F3) is
stated after multiplying by its denominator.

Numerical check (Python): (F1) reproduces all 16 terms of the DATA section; (F2) holds for all
5 < n < 300 and the expansion of (F3) agrees with (F1) for the first 200 coefficients.
-/

namespace OMA.S_oeis_a271480

open PowerSeries

/-- A271480 by the conjectured closed form (F1). -/
def a (n : ℕ) : ℤ :=
  (93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4) / 96

/-- The conjectured recurrence (F2) and generating function (F3) agree with the closed form (F1). -/
theorem main :
    (∀ n : ℕ, 5 < n →
      a n = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6)) ∧
    PowerSeries.mk a * ((1 - X) ^ 5 * (1 + X)) =
      (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a271480
