import Mathlib

/-!
# A335411: a(n) is the number of vertices formed by n-secting the angles of an equilateral triangle.

Source: https://oeis.org/A335411
Credit: @vivanpoddar

The sequence (offset 1) begins 3, 7, 21, 25, 63, 67, 129, 133, 219, 199, 333, 337, 471, 475, ...
The entry records the following conjectures (Colin Barker, Jun 08 2020):
  (F1) a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-10) - a(n-11) - a(n-12) + a(n-13) for n>13.
  (F2) G.f.: x*(3 + 4*x + 11*x^2 + 24*x^4 + 24*x^6 + 24*x^8 - 24*x^9 + 45*x^10 + 20*x^11 - 11*x^12) / ((1 - x)^3*(1 + x)^2*(1 - x + x^2 - x^3 + x^4)*(1 + x + x^2 + x^3 + x^4)).

Reading: the sequence is taken to be the one given by the terms a(1), ..., a(13) of the
DATA section and the conjectured recurrence (F1) for n >= 14 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 47 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a335411

open PowerSeries

/-- A335411: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 14`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 3
  | 2 => 7
  | 3 => 21
  | 4 => 25
  | 5 => 63
  | 6 => 67
  | 7 => 129
  | 8 => 133
  | 9 => 219
  | 10 => 199
  | 11 => 333
  | 12 => 337
  | 13 => 471
  | n + 14 => a (n + 13) + a (n + 12) - a (n + 11) + a (n + 4) - a (n + 3) - a (n + 2) + a (n + 1)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = (X * (3 + 4 * X + 11 * X ^ 2 + 24 * X ^ 4 + 24 * X ^ 6 + 24 * X ^ 8 - 24 * X ^ 9 + 45 * X ^ 10 + 20 * X ^ 11 - 11 * X ^ 12) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a335411
