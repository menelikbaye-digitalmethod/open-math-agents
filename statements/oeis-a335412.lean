import Mathlib

/-!
# A335412: a(n) is the number of edges formed by n-secting the angles of an equilateral triangle.

Source: https://oeis.org/A335412
Credit: @vivanpoddar

The sequence (offset 1) begins 3, 12, 39, 54, 123, 144, 255, 282, 435, 432, 663, 702, 939, 984, ...
The entry records the following conjectures (Colin Barker, Jun 08 2020):
  (F1) a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-10) - a(n-11) - a(n-12) + a(n-13) for n>13.
  (F2) G.f.: 3*x*(1 + 3*x + 8*x^2 + 2*x^3 + 14*x^4 + 2*x^5 + 14*x^6 + 2*x^7 + 14*x^8 - 10*x^9 + 25*x^10 + 11*x^11 - 6*x^12) / ((1 - x)^3*(1 + x)^2*(1 - x + x^2 - x^3 + x^4)*(1 + x + x^2 + x^3 + x^4)).

Reading: the sequence is taken to be the one given by the terms a(1), ..., a(13) of the
DATA section and the conjectured recurrence (F1) for n >= 14 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 46 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a335412

open PowerSeries

/-- A335412: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 14`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 3
  | 2 => 12
  | 3 => 39
  | 4 => 54
  | 5 => 123
  | 6 => 144
  | 7 => 255
  | 8 => 282
  | 9 => 435
  | 10 => 432
  | 11 => 663
  | 12 => 702
  | 13 => 939
  | n + 14 => a (n + 13) + a (n + 12) - a (n + 11) + a (n + 4) - a (n + 3) - a (n + 2) + a (n + 1)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a335412
