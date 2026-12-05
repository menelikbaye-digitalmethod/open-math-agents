import Mathlib

/-!
# A101348: Arises from a particular cyclic transformation of the floretion - .5'i - .5i' - .5'ij' - .5'ik' + .5'ji' + .5'ki'.

Source: https://oeis.org/A101348
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 1, 1, 2, 2, 0, 3, 0, 0, 0, 0, 4, 0, 5, ...
The entry records the following conjectures (Colin Barker, Apr 30 2019):
  (F1) a(n) = a(n-1) + a(n-3) - a(n-4) - 2*a(n-6) + 2*a(n-7) + 2*a(n-9) - 2*a(n-10) - a(n-12) + a(n-13) + a(n-15) - a(n-16) for n>15.
  (F2) G.f.: x*(1 + x^2 - x^3 - 2*x^4 + 2*x^5 - x^6 + 2*x^7 - x^8 + x^9) / ((1 - x)^2*(1 + x^2)^2*(1 + x + x^2)*(1 - x^2 + x^4)^2).

Reading: the sequence is taken to be the one given by the terms a(0), ..., a(15) of the
DATA section and the conjectured recurrence (F1) for n >= 16 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 90 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a101348

open PowerSeries

/-- A101348: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 16`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 4
  | 12 => 0
  | 13 => 5
  | 14 => 5
  | 15 => 6
  | n + 16 => a (n + 15) + a (n + 13) - a (n + 12) - 2 * a (n + 10) + 2 * a (n + 9) + 2 * a (n + 7) - 2 * a (n + 6) - a (n + 4) + a (n + 3) + a (n + 1) - a (n + 0)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2) = (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a101348
