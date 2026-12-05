import Mathlib

/-!
# A299286: Partial sums of A299285.

Source: https://oeis.org/A299286
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 11, 44, 117, 245, 444, 729, 1117, 1623, 2263, 3052, 4007, 5143, 6476, ...
The entry records the following conjectures (Colin Barker, Feb 11 2018):
  (F1) a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) + a(n-4) - 3*a(n-5) + 3*a(n-6) - a(n-7) for n>6.
  (F2) G.f.: (1 + 8*x + 14*x^2 + 17*x^3 + 14*x^4 + 8*x^5 + x^6) / ((1 - x)^4*(1 + x)*(1 + x^2)).

Reading: the sequence is taken to be the one given by the terms a(0), ..., a(6) of the
DATA section and the conjectured recurrence (F1) for n >= 7 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 39 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a299286

open PowerSeries

/-- A299286: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 7`. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 44
  | 3 => 117
  | 4 => 245
  | 5 => 444
  | 6 => 729
  | n + 7 => 3 * a (n + 6) - 3 * a (n + 5) + a (n + 4) + a (n + 3) - 3 * a (n + 2) + 3 * a (n + 1) - a (n + 0)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2)) = (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a299286
