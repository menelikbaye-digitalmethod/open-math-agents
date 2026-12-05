import Mathlib

/-!
# A356837: Coordination sequence of the {3,5,3} hyperbolic honeycomb.

Source: https://oeis.org/A356837
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 20, 260, 3212, 39470, 484760, 5953532, 73117640, 897985850, 11028509072, 135445355180, 1663456422080, 20429547136382, 250903113935780, ...
The entry records the following conjectures (Chai Wah Wu, Nov 18 2025):
  (F1) a(n) = 13*a(n-1) - 11*a(n-2) + 29*a(n-3) - 29*a(n-4) + 11*a(n-5) - 13*a(n-6) + a(n-7) for n > 7.
  (F2) G.f.: (x + 1)*(x^6 + 6*x^5 + 5*x^4 + 18*x^3 + 5*x^2 + 6*x + 1)/((x - 1)*(-x^6 + 12*x^5 + x^4 + 30*x^3 + x^2 + 12*x - 1)).

Reading: the sequence is taken to be the one given by the terms a(0), ..., a(7) of the
DATA section and the conjectured recurrence (F1) for n >= 8 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 20 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a356837

open PowerSeries

/-- A356837: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 8`. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 20
  | 2 => 260
  | 3 => 3212
  | 4 => 39470
  | 5 => 484760
  | 6 => 5953532
  | 7 => 73117640
  | n + 8 => 13 * a (n + 7) - 11 * a (n + 6) + 29 * a (n + 5) - 29 * a (n + 4) + 11 * a (n + 3) - 13 * a (n + 2) + a (n + 1)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * ((X - 1) * (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1)) = ((X + 1) * (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a356837
