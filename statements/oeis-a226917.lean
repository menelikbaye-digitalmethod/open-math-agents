import Mathlib

/-!
# A226917: Number of non-sphere-homeomorphic crossing optimal 2-page book drawings of complete graph K_{2n+1}.

Source: https://oeis.org/A226917
Credit: @vivanpoddar

The sequence (offset 2) begins 1, 4, 9, 25, 58, 142, 324, 748, 1672, 3736, 8208, 17968, 38944, 84064, ...
The entry records the following conjectures (Colin Barker, May 08 2014):
  (F1) a(n) = 4*a(n-1) - 2*a(n-2) - 8*a(n-3) + 8*a(n-4)
  (F2) G.f.: -x^2*(5*x^3-5*x^2+1) / ((2*x-1)^2*(2*x^2-1)).

Reading: the sequence is taken to be the one given by the terms a(2), ..., a(5) of the
DATA section and the conjectured recurrence (F1) for n >= 6 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 17 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a226917

open PowerSeries

/-- A226917: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 6`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | 4 => 9
  | 5 => 25
  | n + 6 => 4 * a (n + 5) - 2 * a (n + 4) - 8 * a (n + 3) + 8 * a (n + 2)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * ((2 * X - 1) ^ 2 * (2 * X ^ 2 - 1)) = (-(X ^ 2 * (5 * X ^ 3 - 5 * X ^ 2 + 1)) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a226917
