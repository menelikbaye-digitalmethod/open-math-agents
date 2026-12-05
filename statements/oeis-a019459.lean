import Mathlib

/-!
# OEIS A019459

A019459: Conjectured formula for irreducible 6-fold Euler sums of weight 2n+16.

Source: https://oeis.org/A019459 (offset 1; data 1, 3, 7, 14, 27, 45, 73, 113, 166, 239, ...)

Formula line: "G.f.: (1 + 2*x + 3*x^2 + 4*x^3 + 6*x^4 + 6*x^5 + 6*x^6 + 7*x^7 + 4*x^8 + 5*x^9
+ 4*x^10 + 2*x^11 + 2*x^12 - x^16 + x^17)/((1 - x)*(1 - x^2)*(1 - x^3)*(1 - x^4)*(1 - x^6)*
(1 - x^9)). - Andrew Howroyd, Jan 01 2020"

Comment: "Perhaps this sequence should rather have offset 0? - Andrew Howroyd, Jan 02 2020"

Formalization: the terms are those of the conjectured formula; with the entry's offset 1 they are
`a n = [x^(n-1)] P(x)/Q(x)` for `n ≥ 1` (this reproduces the listed data a(1) = 1, a(2) = 3, …).
`main` is the formula line exactly as written for the entry's offset: the generating function
`∑_{n ≥ 1} a(n) x^n` equals `P(x)/Q(x)`. As written it fails at the coefficient of x^0
(the g.f. of an offset-1 sequence has constant term 0, while P(0)/Q(0) = 1); with offset 0, as
the comment suggests, the formula is the definition itself.
-/

namespace OMA.S_oeis_a019459

open PowerSeries

/-- The numerator of the stated g.f. -/
noncomputable def P : PowerSeries ℚ :=
  1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 7 * X ^ 7 + 4 * X ^ 8
    + 5 * X ^ 9 + 4 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 - X ^ 16 + X ^ 17

/-- The denominator of the stated g.f. -/
noncomputable def Q : PowerSeries ℚ :=
  (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 6) * (1 - X ^ 9)

/-- A019459(n) for `n ≥ 1` (offset 1). -/
noncomputable def a (n : ℕ) : ℚ := coeff (n - 1) (P * Q⁻¹)

theorem main : PowerSeries.mk (fun n => if n = 0 then 0 else a n) = P * Q⁻¹ := by
  sorry

end OMA.S_oeis_a019459
