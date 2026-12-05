import Mathlib

/-!
# A265035: Coordination sequence of 2-uniform tiling {3.4.6.4, 4.6.12} with respect to a point of type 4.6.12.

Source: https://oeis.org/A265035
Credit: @ivillar

Status: open conjecture (R. J. Mathar, Oct 09 2020). Here the closed form is derived from the
g.f. recorded in the entry, which is used as the definition (the entry notes that the linear
recurrence and the g.f. are confirmed by the Shutov-Maleev link, Ray Chandler, Aug 31 2023).

A265035 (offset 0): data 1, 3, 6, 9, 11, 14, 17, 21, 25, 28, 30, 32, 35, 39, 43, ...

Formula section of the entry:
Based on the b-file, the g.f. appears to be (1+x^2+2*x^5-2*x^6+2*x^7-x^8)/(1-3*x+4*x^2-3*x^3+x^4).
This matches the first 1000 terms, so is probably correct. - N. J. A. Sloane, Dec 14 2015
Conjectured g.f. is equivalent to a(n) = 3*n - A010892(n+1) for n >= 5. - R. J. Mathar, Oct 09 2020

A010892 (offset 0): inverse of 6th cyclotomic polynomial, a period 6 sequence: 1, 1, 0, -1, -1,
0, ...

Formalization: a(n) is the coefficient of x^n of the g.f. of the entry, a formal power series
over ℚ (the denominator has constant coefficient 1, so it is invertible); this reproduces the
data. A010892(k) is given by k mod 6. The closed form is stated in ℚ for every n ≥ 5, as in the
entry.
-/

namespace OMA.S_oeis_a265035

open PowerSeries

/-- A265035(n): the coefficient of x^n of the g.f. of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : PowerSeries ℚ) *
    (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4)⁻¹)

/-- A010892(k): period 6, repeat [1, 1, 0, -1, -1, 0]. -/
def A010892 (k : ℕ) : ℤ :=
  if k % 6 = 0 then 1 else if k % 6 = 1 then 1 else if k % 6 = 2 then 0
  else if k % 6 = 3 then -1 else if k % 6 = 4 then -1 else 0

/-- Mathar's closed form, for n ≥ 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n → a n = 3 * (n : ℚ) - (A010892 (n + 1) : ℚ) := by
  sorry

end OMA.S_oeis_a265035
