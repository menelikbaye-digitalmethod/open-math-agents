import Mathlib

/-!
# A301697: Coordination sequence for node of type V2 in "krj" 2-D tiling (or net).

Source: https://oeis.org/A301697
Credit: @ivillar

Status: open conjecture (R. J. Mathar, Nov 26 2018). Here the closed form is derived from the
g.f. recorded in the entry, which is used as the definition (the entry notes that the linear
recurrence and the g.f. are confirmed by the Shutov-Maleev link, Ray Chandler, Aug 30 2023).

A301697 (offset 0, N. J. A. Sloane, Mar 2018): data 1, 5, 10, 16, 22, 27, 32, 37, 42, 48, 54, 59,
64, ...

Formula section of the entry:
G.f.: -(-x^6 -3*x^5 -2*x^4 -4*x^3 -2*x^2 -3*x -1) /(x^6 -2*x^5 +2*x^4 -2*x^3 +2*x^2 -2*x +1)
(N. J. A. Sloane, Mar 29 2018).
Equivalent conjecture: 6*a(n) = 32*n -3*A010892(n-1) + A049347(n-1) for n>0. - R. J. Mathar,
Nov 26 2018

A010892 (offset 0): inverse of 6th cyclotomic polynomial, a period 6 sequence: 1, 1, 0, -1, -1,
0, ... A049347 (offset 0): period 3: repeat [1, -1, 0].

Formalization: a(n) is the coefficient of x^n of the g.f. of the entry, a formal power series
over ℚ (the denominator has constant coefficient 1, so it is invertible); this reproduces the
data. A010892(k) and A049347(k) are given by k mod 6 and k mod 3. The identity is stated in ℚ
for every n > 0, as in the entry.
-/

namespace OMA.S_oeis_a301697

open PowerSeries

/-- A301697(n): the coefficient of x^n of the g.f. of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) *
    (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1)⁻¹)

/-- A010892(k): period 6, repeat [1, 1, 0, -1, -1, 0]. -/
def A010892 (k : ℕ) : ℤ :=
  if k % 6 = 0 then 1 else if k % 6 = 1 then 1 else if k % 6 = 2 then 0
  else if k % 6 = 3 then -1 else if k % 6 = 4 then -1 else 0

/-- A049347(k): period 3, repeat [1, -1, 0]. -/
def A049347 (k : ℕ) : ℤ := if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0

/-- Mathar's closed form, for n > 0. -/
theorem main : ∀ n : ℕ, 0 < n →
    6 * a n = 32 * (n : ℚ) - 3 * (A010892 (n - 1) : ℚ) + (A049347 (n - 1) : ℚ) := by
  sorry

end OMA.S_oeis_a301697
