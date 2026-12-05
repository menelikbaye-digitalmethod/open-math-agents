import Mathlib

/-!
# A301712: Coordination sequence for node of type V1 in usm 2-D tiling (or net).

Source: https://oeis.org/A301712

Status: open conjecture (R. J. Mathar, Mar 30 2018). Here the closed form is derived from the
g.f. recorded in the entry, which is used as the definition (the entry notes that the linear
recurrence and the g.f. are confirmed by the Shutov-Maleev link, Ray Chandler, Aug 30 2023).

A301712 (offset 0, N. J. A. Sloane, Mar 2018): data 1, 5, 10, 16, 22, 27, 33, 38, 43, 49, 53, 59,
65, 70, 77, ...

Formula section of the entry:
G.f.: -(-x^10-4*x^9-5*x^8-6*x^7-7*x^6-8*x^5-7*x^4-6*x^3-5*x^2-4*x-1)/
(x^10-x^9+x^6-2*x^5+x^4-x+1) (N. J. A. Sloane, Mar 29 2018).
Equivalent conjecture: 5*a(n) = 27*n -b(n) -5*A014017(n-2) for n>0, where b(n) = 2,-1,1,-2,0
(5-periodic) for n>=1. - R. J. Mathar, Mar 30 2018

A014017 (offset 0): inverse of 8th cyclotomic polynomial, g.f. 1/(1+x^4); its entry gives
a(4n) = (-1)^n, else a(n) = 0, i.e. the period 8 sequence 1, 0, 0, 0, -1, 0, 0, 0.

Formalization: a(n) is the coefficient of x^n of the g.f. of the entry, a formal power series
over ℚ (the denominator has constant coefficient 1, so it is invertible; the numerator is written
with the minus signs multiplied out); this reproduces all 64 terms of the data (n = 0..63).
b(n) is given by n mod 5: b(1), ..., b(5) = 2, -1, 1, -2, 0, continued 5-periodic.
The conjecture is stated for every n > 0, as in the entry. At n = 1 it evaluates A014017 at
1 - 2 = -1, below the offset of A014017; so A014017 is defined on all integers by the formula of
its entry (k = 4m gives (-1)^m, any other k gives 0), its period 8 extension, and is evaluated
at the integer n - 2. This gives A014017(-1) = 0, and agrees with A014017 for every argument
k ≥ 0. The identity is stated in ℚ.
-/

namespace OMA.S_oeis_a301712

open PowerSeries

/-- A301712(n): the coefficient of x^n of the g.f. of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
    6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 : PowerSeries ℚ) *
    (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1)⁻¹)

/-- b(n) for n ≥ 1: 2, -1, 1, -2, 0, continued 5-periodic. -/
def b (n : ℕ) : ℤ :=
  if n % 5 = 1 then 2 else if n % 5 = 2 then -1 else if n % 5 = 3 then 1
  else if n % 5 = 4 then -2 else 0

/-- A014017(k) for every integer k: (-1)^m if k = 4m, else 0 (period 8: 1, 0, 0, 0, -1, 0, 0,
0). -/
def A014017 (k : ℤ) : ℤ := if k % 8 = 0 then 1 else if k % 8 = 4 then -1 else 0

/-- Mathar's closed form, for n > 0. -/
theorem main : ∀ n : ℕ, 0 < n →
    5 * a n = 27 * (n : ℚ) - (b n : ℚ) - 5 * (A014017 ((n : ℤ) - 2) : ℚ) := by
  sorry

end OMA.S_oeis_a301712
