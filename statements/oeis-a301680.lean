import Mathlib

/-!
# A301680: Coordination sequence for node of type V2 in krn 2-D tiling (or net).

Source: https://oeis.org/A301680

Status: open conjecture (R. J. Mathar, Mar 30 2018). Here the closed form is derived from the
g.f. recorded in the entry, which is used as the definition (the entry notes that the linear
recurrence and the g.f. are confirmed by the Shutov-Maleev link, Ray Chandler, Aug 30 2023).

A301680 (offset 0, N. J. A. Sloane, Mar 2018): data 1, 4, 9, 15, 20, 26, 32, 36, 40, 46, 52, 56,
62, 68, 72, 76, ...

Formula section of the entry:
G.f.: -(x^11-x^9-x^8-3*x^7-6*x^6-6*x^5-5*x^4-6*x^3-5*x^2-3*x-1)/(x^8-x^7-x+1)
(N. J. A. Sloane, Mar 29 2018).
Equivalent conjecture: 7*a(n) = 36*n-2*b(n) for n>3, where b(n>=1) = 4, 1, -2, 2, -1, -4, 0
(continued 7-periodic). - R. J. Mathar, Mar 30 2018

Formalization: a(n) is the coefficient of x^n of the g.f. of the entry, a formal power series
over ℚ (the denominator has constant coefficient 1, so it is invertible; the numerator is written
with the outer minus sign multiplied out); this reproduces all 65 terms of the data (n = 0..64).
b(n) is given by n mod 7: b(1), ..., b(7) = 4, 1, -2, 2, -1, -4, 0, continued 7-periodic. The
identity is stated in ℚ for every n > 3, as in the entry.
-/

namespace OMA.S_oeis_a301680

open PowerSeries

/-- A301680(n): the coefficient of x^n of the g.f. of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 +
    X ^ 8 + X ^ 9 - X ^ 11 : PowerSeries ℚ) * (X ^ 8 - X ^ 7 - X + 1)⁻¹)

/-- b(n) for n ≥ 1: 4, 1, -2, 2, -1, -4, 0, continued 7-periodic. -/
def b (n : ℕ) : ℤ :=
  if n % 7 = 1 then 4 else if n % 7 = 2 then 1 else if n % 7 = 3 then -2
  else if n % 7 = 4 then 2 else if n % 7 = 5 then -1 else if n % 7 = 6 then -4 else 0

/-- Mathar's closed form, for n > 3. -/
theorem main : ∀ n : ℕ, 3 < n → 7 * a n = 36 * (n : ℚ) - 2 * (b n : ℚ) := by
  sorry

end OMA.S_oeis_a301680
