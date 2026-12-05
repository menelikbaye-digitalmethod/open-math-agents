import Mathlib

/-!
# A296999: Number of nonequivalent (mod D_8) ways to place 4 points on an n X n point grid so that no point is equally distant from two other points on the same row or the same column.

Source: https://oeis.org/A296999
Credit: @ivillar

Status: open conjecture (Colin Barker, Jan 21 2018). Here the g.f. and the recurrence are derived
from the closed form recorded in the entry (by the author of the sequence), which is used as the
definition.

A296999 (offset 1, Heinrich Ludwig, Jan 21 2018): data 0, 1, 17, 226, 1550, 7221, 26120, 78484,
206242, 486640, ...

Formula section of the entry:
a(n) = (n^8 - 6*n^6 - 12*n^5 + 64*n^4 + 8*n^3 - 136*n^2 + (n == 1 (mod 2))*(14*n^4 - 96*n^3 +
162*n^2 - 92*n + 93))/192 + (n == 2 (mod 6))*n/6 + (n == 2 (mod 4))*n/4 + (n == 5 (mod 6))*(n +
1)/6.
Conjectures from Colin Barker, Jan 21 2018:
(1) G.f.: x^2*(1 + 14*x + 176*x^2 + 893*x^3 + 2861*x^4 + 6847*x^5 + 12704*x^6 + 20412*x^7 +
27052*x^8 + 33142*x^9 + 33910*x^10 + 33289*x^11 + 26586*x^12 + 20709*x^13 + 12212*x^14 +
7178*x^15 + 2639*x^16 + 1094*x^17 + 134*x^18 + 68*x^19 - 3*x^20 + 2*x^21) / ((1 - x)^9*(1 +
x)^5*(1 - x + x^2)*(1 + x^2)^2*(1 + x + x^2)^2).
(2) a(n) = 3*a(n-1) - a(n-2) - 4*a(n-3) + 4*a(n-4) - 4*a(n-5) + 5*a(n-6) + a(n-7) - 5*a(n-8) +
6*a(n-9) - 10*a(n-10) + 8*a(n-11) - 8*a(n-13) + 10*a(n-14) - 6*a(n-15) + 5*a(n-16) - a(n-17) -
5*a(n-18) + 4*a(n-19) - 4*a(n-20) + 4*a(n-21) + a(n-22) - 3*a(n-23) + a(n-24) for n>24.

Formalization: a(n) is the first closed form of the entry, in ℚ, where (n == k (mod m)) is 1 or 0.
It reproduces all 30 terms of the data (n = 1..30) and gives a(0) = 0, in agreement with the g.f.,
which starts at x^2. (1) is stated with the denominator cleared, as an identity of formal power
series over ℚ (the denominator has constant coefficient 1). (2) is stated for n ≥ 25. `main` is
the conjunction.
-/

namespace OMA.S_oeis_a296999

open PowerSeries

/-- The closed form of the entry. -/
def a (n : ℕ) : ℚ :=
  ((n : ℚ) ^ 8 - 6 * (n : ℚ) ^ 6 - 12 * (n : ℚ) ^ 5 + 64 * (n : ℚ) ^ 4 + 8 * (n : ℚ) ^ 3 -
      136 * (n : ℚ) ^ 2 +
      (if n % 2 = 1 then 14 * (n : ℚ) ^ 4 - 96 * (n : ℚ) ^ 3 + 162 * (n : ℚ) ^ 2 - 92 * (n : ℚ) + 93
        else 0)) / 192 +
    (if n % 6 = 2 then (n : ℚ) / 6 else 0) + (if n % 4 = 2 then (n : ℚ) / 4 else 0) +
    (if n % 6 = 5 then ((n : ℚ) + 1) / 6 else 0)

/-- Barker's g.f. and recurrence for A296999. -/
theorem main :
    (PowerSeries.mk a * ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 *
        (1 + X + X ^ 2) ^ 2) =
      X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 +
        12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 +
        33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 +
        2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21)) ∧
    (∀ n : ℕ, 25 ≤ n → a n = 3 * a (n - 1) - a (n - 2) - 4 * a (n - 3) + 4 * a (n - 4) -
      4 * a (n - 5) + 5 * a (n - 6) + a (n - 7) - 5 * a (n - 8) + 6 * a (n - 9) -
      10 * a (n - 10) + 8 * a (n - 11) - 8 * a (n - 13) + 10 * a (n - 14) - 6 * a (n - 15) +
      5 * a (n - 16) - a (n - 17) - 5 * a (n - 18) + 4 * a (n - 19) - 4 * a (n - 20) +
      4 * a (n - 21) + a (n - 22) - 3 * a (n - 23) + a (n - 24)) := by
  sorry

end OMA.S_oeis_a296999
