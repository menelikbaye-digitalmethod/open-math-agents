import Mathlib

/-!
# A262258: a(n) = the number of hills (arch length of 1 with no covering arches) for semi-meander solutions with n arches and floor((n+2)/2) arch group returns to the x axis.

Source: https://oeis.org/A262258
Credit: @ivillar

Status: open conjecture (Colin Barker, May 06 2016). Here Barker's formulas are derived from the
closed form recorded in the entry (by the author of the sequence), which is used as the
definition.

A262258 (offset 1, Roger Ford, Sep 16 2015): data 1, 2, 2, 4, 6, 10, 16, 24, 40, 56, 96, 128, 224,
288, 512, ...

Formula section of the entry:
a(1)=1, a(2)=2, a(n) = 2^floor((n-1)/2)*(floor(n/2)-(1/2)*floor((n-3)/2)) for n>2.
Conjectures from Colin Barker, May 06 2016:
(1) a(n) = 2^(n/2-3)*(n+4) for n>2 and even.
(2) a(n) = 2^((n-9)/2)*(4*n+4) for n>2 and odd.
(3) a(n) = 4*a(n-2)-4*a(n-4) for n>6.
(4) G.f.: x*(1+2*x-2*x^2-4*x^3+2*x^4+2*x^5) / (1-2*x^2)^2.

Formalization: a(n) is the closed form of the entry, in ℚ (floors are natural-number divisions).
It reproduces all 42 terms of the data (n = 1..42). (1) and (2) are stated in ℝ, with real
powers of 2 (the exponents can be negative or half-integers). (3) is stated for n ≥ 7. (4) is the
g.f. Sum_{n>=1} a(n) x^n, stated with the denominator cleared as an identity of formal power
series over ℚ (the coefficient of x^0 is 0). `main` is the conjunction.
-/

namespace OMA.S_oeis_a262258

open PowerSeries

/-- The closed form of the entry: a(1) = 1, a(2) = 2 and
a(n) = 2^floor((n-1)/2)*(floor(n/2)-(1/2)*floor((n-3)/2)) for n > 2. -/
def a (n : ℕ) : ℚ :=
  if n = 1 then 1 else if n = 2 then 2
  else 2 ^ ((n - 1) / 2) * (((n / 2 : ℕ) : ℚ) - ((((n - 3) / 2 : ℕ) : ℚ)) / 2)

/-- Barker's conjectures for A262258. -/
theorem main :
    (∀ n : ℕ, 2 < n → Even n → ((a n : ℚ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) / 2 - 3) * ((n : ℝ) + 4)) ∧
    (∀ n : ℕ, 2 < n → Odd n →
      ((a n : ℚ) : ℝ) = (2 : ℝ) ^ (((n : ℝ) - 9) / 2) * (4 * (n : ℝ) + 4)) ∧
    (∀ n : ℕ, 6 < n → a n = 4 * a (n - 2) - 4 * a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * (1 - 2 * X ^ 2) ^ 2 =
      X * (1 + 2 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5) := by
  sorry

end OMA.S_oeis_a262258
