import Mathlib

/-!
# A228012: The 2-color Rado number for the equation x_1 + x_2 + ... + x_n = 2*x_0.

Source: https://oeis.org/A228012
Credit: @ivillar

Status: open conjecture (Colin Barker, Aug 12 2013). Here Barker's formulas are derived from the
theorem recorded in the entry (D. Schaal and D. Vestal, Rado numbers for
x_1 + x_2 + ... + x_(m-1) = 2*x_m, Congressus Numerantium 191 (2008)), a(n) =
ceiling(ceiling(n/2)*n/2) for n >= 5, which is used as the definition together with the first
three terms of the data.

A228012 (offset 2, Donald Vestal, Aug 08 2013): data 1, 4, 5, 8, 9, 14, 16, 23, 25, 33, 36, ...

Formula section of the entry:
For n >= 5, a(n) = ceiling(ceiling(n/2)*n/2).
Conjecture: For n >= 5, a(n) = (1-(-1)^n+i*(-i)^n-i*i^n+n-(-1)^n*n+2*n^2)/8, where i=sqrt(-1).
G.f.: x^2*(x^9-2*x^7-x^6+x^5+x^4-3*x-1) / ((x-1)^3*(x+1)^2*(x^2+1)). - Colin Barker, Aug 12 2013

Formalization: a(2), a(3), a(4) = 1, 4, 5 (the data) and a(n) = ceiling(ceiling(n/2)*n/2) for
n ≥ 5, where ceiling(m/2) = (m + 1)/2 in natural-number division for a natural number m. This
reproduces all 57 terms of the data (n = 2..58). a(0) = a(1) = 0 are placeholders for the terms
the entry does not have (they are the coefficients of x^0 and x^1 of the g.f.). The closed form
is stated in ℂ for every n ≥ 5, with i = `Complex.I`. The g.f. is Sum_{n>=2} a(n) x^n, stated
with the denominator cleared as an identity of formal power series over ℤ (the denominator has
constant coefficient -1). `main` is the conjunction.
-/

namespace OMA.S_oeis_a228012

open PowerSeries

/-- A228012(n): 1, 4, 5 for n = 2, 3, 4 and ceiling(ceiling(n/2)*n/2) for n ≥ 5. -/
def a (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n = 2 then 1 else if n = 3 then 4 else if n = 4 then 5
  else ((n + 1) / 2 * n + 1) / 2

/-- Barker's conjectures for A228012: the closed form for n ≥ 5 and the g.f. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → (a n : ℂ) = (1 - (-1) ^ n + Complex.I * (-Complex.I) ^ n -
      Complex.I * Complex.I ^ n + n - (-1) ^ n * n + 2 * (n : ℂ) ^ 2) / 8) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) := by
  sorry

end OMA.S_oeis_a228012
