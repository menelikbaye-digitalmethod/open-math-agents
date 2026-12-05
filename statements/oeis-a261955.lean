import Mathlib

/-!
# A261955: Triangles added in the n-th generation of the "side to side" (odd n) / "vertex to side" (even n) triangle expansion.

Source: https://oeis.org/A261955
Credit: @ivillar

Status: open conjecture (Colin Barker, Sep 10 2015)

Name of the entry: Start with a single equilateral triangle for n=0; for the odd n-th generation
add a triangle at each expandable side of the triangles of the (n-1)-th generation (this is the
"side to side" version); for the even n-th generation use the "vertex to side" version; a(n) is
the number of triangles added in the n-th generation.
The sequence is due to Kival Ngaokrajang (Sep 06 2015); offset 0, data 1, 3, 6, 15, 12, 24, 15,
33, 21, 45, 39, 72, 36, 78, ...

Conjectures from Colin Barker, Sep 10 2015, in the formula section of A261955:
a(n) = a(n-2)+a(n-8)-a(n-10) for n>13.
G.f.: -(3*x^13+9*x^12-15*x^11-13*x^10-9*x^9-5*x^8-9*x^7-3*x^6-9*x^5-6*x^4-12*x^3-5*x^2-3*x-1) /
((x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)).

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: a(0..5) = 1, 3, 6, 15, 12, 24, and for n ≥ 6, a(n) = a(n-2) plus an
  increment that depends on n mod 8: +6, +12, +18, +27, -3, +6, +3, +9 for n ≡ 0, 1, ..., 7
  (mod 8). This reproduces all 51 terms of the data (n = 0..50). The terms are computed in `ℤ`
  (they are all positive).
* The statement is the conjunction of Barker's two conjectures: the recurrence, stated for every
  n > 13, and the g.f. Sum_{n>=0} a(n) x^n, stated as an identity of formal power series over
  `ℤ` with the denominator cleared (the denominator has constant coefficient 1).
-/

namespace OMA.S_oeis_a261955

open PowerSeries

/-- The increment of the entry's program at generation n (n ≥ 6), by n mod 8. -/
def inc (n : ℕ) : ℤ :=
  if n % 8 = 0 then 6 else if n % 8 = 1 then 12 else if n % 8 = 2 then 18
  else if n % 8 = 3 then 27 else if n % 8 = 4 then -3 else if n % 8 = 5 then 6
  else if n % 8 = 6 then 3 else 9

/-- A261955(n), following the entry's PARI program. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 15
  | 4 => 12
  | 5 => 24
  | n + 6 => a (n + 4) + inc (n + 6)

/-- Barker's conjectures: the recurrence for n > 13 and the g.f. -/
theorem main :
    (∀ n : ℕ, 13 < n → a n = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    mk a * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      -(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 -
        3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) := by
  sorry

end OMA.S_oeis_a261955
