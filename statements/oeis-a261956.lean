import Mathlib

/-!
# A261956: Start with a single equilateral triangle for n=0; for the odd n-th generation add a triangle at each expandable vertex of the triangles of the (n-1)-th generation (this is the "side to vertex" version); for the even n-th generation use the "side to side" version; a(n) is the number of triangles added in the n-th generation.

Source: https://oeis.org/A261956
Credit: @marcusbuffett

Conjectures from Colin Barker, Sep 10 2015, in the formula section of A261956:
  G.f.: -(9*x^13 +9*x^12 -12*x^11 -13*x^10 -12*x^9 -5*x^8 -3*x^7 -3*x^6 -9*x^5 -6*x^4 -6*x^3
    -5*x^2 -3*x -1) / ((x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)).
  a(n) = a(n-2) + a(n-8) - a(n-10) for n > 13.
`main` states both, as a conjunction, in this order.

The sequence is due to Kival Ngaokrajang (Sep 06 2015); offset 0, data 1, 3, 6, 9, 12, 18, 15,
21, 21, 36, 39, 54, 36, 54, 39, 57, ...

Modelling choices (the same kind of reading as the formalization of the sister entry
https://oeis.org/A261954, which models its growth process by the explicit description in its
own entry):
* The sequence is defined in the NAME line by a geometric growth process. It is modelled here
  by the entry's PARI program (by the author of the sequence), which prints 1, 3, 6, 9, 12, 18
  and then, for n >= 6, keeps one running value e for even n and one running value o for odd n:
  for even n it adds 3, 6, 18, -3 to e when n mod 8 = 6, 0, 2, 4, and for odd n it adds 3, 15,
  18, 0 to o when n mod 8 = 7, 1, 3, 5, printing the updated value. Since e starts at
  a(4) = 12 and o at a(5) = 18, this is a(n) = a(n-2) + inc(n) for n >= 6. This reproduces
  all 51 terms of the data (n = 0..50).
* The values are taken in `ℤ` because one increment is negative.
* The g.f. is stated as an identity of formal power series over `ℤ` for `Sum_{n>=0} a(n) x^n`,
  multiplied out by the denominator `(x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)`.
* The recurrence is stated for every `n > 13`, as in the source.
-/

namespace OMA.S_oeis_a261956

open PowerSeries

/-- The increment of the PARI program at step n >= 6. -/
def inc (m : ℕ) : ℤ :=
  if m % 2 = 0 then
    (if m % 8 = 6 then 3 else if m % 8 = 0 then 6 else if m % 8 = 2 then 18 else -3)
  else
    (if m % 8 = 7 then 3 else if m % 8 = 1 then 15 else if m % 8 = 3 then 18 else 0)

/-- A261956(n), as computed by the entry's PARI program. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 9
  | 4 => 12
  | 5 => 18
  | n + 6 => a (n + 4) + inc (n + 6)

/-- Barker's generating function and recurrence. -/
theorem main :
    (PowerSeries.mk a * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      -(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1)) ∧
    (∀ n : ℕ, 13 < n → a n = a (n - 2) + a (n - 8) - a (n - 10)) := by
  sorry

end OMA.S_oeis_a261956
