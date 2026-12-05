import Mathlib

/-!
# A261957: Triangles added in the n-th generation of the "vertex to side" (odd n) / "side to side" (even n) triangle expansion.

Source: https://oeis.org/A261957
Credit: @ivillar

Status: false as stated (counterexample: the constant coefficient of the g.f. identity; the g.f.
gives a(0) = -1, but a(0) = 1), kept as the target of a disproof.

Name of the entry: Start with a single equilateral triangle for n=0; for the odd n-th generation
add a triangle at each expandable side of the triangles of the (n-1)-th generation (this is the
"vertex to side" version); for the even n-th generation use the "side to side" version; a(n) is
the number of triangles added in the n-th generation.
The sequence is due to Kival Ngaokrajang (Sep 06 2015); offset 0, data 1, 3, 9, 12, 24, 12, 24,
18, 36, 33, 57, 45, 81, ...

Conjectures from Colin Barker, Sep 10 2015, in the formula section of A261957:
a(n) = a(n-2)+a(n-8)-a(n-10) for n>14.
G.f.: (3*x^14+9*x^13-9*x^12-3*x^11-13*x^10-12*x^9-11*x^8-6*x^7-15*x^4-9*x^3-8*x^2-3*x-1) /
((x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)).

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: a(0..6) = 1, 3, 9, 12, 24, 12, 24, and for n ≥ 7, a(n) = a(n-2) plus
  an increment that depends on n mod 8: +12, +15, +21, +12, +24, -9, -3, +6 for
  n ≡ 0, 1, ..., 7 (mod 8). This reproduces all 50 terms of the data (n = 0..49); each subtraction
  is applied to a term larger than the amount subtracted, so the truncated subtraction in `ℕ`
  is exact.
* The statement is the conjunction of Barker's two conjectures: the recurrence, stated in `ℤ`
  for every n > 14, and the g.f., Sum_{n>=0} a(n) x^n, stated as an identity of formal power
  series over `ℤ` with the denominator cleared (the denominator has constant coefficient 1).
* As printed, the numerator has constant coefficient -1, so the g.f. gives the negatives of the
  terms (-1, -3, -9, ...); the recurrence agrees with the data for every listed n > 14.
-/

namespace OMA.S_oeis_a261957

open PowerSeries

/-- A261957(n), following the entry's PARI program. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | 3 => 12
  | 4 => 24
  | 5 => 12
  | 6 => 24
  | n + 7 =>
    if (n + 7) % 8 = 0 then a (n + 5) + 12
    else if (n + 7) % 8 = 1 then a (n + 5) + 15
    else if (n + 7) % 8 = 2 then a (n + 5) + 21
    else if (n + 7) % 8 = 3 then a (n + 5) + 12
    else if (n + 7) % 8 = 4 then a (n + 5) + 24
    else if (n + 7) % 8 = 5 then a (n + 5) - 9
    else if (n + 7) % 8 = 6 then a (n + 5) - 3
    else a (n + 5) + 6

/-- Barker's conjectures: the recurrence for n > 14 and the g.f. -/
theorem main :
    (∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      3 * X ^ 14 + 9 * X ^ 13 - 9 * X ^ 12 - 3 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 -
        11 * X ^ 8 - 6 * X ^ 7 - 15 * X ^ 4 - 9 * X ^ 3 - 8 * X ^ 2 - 3 * X - 1 := by
  sorry

end OMA.S_oeis_a261957
