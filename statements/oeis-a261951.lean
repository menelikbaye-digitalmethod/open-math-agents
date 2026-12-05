import Mathlib

/-!
# A261951: Triangles added in the n-th generation of the "vertex to vertex" (odd n) / "vertex to side" (even n) triangle expansion.

Source: https://oeis.org/A261951
Credit: @ivillar

Status: open conjecture (Colin Barker, Sep 10 2015)

Name of the entry: Start with a single equilateral triangle for n=0; for the odd n-th generation
add a triangle at each expandable vertex of the triangles of the (n-1)-th generation (this is the
"vertex to vertex" version); for the even n-th generation use the "vertex to side" version; a(n)
is the number of triangles added in the n-th generation.
The sequence is due to Kival Ngaokrajang (Sep 06 2015); offset 0, data 1, 3, 9, 12, 24, 24, 39,
27, 54, 33, 69, 42, 84, ...

Conjectures from Colin Barker, Sep 10 2015, in the formula section of A261951:
a(n) = a(n-2)+a(n-8)-a(n-10) for n>10.
G.f.: (7*x^10+3*x^9+14*x^8+3*x^7+15*x^6+12*x^5+15*x^4+9*x^3+8*x^2+3*x+1) /
((x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)).

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: a(0), a(1), a(2) = 1, 3, 9, and for n ≥ 3, a(n) = a(n-2) + `inc n`,
  where the increment is 15 for even n, and 6, 9, 12, 3 for n ≡ 1, 3, 5, 7 (mod 8). This
  reproduces all 49 terms of the data (n = 0..48).
* The statement is the conjunction of Barker's two conjectures: the recurrence, stated in `ℤ`
  for every n > 10, and the g.f. Sum_{n>=0} a(n) x^n, stated as an identity of formal power
  series over `ℤ` with the denominator cleared (the denominator has constant coefficient 1).
-/

namespace OMA.S_oeis_a261951

open PowerSeries

/-- The increment of the entry's program at generation n (n ≥ 3). -/
def inc (n : ℕ) : ℕ :=
  if n % 2 = 0 then 15 else if n % 8 = 1 then 6 else if n % 8 = 3 then 9
  else if n % 8 = 5 then 12 else 3

/-- A261951(n), following the entry's PARI program. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | n + 3 => a (n + 1) + inc (n + 3)

/-- Barker's conjectures: the recurrence for n > 10 and the g.f. -/
theorem main :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 +
        9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 := by
  sorry

end OMA.S_oeis_a261951
