import Mathlib

/-!
# A253688: The total number of pentagons in a variant of pentagon expansion (vertex-to-vertex, two consecutive vertices and one isolated vertex) after n iterations.

Source: https://oeis.org/A253688
Credit: @marcusbuffett

Conjectures from Colin Barker, Jan 09 2015, in the formula section of A253688:
  a(n) = (53-(-1)^n-38*n+12*n^2)/4 for n>5.
  a(n) = 2*a(n-1)-2*a(n-3)+a(n-4) for n>9.
  G.f.: -x*(2*x^8-2*x^7-2*x^6+2*x^5+4*x^4+3*x^3+2*x^2+2*x+1) / ((x-1)^3*(x+1)).
`main` states all three, as a conjunction, in this order.

The sequence is due to Kival Ngaokrajang (Jan 09 2015); offset 1, data 1, 4, 10, 21, 39, 64, 94,
129, 171, 218, 272, 331, ...

Formalization notes (the same reading as the formalization of the sister entry
https://oeis.org/A253687, the side-to-side variant):
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: an increment `d n` (2, 3, 5, 7, 7, 5 for n = 2, ..., 7, and for
  n ≥ 8: 5 for even n and 7 for odd n), a running sum `b n = 1 + d 2 + ... + d n` (the program's
  variable a), and a(n) = b 1 + ... + b n (the program's variable p). This reproduces all 50 terms
  of the data (n = 1..50). `a 0 = 0` and `b 0 = 0` are placeholders for the term the entry does
  not have.
* The closed form is stated in `ℤ` with both sides multiplied by 4, for every n > 5.
* The recurrence is stated in `ℤ` for every n > 9, as in the entry.
* The generating function has the factor x, so it is the series `∑ a(n) x^n` with a(0) = 0, the
  placeholder. Since the denominator `(x-1)^3*(x+1)` has constant term -1, the identity is stated
  as `A(X) * ((X - 1)^3 * (X + 1)) = -(X * (2X^8 - 2X^7 - 2X^6 + 2X^5 + 4X^4 + 3X^3 + 2X^2 + 2X
  + 1))` in `PowerSeries ℤ`.
-/

namespace OMA.S_oeis_a253688

open PowerSeries

/-- The increment of the program at step n. -/
def d (n : ℕ) : ℕ :=
  if n < 3 then 2 else if n < 4 then 3 else if n < 5 then 5 else if n < 6 then 7
  else if n < 7 then 7 else if n < 8 then 5 else if n % 2 = 0 then 5 else 7

/-- The program's inner running sum (its variable `a`). -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b (n + 1) + d (n + 2)

/-- A253688(n): the program's outer running sum (its variable `p`). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + b (n + 1)

/-- Barker's three conjectures: the closed form for n > 5, the recurrence for n > 9, and the
generating function. -/
theorem main :
    (∀ n : ℕ, 5 < n → 4 * (a n : ℤ) = 53 - (-1) ^ n - 38 * n + 12 * n ^ 2) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1)) =
      -(X * (2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 +
        2 * X ^ 2 + 2 * X + 1))) := by
  sorry

end OMA.S_oeis_a253688
