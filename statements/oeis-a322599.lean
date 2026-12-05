import Mathlib

/-!
# A322599: a(n) is the number of unlabeled rank-3 graded lattices with 4 coatoms and n atoms.

Source: https://oeis.org/A322599
Credit: @ivillar

Status: open conjecture (Colin Barker, Dec 19 2018). Here the g.f. and the recurrence are derived
from the closed form recorded in the entry, which is used as the definition (as for the adjacent
row A322598).

A322599 (offset 1, Jukka Kohonen, Dec 19 2018): data 1, 4, 13, 34, 68, 121, 197, 299, 432, 600,
806, 1055, ...

Formula section of the entry:
a(n) = (97/144)n^3 - (5/6)n^2 + [44/48, 47/48]n + [0, 13, 8, -45, 40, -19, 0, -5, 8, -27, 40,
-37]/72. The value of the first bracket depends on whether n is even or odd. The value of the
second bracket depends on whether (n mod 12) is 0, 1, 2, ..., 11.
Conjectures from Colin Barker, Dec 19 2018:
(1) G.f.: x*(1 + 3*x + 8*x^2 + 17*x^3 + 21*x^4 + 21*x^5 + 16*x^6 + 7*x^7 + 3*x^8) /
((1 - x)^4*(1 + x)^2*(1 + x^2)*(1 + x + x^2)).
(2) a(n) = a(n-1) + a(n-2) - 2*a(n-5) + a(n-8) + a(n-9) - a(n-10) for n>10.

Formalization: a(n) is the closed form of the entry, in ℚ (the first bracket is 44/48 for even n
and 47/48 for odd n; the second is indexed by n mod 12). It reproduces all 41 terms of the data
(n = 1..41) and gives a(0) = 0, in agreement with the g.f., which has no constant term. (1) is
stated with the denominator cleared, as an identity of formal power series over ℚ. (2) is stated
for n ≥ 11. `main` is the conjunction.
-/

namespace OMA.S_oeis_a322599

open PowerSeries

/-- The second bracket of the closed form, indexed by n mod 12. -/
def c2 (n : ℕ) : ℚ :=
  if n % 12 = 0 then 0 else if n % 12 = 1 then 13 else if n % 12 = 2 then 8
  else if n % 12 = 3 then -45 else if n % 12 = 4 then 40 else if n % 12 = 5 then -19
  else if n % 12 = 6 then 0 else if n % 12 = 7 then -5 else if n % 12 = 8 then 8
  else if n % 12 = 9 then -27 else if n % 12 = 10 then 40 else -37

/-- The closed form of the entry: a(n) = (97/144)n^3 - (5/6)n^2 + [44/48, 47/48]n + c2(n)/72. -/
def a (n : ℕ) : ℚ :=
  97 / 144 * (n : ℚ) ^ 3 - 5 / 6 * (n : ℚ) ^ 2 + (if n % 2 = 0 then 44 / 48 else 47 / 48) * (n : ℚ) +
    c2 n / 72

/-- The g.f. and the recurrence of Colin Barker for A322599. -/
theorem main :
    (PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) =
      X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7 +
        3 * X ^ 8)) ∧
    (∀ n : ℕ, 11 ≤ n → a n = a (n - 1) + a (n - 2) - 2 * a (n - 5) + a (n - 8) + a (n - 9) -
      a (n - 10)) := by
  sorry

end OMA.S_oeis_a322599
