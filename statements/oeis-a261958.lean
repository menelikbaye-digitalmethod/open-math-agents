import Mathlib

/-!
# A261958: Start with a single square for n=0; for the odd n-th generation add a square at each expandable vertex of the squares of the (n-1)-th generation (this is the "vertex to vertex" version); for the even n-th generation use the "side to vertex" version; a(n) is the number of squares added in the n-th generation.

Source: https://oeis.org/A261958
Credit: @marcusbuffett

Conjectures from Colin Barker, Sep 10 2015, in the formula section of A261958:
  a(n) = a(n-2)+a(n-8)-a(n-10) for n>10.
  G.f.: (x^10+4*x^9+3*x^8+4*x^7+4*x^6+16*x^5+12*x^4+12*x^3+11*x^2+4*x+1) /
    ((x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)).
`main` states both, as a conjunction, in this order.

The sequence is due to Kival Ngaokrajang (Sep 06 2015); offset 0, data 1, 4, 12, 16, 24, 32, 28,
36, 32, 44, 44, 56, 56, 72, ...

Modelling choices (the same kind of reading as the formalization of the triangle entry
https://oeis.org/A261954 of the same author and family, which models its growth process by the
explicit description in its own entry):
* The sequence is defined in the NAME line by a geometric growth process. It is modelled here
  by the entry's PARI program (by the author of the sequence), which prints 1, 4, 12 and then,
  for n >= 3, keeps one running value e for even n and one running value o for odd n: for even
  n it adds 12, 4, 4, 12 to e when n mod 8 = 4, 6, 0, 2, and for odd n it adds 12, 16, 4, 8 to o
  when n mod 8 = 3, 5, 7, 1, printing the updated value. Since e starts at a(2) = 12 and o at
  a(1) = 4, this is a(n) = a(n-2) + inc(n) for n >= 3. This reproduces the data of the entry.
* The recurrence is stated in `ℤ` (it has a minus sign) for every `n > 10`, as in the source.
* The g.f. is stated as an identity of formal power series over `ℤ` for `Sum_{n>=0} a(n) x^n`,
  multiplied out by the denominator `(x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)`.
-/

namespace OMA.S_oeis_a261958

open PowerSeries

/-- The increment of the PARI program at step n >= 3. -/
def inc (m : ℕ) : ℕ :=
  if m % 2 = 0 then
    (if m % 8 = 4 then 12 else if m % 8 = 6 then 4 else if m % 8 = 0 then 4 else 12)
  else
    (if m % 8 = 3 then 12 else if m % 8 = 5 then 16 else if m % 8 = 7 then 4 else 8)

/-- A261958(n), as computed by the entry's PARI program. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 12
  | n + 3 => a (n + 1) + inc (n + 3)

/-- Barker's recurrence and generating function. -/
theorem main :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 + 12 * X ^ 4 +
        12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1) := by
  sorry

end OMA.S_oeis_a261958
