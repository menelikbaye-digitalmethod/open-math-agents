import Mathlib

/-!
# A230550: Voids left after packing twin hearts patterns into n X n coins

Source: https://oeis.org/A230550
Author of the entry: Kival Ngaokrajang, Oct 23 2013.

Conjecture (from the entry): G.f.: x^2 * (-2*x^10 + x^9 + 2*x^8 + 8*x^7 + 11*x^6 + 8*x^5 +
6*x^4 + 7*x^3 + 4*x^2 + 2*x + 1)/((1+x^3)*(1-x^3)^2*(1-x^2)) (conjectured). - Ralf Stephan,
Oct 30 2013

Formalization notes.
* Offset 2 (a(2) = 1, a(3) = 2, a(4) = 5, ...). The sequence is defined in the entry by its
  Small Basic program, which is transcribed here: starting from col = 1, row = 0, for
  n = 2, 3, ... it increments col when n >= 4 is even and row when n >= 3 is divisible by 3,
  and prints V = (n-1) * (n-1) - (col * row + add) * 2, where add = 1 when
  (n mod 2) * (n mod 3) is nonzero and 0 otherwise. `col n` and `row n` are the values of the
  two counters after step n (steps 0 and 1 never change them, so starting the recursion at 0
  is the same as starting the loop at 2).
* The values are computed in ℤ, as in the program, so no truncated subtraction occurs.
* The g.f. has the factor x^2, so it is the g.f. of the sequence with a(0) = a(1) = 0;
  `a n` is defined as 0 for n < 2.
* The g.f. is stated as an equality of formal power series over ℚ; the denominator has
  constant term 1, so it is invertible and `⁻¹` is its inverse.
-/

namespace OMA.S_oeis_a230550

/-- The counter `col` of the program after step `n`. -/
def col : ℕ → ℕ
  | 0 => 1
  | n + 1 => col n + if 4 ≤ n + 1 ∧ (n + 1) % 2 = 0 then 1 else 0

/-- The counter `row` of the program after step `n`. -/
def row : ℕ → ℕ
  | 0 => 0
  | n + 1 => row n + if 3 ≤ n + 1 ∧ (n + 1) % 3 = 0 then 1 else 0

/-- A230550(n) for n >= 2 (the value V printed by the program at step n), and 0 for n < 2. -/
def a (n : ℕ) : ℤ :=
  if n < 2 then 0
  else ((n : ℤ) - 1) * ((n : ℤ) - 1) -
    ((col n : ℤ) * (row n : ℤ) + if n % 2 * (n % 3) ≠ 0 then 1 else 0) * 2

open PowerSeries in
theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 2 * (-2 * X ^ 10 + X ^ 9 + 2 * X ^ 8 + 8 * X ^ 7 + 11 * X ^ 6 + 8 * X ^ 5 +
          6 * X ^ 4 + 7 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) *
        ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2))⁻¹ := by
  sorry

end OMA.S_oeis_a230550
