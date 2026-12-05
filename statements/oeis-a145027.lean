import Mathlib

/-!
# A145027: a(n) = a(n-1) + a(n-2) + a(n-3) with a(1) = 2, a(2) = 3, a(3) = 4.

Source: https://oeis.org/A145027
Credit: @Dolcruz

Comment of R. J. Mathar, Jan 30 2011, in the entry: "If the conjectured recurrence in
A000382 is correct, then a(n) = A000382(n+2) - A000382(n+1), n>=4."

Formalization notes:
* `a` is A145027 with its offset 1: a(1) = 2, a(2) = 3, a(3) = 4 and
  a(n) = a(n-1) + a(n-2) + a(n-3) for n >= 4. The value at 0 is outside the offset and
  never used by the statement (the recurrence reaches only indices 1, 2, 3, ...).
* `A000382` is A000382 ("Restricted permutations") exactly as in the merged statement
  `statements/oeis-a000382.lean` (credit there: @maxarndt132-svg): the fourth coordinate in the
  matrix branch of Alois P. Heinz's Maple program of the entry, which produces the listed terms
  6, 11, 20, 36, 65, 119, ... from offset 4.
* The hypothesis of `main` is "the conjectured recurrence in A000382", stated as in the merged
  statement of oeis-a000382: a(n) = a(n-1) + a(n-2) + a(n-3) - 2 for n >= 8 (at n = 7 the
  recurrence fails on the listed terms, 20 + 11 + 6 - 2 = 35 while a(7) = 36).
* The conclusion is the comment's identity, for every n >= 4, in the integers.
-/

namespace OMA.S_oeis_a145027

/-- A145027, offset 1: a(1) = 2, a(2) = 3, a(3) = 4, a(n) = a(n-1) + a(n-2) + a(n-3). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | n + 4 => a (n + 3) + a (n + 2) + a (n + 1)

/-- The row vector after `k` multiplications in Alois P. Heinz's Maple program for A000382. -/
def matrixRow : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (11, 7, 4, 2)
  | k + 1 =>
      let (w, x, y, z) := matrixRow k
      (2 * w - z, w, x, y)

/-- A000382 (offset 4), as in the merged statement of oeis-a000382. -/
def A000382 (n : ℕ) : ℤ :=
  if n < 4 then 0
  else if n = 4 then 6
  else (matrixRow (n - 2)).2.2.2

/-- Mathar's comment: if the conjectured recurrence of A000382 holds, then
a(n) = A000382(n+2) - A000382(n+1) for n >= 4. -/
theorem main :
    (∀ n : ℕ, 8 ≤ n → A000382 n = A000382 (n - 1) + A000382 (n - 2) + A000382 (n - 3) - 2) →
      ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = A000382 (n + 2) - A000382 (n + 1) := by
  sorry

end OMA.S_oeis_a145027
