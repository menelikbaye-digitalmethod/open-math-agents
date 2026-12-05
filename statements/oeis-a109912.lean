import Mathlib

/-!
# OEIS A109912: least multiple not divisible by 5 with no common digit

Source: https://oeis.org/A109912
Credit: Sudharsan Rajendiran

A109912 (offset 0): beginning with a(0) = 1, a(n+1) is the least multiple of a(n) not divisible
by 5 such that no digit is common between a(n) and a(n+1). William Rex Marshall conjectured
(Jul 19 2005) that the sequence is infinite, with terms from a(12) onwards alternating between
integers with the four digits 4, 5, 6, 9 and integers with the remaining six digits 0, 1, 2, 3, 7, 8.
We state both parts as a conjunction.

Conventions: digits are decimal (`Nat.digits 10`). `next x` is the least `m` with `x ∣ m`,
`¬ 5 ∣ m` and no decimal digit shared with `x`, or `0` if no such `m` exists (the sequence then
terminates; `0` is never a valid term since `5 ∣ 0`, and `next 0 = 0`). So the sequence is infinite
iff `a n ≠ 0` for all `n`. Starting from a(12) = 46655946694656, even-indexed terms use only digits in
{4,5,6,9} and odd-indexed terms only digits in {0,1,2,3,7,8}.
-/

namespace OMA.S_oeis_a109912

/-- `m` is an admissible successor of `x`. -/
def Valid (x m : ℕ) : Prop :=
  x ∣ m ∧ ¬ 5 ∣ m ∧ Disjoint (Nat.digits 10 x).toFinset (Nat.digits 10 m).toFinset

open Classical in
/-- The least admissible successor of `x`, or `0` if there is none. -/
noncomputable def next (x : ℕ) : ℕ :=
  if h : ∃ m, Valid x m then Nat.find h else 0

/-- A109912(n), with `0` meaning that the sequence has already terminated. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (a n)

theorem main :
    (∀ n : ℕ, a n ≠ 0) ∧
    ∀ n : ℕ, 12 ≤ n →
      (Even n → (Nat.digits 10 (a n)).toFinset ⊆ {4, 5, 6, 9}) ∧
      (Odd n → (Nat.digits 10 (a n)).toFinset ⊆ {0, 1, 2, 3, 7, 8}) := by
  sorry

end OMA.S_oeis_a109912
