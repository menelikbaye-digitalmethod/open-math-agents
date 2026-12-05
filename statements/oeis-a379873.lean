import Mathlib

/-!
# A379873: the nonnegative values of the square-step walk A377091

Source: https://oeis.org/A379873
Credit: @jarrettbranch

A379873 lists the nonnegative values in A377091, in order of appearance (offset 0). A377091 is
`a(0) = 0`, and for `n > 0`, `a(n)` is the least integer (in absolute value) not yet in the sequence
such that the absolute difference of `a(n-1)` and `a(n)` is a square; in case of a tie, preference
is given to the positive value. The entry records: *Conjecture: this sequence is a permutation of
the nonnegative integers.*

Conventions:
* The candidates are ordered by absolute value with the positive one first, i.e. by the code
  `0, 1, -1, 2, -2, ...`: `decode k = (k + 1) / 2` for odd `k` and `-(k / 2)` for even `k`. The
  next term of A377091 is `decode` of the least code whose integer is unused and differs from the
  previous term by a positive square (the difference is nonzero, since the value is unused). A
  large square step always works, so `sInf` is the actual minimum.
* `walk n` is the list `[a(0), ..., a(n)]` of A377091. Its values are distinct by construction, so
  A379873 is a permutation of the nonnegative integers exactly when every nonnegative integer
  occurs in A377091. `main` states this.
-/

namespace OMA.S_oeis_a379873

/-- The integers in the order `0, 1, -1, 2, -2, ...`. -/
def decode (k : ℕ) : ℤ := if k % 2 = 1 then ((k + 1) / 2 : ℕ) else -((k / 2 : ℕ) : ℤ)

/-- `walk n = [a(0), ..., a(n)]` for A377091. -/
noncomputable def walk : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let L := walk n
    let prev := L.getLast?.getD 0
    L ++ [decode (sInf {k | decode k ∉ L ∧ ∃ c : ℕ, 0 < c ∧ |prev - decode k| = (c : ℤ) ^ 2})]

/-- OEIS A379873 conjecture: every nonnegative integer appears in A377091 (so A379873 is a
permutation of the nonnegative integers). -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, (m : ℤ) ∈ walk n := by
  sorry

end OMA.S_oeis_a379873
