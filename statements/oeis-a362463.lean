import Mathlib

/-!
# A362463: Gilbreath's conjecture for the primes preceded by 1

Source: https://oeis.org/A362463
Credit: @Jakeybakeypants

A362463 is the array whose leading row is A008578 (the primes "as they were in
the 19th century": 1, 2, 3, 5, 7, 11, ...) and in which every following row gives
the absolute values of the differences of the previous row:

    1 2 3 5 7 11 13 ...
    1 1 2 2 4  2 ...
    0 1 0 2 2 ...
    1 1 2 0 ...
    0 1 2 ...

Comments section of the entry:
  Analogous to A036262. The Gilbreath conjecture is that the initial terms of
  the rows are 1,(1,0)* = A135528.

Here 1,(1,0)* is the sequence 1, 1, 0, 1, 0, 1, 0, ... (A135528): the leading
row and every odd-numbered later row start with 1, and every even-numbered
later row starts with 0, the rows being numbered 0, 1, 2, ... from the top.

Formalization.
* `p n` is A008578 with index starting at 0: `p 0 = 1` and `p (n+1)` is the
  `(n+1)`-st prime.
* `row k n` is the `n`-th element (from 0) of row `k` (from 0).
* `main`: the initial term of row `k` is 1 if `k = 0` or `k` is odd, and 0 if
  `k` is even and positive.
-/

namespace OMA.S_oeis_a362463

/-- A008578 with index starting at 0: 1, 2, 3, 5, 7, 11, ... -/
noncomputable def p : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.nth Nat.Prime n

/-- The array A362463: row 0 is `p`, and each later row consists of the absolute
differences of consecutive elements of the previous row. -/
noncomputable def row : ℕ → ℕ → ℕ
  | 0, n => p n
  | k + 1, n => Int.natAbs ((row k (n + 1) : ℤ) - (row k n : ℤ))

/-- The initial terms of the rows are 1, 1, 0, 1, 0, 1, 0, ... (A135528). -/
theorem main : ∀ k : ℕ, row k 0 = if k = 0 ∨ k % 2 = 1 then 1 else 0 := by
  sorry

end OMA.S_oeis_a362463
