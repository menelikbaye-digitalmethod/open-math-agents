import Mathlib

/-!
# OEIS A352542: trajectory of 89 under half-if-even, add-largest-anagram-if-odd

Source: https://oeis.org/A352542
Credit: Sudharsan Rajendiran

A352542 is the trajectory of 89 under the map A352544: `x -> x/2` if `x` is even, and
`x -> x + A004186(x)` if `x` is odd, where A004186(x) is the largest anagram of `x` (its digits in
decreasing order) (offset 0; data 89, 187, 1058, 529, 1481, 9892, ...). The entry (M. F. Hasler)
conjectures (i) that there is a strictly increasing sequence `b(k)` (beginning 32, 37, 46, 52, 88,
91, 118, 122, 141, ...) such that all terms `a(n)` with `n ≥ b(k)` have more than `k` digits 0, and
(ii) that `a(n+1) > 9 a(n)` for all `n > 50`.

Conventions: (i) is equivalent to: for every `k` there is `B` with more than `k` zero digits in
`a(n)` for all `n ≥ B` (an increasing choice of the `B` can always be made); the particular listed
values of `b(k)` are not part of the statement. Decimal digits come from `Nat.digits 10`
(little-endian), so sorting them in increasing order and reading with `Nat.ofDigits 10` gives the
largest anagram.
-/

namespace OMA.S_oeis_a352542

/-- A004186: the digits of `x` in decreasing order. -/
def anagram (x : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≤ ·))

/-- The map A352544. -/
def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x + anagram x

/-- A352542(n). -/
def a : ℕ → ℕ
  | 0 => 89
  | n + 1 => step (a n)

/-- The number of decimal digits 0 of `x`. -/
def zeros (x : ℕ) : ℕ := (Nat.digits 10 x).count 0

theorem main :
    (∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → k < zeros (a n)) ∧
      (∀ n : ℕ, 50 < n → 9 * a n < a (n + 1)) := by
  sorry

end OMA.S_oeis_a352542
