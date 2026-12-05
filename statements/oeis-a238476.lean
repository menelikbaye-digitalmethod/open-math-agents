import Mathlib

/-!
# A238476: start numbers for the Collatz pattern ud^(2n-1) ending in an odd number

Source: https://oeis.org/A238476
Name: Rectangular array with all start numbers Mo(n, k), k >= 1, for the Collatz operation
ud^(2*n-1), n >= 1, ending in an odd number, read by antidiagonals.
Author of the entry: Wolfdieter Lang, Mar 10 2014 (following M. Trümper).

Claim (from the entry, comments, verbatim): The two operations on natural numbers m used in
the Collatz 3x+1 conjecture are here denoted (with M. Trümper, see the link) by u for 'up'
and d for 'down': u m = 3*m+1, if m is odd, and d m = m/2 if m is even. The present array
gives all start numbers Mo(n, k), k >= 1, for Collatz sequences following the pattern (word)
ud^(2*n-1), with n >= 1, ending in an odd number. This end number does not depend on n and
it is given by No(k) = 6*k - 1. This Collatz sequence has length 1 + (1 + 2*n - 1) = 2*n + 1.

Formula (from the entry): Mo(n, k) = 2^(2*n)*k - (2^(2*n-1)+1)/3 for n >= 1 and k >= 1.

Formalization notes.
* `collatz m` is the Collatz map: `m/2` for even `m` (the operation d), `3m+1` for odd
  `m` (the operation u).
* A start number `m` follows the word `ud^(2n-1)` when `m` is odd (so u applies), the
  next `2n-1` numbers `collatz^[j] m`, `1 ≤ j ≤ 2n-1`, are even (so each of the `2n-1`
  steps d applies), and the sequence ends in an odd number: the last member
  `collatz^[2n] m` (the sequence `m, ..., collatz^[2n] m` has length `2n+1`) is odd.
* `Mo n k` is the closed form of the entry, computed in the integers (the division by 3
  is exact for `n ≥ 1`).
* The statement: for every `n ≥ 1`, the start numbers following `ud^(2n-1)` and ending in
  an odd number are exactly the numbers `Mo n k`, `k ≥ 1` (all natural numbers `m` are
  allowed; `m = 0` is even, so it is not a start number), and the end number for
  `Mo n k` is `No(k) = 6k - 1`.
-/

namespace OMA.S_oeis_a238476

/-- The Collatz map: d on even numbers, u on odd numbers. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- `m` follows the pattern ud^(2n-1) and the sequence ends in an odd number. -/
def Follows (n m : ℕ) : Prop :=
  m % 2 = 1 ∧ (∀ j ∈ Finset.Icc 1 (2 * n - 1), collatz^[j] m % 2 = 0) ∧
    collatz^[2 * n] m % 2 = 1

/-- The array entry Mo(n, k) = 2^(2n)*k - (2^(2n-1)+1)/3. -/
def Mo (n k : ℕ) : ℤ := 2 ^ (2 * n) * (k : ℤ) - (2 ^ (2 * n - 1) + 1) / 3

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ, Follows n m ↔ ∃ k : ℕ, 1 ≤ k ∧ (m : ℤ) = Mo n k) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, (m : ℤ) = Mo n k →
      (collatz^[2 * n] m : ℤ) = 6 * (k : ℤ) - 1) := by
  sorry

end OMA.S_oeis_a238476
