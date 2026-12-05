import Mathlib

/-!
# A238475: start numbers for the Collatz pattern ud^(2n) ending in an odd number

Source: https://oeis.org/A238475
Author of the entry: Wolfdieter Lang, Mar 10 2014 (following M. Trümper).

Claim (from the entry, comments): "The two operations on natural numbers m used in the
Collatz 3x+1 conjecture (see the links) are here (following the M. Trümper reference)
denoted by u for 'up' and d for 'down': u m = 3*m+1, if m is odd, and d m = m/2 if m is
even. The present array gives all positive start numbers Me(n, k), k >= 1, for Collatz
sequences following the pattern (word) ud^(2*n), for n >= 1, which end in an odd number.
The end number does not depend on n and it is given by Ne(k) = 6*k - 5."
Formula: "Me(n, k) = 2^(2*n+1)*k - (5*2^(2*n)+1)/3 for n >= 1 and k >= 1."

Formalization notes.
* `collatz m` is the Collatz map: `m/2` for even `m` (the operation d), `3m+1` for odd
  `m` (the operation u).
* A start number `m` follows the word `ud^(2n)` when `m` is odd (so u applies), the
  next `2n` numbers `collatz^[j] m`, `1 ≤ j ≤ 2n`, are even (so each of the `2n`
  steps d applies), and the sequence ends in an odd number: `collatz^[2n+1] m` is odd.
* `Me n k` is the closed form of the entry, computed in the integers (the division by 3
  is exact).
* The statement: for every `n ≥ 1`, the positive start numbers following `ud^(2n)` and
  ending in an odd number are exactly the numbers `Me n k`, `k ≥ 1`, and the end number
  for `Me n k` is `6k - 5`.
-/

namespace OMA.S_oeis_a238475

/-- The Collatz map: d on even numbers, u on odd numbers. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- `m` follows the pattern ud^(2n) and the sequence ends in an odd number. -/
def Follows (n m : ℕ) : Prop :=
  m % 2 = 1 ∧ (∀ j ∈ Finset.Icc 1 (2 * n), collatz^[j] m % 2 = 0) ∧
    collatz^[2 * n + 1] m % 2 = 1

/-- The array entry Me(n, k) = 2^(2n+1)*k - (5*2^(2n)+1)/3. -/
def Me (n k : ℕ) : ℤ := 2 ^ (2 * n + 1) * (k : ℤ) - (5 * 2 ^ (2 * n) + 1) / 3

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ, 0 < m → (Follows n m ↔ ∃ k : ℕ, 1 ≤ k ∧ (m : ℤ) = Me n k)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, (m : ℤ) = Me n k →
      (collatz^[2 * n + 1] m : ℤ) = 6 * (k : ℤ) - 5) := by
  sorry

end OMA.S_oeis_a238475
