import Mathlib

/-!
# A350455: T(n,k) is the k-th semiprime whose sum of prime factors equals 2n, triangle T(n,k), n>=2, 1<=k<=A045917(n), read by rows.

Source: https://oeis.org/A350455
Credit: @sobrien032

Conjecture: "Assuming Goldbach's conjecture, no row is empty."

The strong form of Goldbach's conjecture used here says that every even natural
number at least 4 is the sum of two primes, which may be equal.

A semiprime is a product of two primes, with multiplicity. For `n ≥ 2`, row `n`
lists the products `p * (2 * n - p)` for `2 ≤ p ≤ n` whenever both factors are
prime. The entry's Maple program increases the smaller factor `p`, so the products
are in increasing order. Each unordered pair occurs once, including
`p = 2 * n - p` when `n` is prime. The subtraction is exact because `p ≤ n`.

The OEIS offset `2,1` starts the rows at `n = 2` and records that the first flattened
term of absolute value greater than 1 is at position 1 (the value is 4). The one-based
entry `T(n,k)` is the element at zero-based list index `k - 1`, for
`1 ≤ k ≤ A045917(n)`, where A045917 counts unordered pairs of primes summing to `2n`
and equals the row length. The triangle is read by concatenating rows in increasing `n`.
-/

namespace OMA.S_oeis_a350455

/-- The strong Goldbach conjecture, allowing the two primes to coincide. -/
def Goldbach : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

/-- Row `n` of A350455, with one product for each qualifying smaller prime factor. -/
def row (n : ℕ) : List ℕ :=
  (List.range' 2 (n - 1)).filterMap fun p =>
    if p.Prime ∧ (2 * n - p).Prime then some (p * (2 * n - p)) else none

/-- Assuming Goldbach's conjecture, every row of A350455 is nonempty. -/
theorem main : Goldbach → ∀ n : ℕ, 2 ≤ n → row n ≠ [] := by
  sorry

end OMA.S_oeis_a350455
