import Mathlib

/-!
# A056929: Difference between n^2 and average of smallest prime greater than n^2 and largest prime less than n^2.

Source: https://oeis.org/A056929
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A056929 (Bill McEachen, Dec 12 2022):
`Conjecture: the most frequent value will be 1 (including sequence variants with any even power n^2k).`

Conventions:
* The sequence A056929 has offset 2 (data 0, 0, 1, -1, 2, -1, 0, 0, 1, 1, 0, -1, 1, 0, 2, ...),
  corresponding to `k = 1` and `n >= 2` (`n = 1` is excluded since there is no prime less than 1).
* For `k >= 1` and `n >= 2`, `n ^ (2 * k) >= 4`, so both `largestPrimeBelow (n ^ (2 * k))` (the
  largest prime strictly less than `n ^ (2 * k)`, via `Nat.findGreatest Nat.Prime (m - 1)`) and
  `smallestPrimeAbove (n ^ (2 * k))` (the smallest prime strictly greater than `n ^ (2 * k)`, via
  `Nat.find (Nat.exists_infinite_primes (m + 1))`) are odd primes (`>= 3` and `>= 5`). Hence their
  sum is even, so natural-number division by 2 gives their exact integer average.
* `a k n` is the integer difference `n ^ (2 * k) - (p^- + p^+) / 2`, computed in `ℤ` so negative
  values are preserved without truncation.
* Because every fixed integer value has asymptotic density 0 as prime gaps grow, `the most
  frequent value will be 1` is formalized as: for each `k >= 1`, for all sufficiently large `N`,
  the count `freq k N 1` of indices `2 <= n <= N` with `a k n = 1` strictly exceeds `freq k N v`
  for every integer `v != 1` (i.e., `1` is eventually the unique mode of the prefix `2..N`).
-/

namespace OMA.S_oeis_a056929

/-- The largest prime strictly less than `m` (meaningful for `m >= 3`). -/
def largestPrimeBelow (m : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (m - 1)

/-- The smallest prime strictly greater than `m`. -/
def smallestPrimeAbove (m : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (m + 1))

/-- The n-th term of the `n^(2k)` variant of A056929 (offset 2; `k = 1` gives A056929). -/
def a (k n : ℕ) : ℤ :=
  ((n ^ (2 * k) : ℕ) : ℤ) -
    (((largestPrimeBelow (n ^ (2 * k)) + smallestPrimeAbove (n ^ (2 * k))) / 2 : ℕ) : ℤ)

/-- The number of indices `n` in `{2, ..., N}` where `a k n = v`. -/
def freq (k N : ℕ) (v : ℤ) : ℕ :=
  ((Finset.Icc 2 N).filter (fun n => a k n = v)).card

/-- The conjecture recorded in A056929. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ v : ℤ, v ≠ 1 → freq k N v < freq k N 1 := by
  sorry

end OMA.S_oeis_a056929
