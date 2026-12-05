import Mathlib

/-!
# A202998: Rees's conjecture on primes between consecutive multiples of `n`

Source: https://oeis.org/A202998
Credit: @trnorga

`a(n)` (OEIS A202998) is the previous integer to `m^2/n`, where `m` is the next odd prime after
`n` (`n` itself excluded) and the previous integer of a rational is its floor, minus one when that
floor is exact. The entry's definition section records

  `a(n) = previousinteger(nextprime(n)^2/n)`.

In Lean, `nextOddPrime n` is the least odd prime strictly greater than `n` (so `n = 1` gives `3`,
`n = 2` gives `3`, `n = 3` gives `5`), and `a n` is `m^2 / n` rounded down, decreased by one when
`n` divides `m^2`. This reproduces all 1000 terms of the b-file `b202998.txt` exactly.

The first comment (Michael B. Rees, Dec 2011) states the conjecture

  `A110835(n) >= a(n) >= n` for every `n > 0`,

where `A110835(n)` measures how far the arithmetic progression `n, 2n, 3n, ...` keeps hitting
primes. The second comment spells the interesting half out as Rees's conjecture:

  for every `n >= 1` and every `k` with `1 < k < m^2/n`, where `m` is the next odd prime after `n`
  (`n` excluded), there exists a prime number between `(k-1)*n` and `k*n` (inclusively).

`main` is exactly that sentence. Since `n > 0`, the rational inequality `k < m^2/n` is equivalent
to `k * n < m^2`, which is how it is stated here; `a n` is the largest `k` with `k * n < m^2`, so
`main` also says that each interval `[(k-1)n, kn]` with `2 <= k <= a n` contains a prime, i.e. that
the prime-detecting part of `A110835(n)` reaches at least `a(n)`.

The companion inequality `a(n) >= n` is elementary (`m > n` gives `m^2/n > n`) and is not part of
`main`; `main` is only the prime-existence conjecture.

Checked: the b-file's 1000 terms agree with `a`, and all 8,045,263 pairs `(n, k)` with
`n <= 4000` and `2 <= k` and `k * n < nextOddPrime n ^ 2` contain a prime in `[(k-1)n, kn]`.
-/

namespace OMA.S_oeis_a202998

/-- The least odd prime strictly greater than `n`: OEIS's `nextprime(n)` with `n` excluded. -/
def nextOddPrime (n : ℕ) : ℕ :=
  Nat.find (p := fun p => n < p ∧ Nat.Prime p ∧ p ≠ 2) (by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (n + 3)
    exact ⟨p, by omega, hpr, by omega⟩)

/-- OEIS A202998: the previous integer to `m^2 / n`, where `m` is the next odd prime after `n`. -/
def a (n : ℕ) : ℕ :=
  if n ∣ nextOddPrime n * nextOddPrime n then nextOddPrime n * nextOddPrime n / n - 1
  else nextOddPrime n * nextOddPrime n / n

/-- Rees's conjecture (OEIS A202998): for `1 < k < m^2/n`, the closed interval `[(k-1)*n, k*n]`
contains a prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 < k → k * n < nextOddPrime n ^ 2 →
      ∃ p : ℕ, Nat.Prime p ∧ (k - 1) * n ≤ p ∧ p ≤ k * n := by
  sorry

end OMA.S_oeis_a202998
