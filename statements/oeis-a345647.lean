import Mathlib

/-!
# OEIS A345647: number of primes in the interval [n+1, n+k]

Source: https://oeis.org/A345647
Credit: Sudharsan Rajendiran

A345647 is the square array `A(n, k)` = number of primes in the interval `[n+1, n+k]`, read by
downward antidiagonals. The entry conjectures that if `A(n, k) = 0`, then the number of distinct
prime factors (A001221) of `Product_{x=1..k} (n+x)` is at least `k` (compare Grimm's conjecture).

Conventions: `n ≥ 1` and `k ≥ 1` (the displayed array starts at `k = 1`; the case `k = 1` of the
claim is immediate, so this agrees with the name, which says `k > 1`); the number of distinct prime
factors is `Finset.card` of `Nat.primeFactors`.
-/

namespace OMA.S_oeis_a345647

/-- `A(n, k)`: the number of primes in `[n+1, n+k]`. -/
def A (n k : ℕ) : ℕ := ((Finset.Icc (n + 1) (n + k)).filter Nat.Prime).card

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → A n k = 0 →
    k ≤ (∏ x ∈ Finset.Icc 1 k, (n + x)).primeFactors.card := by
  sorry

end OMA.S_oeis_a345647
