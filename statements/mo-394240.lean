import Mathlib

open Finset

namespace OMA.S_mo_394240

/-- Weighted Eratosthenes sieve. Multiples of the newest prime contribute that
prime times the sum of the previously surviving quotients. -/
def roughSum : List ℕ → ℕ → ℕ
  | [], N => N * (N + 1) / 2
  | p :: ps, N => roughSum ps N - p * roughSum ps (N / p)

/-- The prime sum below N can be computed by a sieve using only primes
at most the square root of N - 1. -/
theorem main : ∀ N : ℕ,
    let small := (range ((N - 1).sqrt + 1)).filter Nat.Prime
    (∑ p ∈ (range N).filter Nat.Prime, p) =
      (∑ p ∈ small, p) + (roughSum (small.sort (· ≤ ·)) (N - 1) - 1) := by
  sorry

end OMA.S_mo_394240
