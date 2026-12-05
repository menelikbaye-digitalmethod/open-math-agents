import Mathlib

/-!
# A338570: Primes p such that q * r mod p is prime

Source: https://oeis.org/A338570

Primes `p` such that `q * r mod p` is prime, where `q` is the prime immediately preceding `p` and
`r` is the prime immediately following `p`. Dickson's conjecture implies there are infinitely many
such primes.
-/

namespace OMA.S_oeis_a338570

theorem main :
    {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ p = Nat.nth Nat.Prime k ∧
      ((Nat.nth Nat.Prime (k - 1) * Nat.nth Nat.Prime (k + 1)) % p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a338570
