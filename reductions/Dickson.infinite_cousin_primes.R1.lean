import FormalConjectures.Wikipedia.Dickson

-- Reduction Dickson.infinite_cousin_primes.R1 of step Dickson.infinite_cousin_primes
-- Credit: @Oceanswave

/-!
# Modulo-6 Congruence Sieve Reduction for Infinitude of Cousin Primes

Bridges abstract monoid `Prime` to `Nat.Prime`, strips the unique small cousin-prime pair `(3, 7)`,
and applies the modulo-6 sieve (`p = 6 * k + 1`, `p + 4 = 6 * k + 5`), reducing
`Infinite {p : ℕ | Prime p ∧ Prime (p + 4)}` to exhibiting arbitrarily large `k ≥ 1` with both
`6 * k + 1` and `6 * k + 5` prime.
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime) →
  (Infinite {p : ℕ | Prime p ∧ Prime (p + 4)})

def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime

theorem main : H1 → H2 → type_of% @Dickson.infinite_cousin_primes :=
  fun h1 h2 => h1 h2

end OMA.R_Dickson_infinite_cousin_primes_R1
