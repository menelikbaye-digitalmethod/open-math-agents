import Mathlib

/-!
# OEIS A293652

[Source](https://oeis.org/A293652)

For a prime `p ≥ 5`, find the least composite integer whose prime factors, counted
with multiplicity, sum to `p`. If `q` is its greatest prime factor, the type of `p`
is the difference between the prime indices of `p` and `q`. David A. Corneth conjectures
that any prime of type above 22 exceeds 14 billion.
-/

namespace OMA.S_oeis_a293652

/-- The least composite integer with given sum of prime factors counted with multiplicity. -/
def IsLeastComposite (p m : ℕ) : Prop :=
  IsLeast {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ k.primeFactorsList.sum = p} m

/-- The difference of the prime indices, using counts of primes strictly below each prime. -/
def primeType (p m : ℕ) : ℕ :=
  Nat.count Nat.Prime p - Nat.count Nat.Prime (m.primeFactors.sup id)

theorem main :
    ∀ p m : ℕ, p.Prime → 5 ≤ p → IsLeastComposite p m →
      22 < primeType p m → 14000000000 < p := by
  sorry

end OMA.S_oeis_a293652
