import Mathlib

/-!
# OEIS A358132: sufficiently large k with 6 ∣ k and 6 ∣ sopfr(k) lie in the sequence

Source: https://oeis.org/A358132
Credit: @max-otc

Conjecture: every sufficiently large k such that both k and A001414(k) (sum of prime factors with repetition) are divisible by 6 belongs to the sequence.
The sequence consists of the k for which there are primes p, q with p+q = k and p*q+k, p*q-k, p*q+sopfr(k), p*q-sopfr(k) all prime.
Conventions: natural-number subtraction is used; a truncated value is 0, which is not prime, so it never gives a false witness.
-/

namespace OMA.S_oeis_a358132

/-- A001414: sum of the prime factors of n, counted with multiplicity. -/
def sopfr (n : ℕ) : ℕ := n.primeFactorsList.sum

/-- Membership in A358132. -/
def InSeq (k : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k ∧
    (p * q + k).Prime ∧ (p * q - k).Prime ∧
    (p * q + sopfr k).Prime ∧ (p * q - sopfr k).Prime

theorem main : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 6 ∣ k → 6 ∣ sopfr k → InSeq k := by
  sorry

end OMA.S_oeis_a358132
