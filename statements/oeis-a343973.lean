import Mathlib

/-!
# OEIS A343973: primes p such that p-1 and p+1 are both in A093641

Source: https://oeis.org/A343973
Credit: @max-otc

Claim (conjecture on the site): the terms of A343973 are exactly
2, 3, 5, 7, 11, 13, 23, 47, 193, 383, and there are no others.
Conventions: A093641 is the set of numbers 2^i * q with q prime and i ≥ 0, together with 1.
A positive n is in A093641 iff n = 2^i * m for some i with m equal to 1 or prime.
Not stated here: the computational remark that there are no more terms up to 3*2^5000+1.
-/

namespace OMA.S_oeis_a343973

/-- Membership in A093641: positive n of the form 2^i * m with m = 1 or m prime. -/
abbrev InA093641 (n : ℕ) : Prop :=
  0 < n ∧ ∃ i ∈ Finset.range (n + 1), 2 ^ i ∣ n ∧ (n / 2 ^ i = 1 ∨ (n / 2 ^ i).Prime)

/-- p is prime and both p-1 and p+1 are in A093641. -/
abbrev P (p : ℕ) : Prop :=
  p.Prime ∧ InA093641 (p - 1) ∧ InA093641 (p + 1)

theorem main : ∀ p : ℕ, P p ↔ p ∈ ({2, 3, 5, 7, 11, 13, 23, 47, 193, 383} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a343973
