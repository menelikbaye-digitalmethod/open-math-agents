import Mathlib

/-!
# OEIS A256388: conjecture a(n) = A001359(n) - 2

Source: https://oeis.org/A256388
Credit: @max-otc

Claim: the numbers n ≥ 1 for which exactly one prime p has both p+n and p-n semiprime
(with p > n) are, in increasing order, the lesser twin primes minus 2.
Conventions: the sequences are indexed from 0 via Nat.nth, so index k corresponds to OEIS
index k+1. A semiprime is a number m with Ω(m) = 2 (two prime factors counted with multiplicity).
The condition 'single prime' is Set.ncard = 1. An infinite set has ncard 0, so it does not qualify.
-/

namespace OMA.S_oeis_a256388

/-- The set of primes p > n such that p - n and p + n are both semiprime. -/
def primesFor (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ n < p ∧ ArithmeticFunction.cardFactors (p - n) = 2 ∧
    ArithmeticFunction.cardFactors (p + n) = 2}

/-- Numbers n ≥ 1 for which exactly one prime p has p-n and p+n both semiprime. -/
def A (n : ℕ) : Prop := 1 ≤ n ∧ (primesFor n).ncard = 1

/-- Lesser of twin primes (A001359). -/
def T (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

theorem main : ∀ k : ℕ, Nat.nth A k = Nat.nth T k - 2 := by
  sorry

end OMA.S_oeis_a256388
