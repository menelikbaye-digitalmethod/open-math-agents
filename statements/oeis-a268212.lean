import Mathlib

/-!
# A268212 conjecture: prime terms differ from A249759

Source: https://oeis.org/A268212
Credit: @max-otc

Claim: the set of prime terms of A268212 (n = 2^k + 1 with n^2 - n - 1 prime, k ≥ 0) is not equal to A249759 (primes p such that sigma(p-1) is prime).
Conventions: sigma is the sum of divisors, ArithmeticFunction.sigma 1. For n ≥ 2 the natural subtraction n^2 - n - 1 is exact.
The statement is the inequality of the two sets of natural numbers.
-/

namespace OMA.S_oeis_a268212

/-- Membership in A268212: n = 2^k + 1 for some k ≥ 0 and n^2 - n - 1 is prime. -/
def InA268212 (n : ℕ) : Prop :=
  (∃ k : ℕ, n = 2 ^ k + 1) ∧ (n ^ 2 - n - 1).Prime

/-- Membership in A249759: p is prime and sigma(p-1) is prime. -/
def InA249759 (p : ℕ) : Prop :=
  p.Prime ∧ (ArithmeticFunction.sigma 1 (p - 1)).Prime

theorem main :
    {n : ℕ | n.Prime ∧ InA268212 n} ≠ {p : ℕ | InA249759 p} := by
  sorry

end OMA.S_oeis_a268212
