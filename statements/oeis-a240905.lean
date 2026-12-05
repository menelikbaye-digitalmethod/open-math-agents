import Mathlib

/-!
# OEIS A240905: every Fermi-Dirac prime is the minimal factor of some k!

Source: https://oeis.org/A240905
Credit: @max-otc

Conjecture: a(n) > 0 for all n, i.e. for every n ≥ 1 there is some k such that the minimal factor in the
factorization of k! into distinct Fermi-Dirac primes (A050376) equals A050376(n).
Conventions: A050376 has offset 1, so A050376(n) = Nat.nth IsFD (n-1). A natural number factors uniquely into
distinct Fermi-Dirac primes p^(2^j), where the j are the set bits of the exponent of p. The smallest factor for a
prime p is therefore p^(2^v), with v the 2-adic valuation of the exponent of p. The minimal factor is the
smallest of these over all primes p dividing the number.
-/

namespace OMA.S_oeis_a240905

/-- Fermi-Dirac primes: numbers of the form p^(2^j) with p prime and j ≥ 0. -/
def IsFD (m : ℕ) : Prop := ∃ p j : ℕ, p.Prime ∧ m = p ^ (2 ^ j)

/-- The minimal factor of N in its factorization over distinct Fermi-Dirac primes. -/
noncomputable def minFD (N : ℕ) : ℕ :=
  sInf ((fun p : ℕ => p ^ (2 ^ (padicValNat 2 (padicValNat p N)))) '' (N.primeFactors : Set ℕ))

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, minFD k.factorial = Nat.nth IsFD (n - 1) := by
  sorry

end OMA.S_oeis_a240905
