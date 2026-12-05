import Mathlib

/-!
# A316908 versus A006931

Source: https://oeis.org/A316908

Credit: @max-otc

Conjecture: a(n) > A006931(n) for every n > 2, where a(n) is the smallest k with n prime factors such that 2^(k-1) ≡ 1 (mod k) and p-1 does not divide k-1 for every prime p dividing k (so no prime p | k has p-1 | k-1).
Conventions: 'n prime factors' is read as n distinct prime factors (`Nat.primeFactors.card = n`). A006931(n) is the least Carmichael number with n prime factors, with 0 if none exists (Korselt: squarefree, at least 2 prime factors, p-1 ∣ k-1 for all primes p ∣ k). Both are defined with `sInf` (0 on an empty set). The claim is stated for all n ≥ 3.
-/

namespace OMA.S_oeis_a316908

/-- A316908: smallest k with n distinct prime factors, 2^(k-1) ≡ 1 mod k, and no prime p ∣ k with p-1 ∣ k-1. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.primeFactors.card = n ∧ 2 ^ (k - 1) ≡ 1 [MOD k] ∧
    ∀ p ∈ k.primeFactors, ¬ (p - 1 ∣ k - 1)}

/-- A006931: least Carmichael number with n prime factors (Korselt criterion), or 0 if none. -/
noncomputable def A006931 (n : ℕ) : ℕ :=
  sInf {k : ℕ | Squarefree k ∧ k.primeFactors.card = n ∧ 2 ≤ n ∧
    ∀ p ∈ k.primeFactors, p - 1 ∣ k - 1}

theorem main : ∀ n : ℕ, 3 ≤ n → A006931 n < a n := by
  sorry

end OMA.S_oeis_a316908
