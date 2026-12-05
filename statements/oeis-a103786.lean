import Mathlib

/-!
# A103786: minimum k with P(n)/A019565(k) + A019565(k) prime

Source: https://oeis.org/A103786
Credit: @max-otc

Claim: a(n) is defined for all n ≥ 1, i.e. there is k with P(n)/A019565(k) + A019565(k) prime.
Conventions: P(n) is the product of the first n primes. A019565(k) is the product of prime(i+1) over the set bits i of k.
Since A019565(k) must divide P(n), k ranges over 0 ≤ k < 2^n. The minimum exists iff some such k works.
Not stated here: the data values (the conjecture is only the existence of the minimum).
-/

namespace OMA.S_oeis_a103786

/-- A019565(k): product of prime(i+1) over the set bits i of k (primes via `Nat.nth Nat.Prime`, 0-indexed). -/
noncomputable def A019565 (k : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range (k + 1)).filter (fun i => k.testBit i), Nat.nth Nat.Prime i

/-- Primorial: the product of the first n primes. -/
noncomputable def primorial' (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- For every n ≥ 1 there is k < 2^n with P(n)/A019565(k) + A019565(k) prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, k < 2 ^ n ∧
    Nat.Prime (primorial' n / A019565 k + A019565 k) := by
  sorry

end OMA.S_oeis_a103786
