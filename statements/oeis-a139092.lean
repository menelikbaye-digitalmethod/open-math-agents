import Mathlib

/-!
# A139092 / A139089: all prime divisors of prime(n)!/9 + 1 are distinct

Source: https://oeis.org/A139092

Credit: @max-otc

Claim: for every n ≥ 4, the number A139089(n) = prime(n)!/9 + 1 is squarefree, i.e. all its prime divisors are distinct (each occurs with multiplicity 1).
Conventions: offset 4, so prime(4) = 7. Here prime(n) is Nat.nth Nat.Prime (n-1), since Nat.nth is 0-indexed. For n ≥ 4 we have 9 ∣ prime(n)!, so the natural-number division is exact.
Reading: 'distinct prime divisors' is interpreted as squarefree.
-/

namespace OMA.S_oeis_a139092

/-- A139089(n) = prime(n)!/9 + 1, where prime(n) is the n-th prime (1-indexed). -/
noncomputable def A139089 (n : ℕ) : ℕ := (Nat.nth Nat.Prime (n - 1)).factorial / 9 + 1

theorem main : ∀ n : ℕ, 4 ≤ n → Squarefree (A139089 n) := by
  sorry

end OMA.S_oeis_a139092
