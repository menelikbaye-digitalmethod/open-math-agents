import Mathlib

/-!
# A385681: least k > 1 with n^2 ≡ k (mod sopfr k) and k^2 ≡ n (mod sopfr n)

Source: https://oeis.org/A385681

Credit: @max-otc

Claim: for n ≥ 2, if n is in A385679 (n is not congruent to a square mod sopfr(n)), then no k > 1 satisfies the conditions, so a(n) = -1. Conjecture: otherwise such a k exists, so a(n) > 0.
Conventions: offset 2, so n ≥ 2. sopfr is the sum of the prime factors with multiplicity. Congruences are `Nat.ModEq`.
The statement is the conjunction of the two parts, phrased through the existence of a valid k rather than through a(n).
-/

namespace OMA.S_oeis_a385681

/-- sopfr (A001414): sum of the primes dividing n, with multiplicity. -/
def sopfr (n : ℕ) : ℕ := (Nat.primeFactorsList n).sum

/-- n is in A385679: n is not congruent to a square mod sopfr n. -/
def InA385679 (n : ℕ) : Prop := ¬ ∃ x : ℕ, x ^ 2 ≡ n [MOD sopfr n]

/-- k is a valid witness for n in the definition of A385681. -/
def Good (n k : ℕ) : Prop :=
  1 < k ∧ n ^ 2 ≡ k [MOD sopfr k] ∧ k ^ 2 ≡ n [MOD sopfr n]

theorem main : ∀ n : ℕ, 2 ≤ n →
    (InA385679 n → ¬ ∃ k, Good n k) ∧ (¬ InA385679 n → ∃ k, Good n k) := by
  sorry

end OMA.S_oeis_a385681
