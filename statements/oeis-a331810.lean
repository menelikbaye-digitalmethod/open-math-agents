import Mathlib

/-!
# OEIS A331810: every integer > 1 occurs

Source: https://oeis.org/A331810

Credit: @max-otc

Claim: every integer m > 1 appears as a term of the sequence A331810.
Conventions: offset 2, prime(n) = Nat.nth Nat.Prime (n-1), q = greatest prime divisor of prime(n) - 1 (A023503).
The term is the smallest natural x with prime(n) dividing 1 + x + ... + x^(q-1), and 0 if no such x exists (sInf of the empty set is 0).
-/

namespace OMA.S_oeis_a331810

/-- The n-th prime, with prime(1) = 2. -/
noncomputable def prime' (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A023503(n): greatest prime divisor of prime(n) - 1. -/
noncomputable def q (n : ℕ) : ℕ := (Nat.primeFactors (prime' n - 1)).sup id

/-- A331810(n): smallest natural x with prime(n) dividing the sum of x^i for i < q(n), or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | prime' n ∣ ∑ i ∈ Finset.range (q n), x ^ i}

theorem main : ∀ m : ℕ, 1 < m → ∃ n : ℕ, 2 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a331810
