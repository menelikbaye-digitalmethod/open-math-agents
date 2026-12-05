import Mathlib

/-!
# OEIS A256908: infinitely many n with a(n) = n

Source: https://oeis.org/A256908

Credit: @max-otc

Claim: there are infinitely many n such that a(n) = n.
Conventions: offset 1. Every n acts in order, writing n into each still-zero position n + k*prime(n) with k ≥ 0, and earlier writes are never overwritten. So a(m) is the least n in [1, m] with prime(n) dividing m - n. This was checked against the listed data, e.g. a(16) = 5 and a(18) = 3. Here prime(n) is Nat.nth Nat.Prime (n-1).
-/

namespace OMA.S_oeis_a256908

/-- A256908: a(m) is the least n with 1 ≤ n ≤ m such that prime(n) divides m - n. -/
noncomputable def a (m : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ n ≤ m ∧ (Nat.nth Nat.Prime (n - 1)) ∣ (m - n)}

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = n} := by
  sorry

end OMA.S_oeis_a256908
