import Mathlib

/-!
# OEIS A258778: least base in which prime(n) is an absolute prime

Source: https://oeis.org/A258778
Credit: @max-otc

Claim (conjecture on the OEIS page): a(n) < prime(n) - 1 for all n > 2.
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1). A prime p is an absolute prime in base b
if every permutation of its base-b digits (leading zeros allowed, read as a number) is prime.
a(n) is the least b ≥ 2 with this property.
-/

namespace OMA.S_oeis_a258778

/-- `p` is an absolute prime in base `b`: every permutation of its base-`b` digits has a prime value. -/
def IsAbsPrime (b p : ℕ) : Prop :=
  ∀ l ∈ (Nat.digits b p).permutations, Nat.Prime (Nat.ofDigits b l)

/-- The n-th prime, with n starting at 1. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A258778: least base b ≥ 2 such that prime(n) is an absolute prime in base b. -/
noncomputable def a (n : ℕ) : ℕ := sInf {b : ℕ | 2 ≤ b ∧ IsAbsPrime b (pr n)}

theorem main : ∀ n : ℕ, 2 < n → a n < pr n - 1 := by
  sorry

end OMA.S_oeis_a258778
