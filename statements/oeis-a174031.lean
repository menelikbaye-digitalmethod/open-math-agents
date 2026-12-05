import Mathlib

/-!
# OEIS A174031: smallest k>0 with prime(n) // prime(n+1) // k prime

Source: https://oeis.org/A174031
Credit: @max-otc

Claim: the value 1 appears infinitely often in the sequence, i.e. there are infinitely many n ≥ 1 with a(n) = 1.
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1), so prime(1) = 2. Concatenation is in base 10, and k has no leading zeros.
Not stated here: the comment that the sequence is infinite (Dirichlet), and the fact that all terms are odd.
-/

namespace OMA.S_oeis_a174031

/-- Decimal concatenation of the digits of `a` followed by the digits of `b`. -/
def cat (a b : ℕ) : ℕ := a * 10 ^ (Nat.digits 10 b).length + b

/-- The n-th prime, with `nthPrime 1 = 2`. -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A174031: the smallest k > 0 such that prime(n) // prime(n+1) // k is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.Prime (cat (cat (nthPrime n) (nthPrime (n + 1))) k)}

theorem main : {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite := by
  sorry

end OMA.S_oeis_a174031
