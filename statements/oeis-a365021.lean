import Mathlib

/-!
# OEIS A365021: largest prime of the form P+1 with P dividing prime(n)#

Source: https://oeis.org/A365021
Credit: @max-otc

Claim: for n ≥ 2, a(n) > (1/2) * prime(n-1)#, where a(n) is the largest prime of the form P+1 with P dividing prime(n)#.
Conventions: offset 1, prime(k) = Nat.nth Nat.Prime (k-1), p# = primorial p. The conjecture is stated for n ≥ 2 since prime(0)# is undefined, and in the form prime(n-1)# < 2 * a(n) to avoid division.
-/

namespace OMA.S_oeis_a365021

/-- a n is the largest prime of the form P+1 with P dividing prime(n)#, for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.divisors (primorial (Nat.nth Nat.Prime (n - 1)))).filter
    (fun d => (d + 1).Prime)).sup (fun d => d + 1)

/-- Conjecture: a(n) > (1/2) * prime(n-1)# for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    primorial (Nat.nth Nat.Prime (n - 2)) < 2 * a n := by
  sorry

end OMA.S_oeis_a365021
