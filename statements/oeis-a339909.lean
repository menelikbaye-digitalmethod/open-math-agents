import Mathlib

/-!
# A339909: Carmichael numbers k for which bigomega(phi(k)) < bigomega(k-1), where bigomega gives the number of prime divisors, counted with multiplicity.

Source: https://oeis.org/A339909
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A339909 (Antti Karttunen, Dec 22 2020), Lehmer
conjecture quoted in the comment: Lehmer conjectured that there are no such numbers.

Conventions:
* The sequence has offset 1 (data 1729, 14676481, 84350561, 90698401, 279377281, 382536001,
  413138881, 542497201, 702683101, 781347841, 851703301, 939947009, ...).
* The numbers in question are the n satisfying k * phi(n) = n - 1 for some integer k > 1 (phi is
  `Nat.totient`); the conjecture says that this equation has no solution with k > 1.
-/

namespace OMA.S_oeis_a339909

/-- The conjecture recorded in A339909. -/
theorem main : ∀ n k : ℕ, 1 < k → k * Nat.totient n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a339909
