import Mathlib

/-!
# A339907: Odd squarefree numbers k > 1 for which the bigomega(phi(k)) <= bigomega(k-1), where bigomega gives the number of prime divisors, counted with multiplicity.

Source: https://oeis.org/A339907
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A339907 (Antti Karttunen, Dec 21 2020), Lehmer
conjecture quoted in the comment: Lehmer conjectured that there are no composite solutions.

Conventions:
* The sequence has offset 1 (data 3, 5, 7, 11, 13, 17, 19, 21, 23, 29, 31, 33, ...).
* The equation is k * phi(n) = n - 1 (phi is `Nat.totient`), for natural k (both sides are
  nonnegative); composite means n > 1 and not prime.
-/

namespace OMA.S_oeis_a339907

/-- The conjecture recorded in A339907. -/
theorem main : ∀ n k : ℕ, 1 < n → ¬ n.Prime → k * Nat.totient n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a339907
