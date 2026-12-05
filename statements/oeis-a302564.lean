import Mathlib

/-!
# A302564: a(n) is the greatest prime p such that (2*n+1-p)/2 is prime.

Source: https://oeis.org/A302564
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A302564 (Robert Israel, Aug 15 2018): Lemoine's
conjecture, also called Levy's conjecture, says a(n) exists for all n >= 3.

Conventions:
* The sequence has offset 3 (data 3, 5, 7, 7, 11, 13, 13, 17, 19, 19, 23, 23, ...).
* a(n) exists says that 2n + 1 = p + 2q for some primes p and q (then (2n+1-p)/2 = q is prime, the
  division being exact).
-/

namespace OMA.S_oeis_a302564

/-- The conjecture recorded in A302564. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = p + 2 * q := by
  sorry

end OMA.S_oeis_a302564
