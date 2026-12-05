import Mathlib

/-!
# A301391: Number of ways to write n^2 as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers and y even such that x^2 - (6*y)^2 = 4^k for some k = 0,1,2,....

Source: https://oeis.org/A301391
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A301391 (Zhi-Wei Sun, Mar 20 2018), first clause:
Conjecture: a(n) > 0 for all n > 0

Conventions:
* The sequence has offset 1 (data 1, 1, 2, 1, 1, 2, 1, 1, 4, 1, 1, 2, ...).
* a(n) > 0 says that n^2 = x^2 + y^2 + z^2 + w^2 for some nonnegative integers x, y, z, w with y
  even and x^2 - (6*y)^2 = 4^k for some k >= 0; the difference is formed in `ℤ`. Only the first
  clause is formalized (the list of n with a(n) = 1 is a separate claim).
-/

namespace OMA.S_oeis_a301391

/-- The conjecture recorded in A301391. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ x y z w : ℕ, n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ Even y ∧
    ∃ k : ℕ, (x : ℤ) ^ 2 - (6 * (y : ℤ)) ^ 2 = 4 ^ k := by
  sorry

end OMA.S_oeis_a301391
