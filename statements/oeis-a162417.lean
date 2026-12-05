import Mathlib

/-!
# A162417: Find max {primes such that p < n^2, n = 2,3,...}, then the gap g(n) between that prime and its successor. This sequence is the sequence of differences {2n - g(n)}.

Source: https://oeis.org/A162417
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A162417 (Daniel Tisdale, Jul 02 2009), first comment:
The unproved conjecture that 2n - g(n) > 0

Conventions:
* The sequence has offset 2 (data 2, 2, 4, 4, 6, 8, 10, 14, 16, 8, 14, 20, ...).
* For n >= 2 (the offset), p is the largest prime below n^2 and q the next prime after p (given as
  the greatest element of the primes < n^2 and the least prime > p, via `IsGreatest` and
  `IsLeast`); g(n) = q - p. The conjecture 2n - g(n) > 0 is stated as q - p < 2n.
-/

namespace OMA.S_oeis_a162417

/-- The conjecture recorded in A162417. -/
theorem main : ∀ n p q : ℕ, 2 ≤ n → IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p →
    IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n := by
  sorry

end OMA.S_oeis_a162417
