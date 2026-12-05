import Mathlib

/-!
# A187754: Number of ways of writing the n-th twin prime p as p = q + r + s, where q >= r >= s are twin primes.

Source: https://oeis.org/A187754
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A187754 (Fabio Mercurio, Jan 03 2013): The author
conjectures that a(n) >= 1 for all n >= 4.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 1, 2, 3, 3, 6, 5, 8, 7, 7, ...).
* A twin prime is a prime x such that x + 2 or x - 2 is prime (predicate `Tw`; for x = 2, 3 the
  truncated x - 2 is not prime): 3, 5, 7, 11, 13, .... The n-th twin prime with n >= 4 is a twin
  prime p >= 11, so the statement is about all twin primes p >= 11. a(n) >= 1 says that p = q + r
  + s for some twin primes q >= r >= s.
-/

namespace OMA.S_oeis_a187754

/-- x is a twin prime. -/
def Tw (x : ℕ) : Prop := x.Prime ∧ ((x + 2).Prime ∨ (x - 2).Prime)

/-- The conjecture recorded in A187754. -/
theorem main : ∀ p : ℕ, Tw p → 11 ≤ p → ∃ q r s : ℕ, Tw q ∧ Tw r ∧ Tw s ∧ s ≤ r ∧ r ≤ q ∧ p = q + r + s := by
  sorry

end OMA.S_oeis_a187754
