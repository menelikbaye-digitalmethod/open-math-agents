import Mathlib

/-!
# A262462: Positive integers k with pi(k^3) a square, where pi(x) denotes the number of primes not exceeding x.

Source: https://oeis.org/A262462
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262462 (Zhi-Wei Sun, Sep 23 2015), part (i):
Conjecture: (i) The Diophantine equation pi(x^2) = y^2 with x > 0 and y > 0 has infinitely many
solutions.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 14, 1122, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x. For each x there is at
  most one y, so infinitely many solutions (x, y) means infinitely many x > 0 admitting some y >
  0. Only part (i) is formalized.
-/

namespace OMA.S_oeis_a262462

/-- The conjecture recorded in A262462. -/
theorem main : Set.Infinite {x : ℕ | 0 < x ∧ ∃ y : ℕ, 0 < y ∧ Nat.primeCounting (x ^ 2) =
    y ^ 2} := by
  sorry

end OMA.S_oeis_a262462
