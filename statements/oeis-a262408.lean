import Mathlib

/-!
# A262408: Positive integers m such that pi(m^2) = pi(j^2) + pi(k^2) for no 0 < j <= k < m.

Source: https://oeis.org/A262408
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262408 (Zhi-Wei Sun, Sep 21 2015), part (i): (i) There
are infinitely many positive integers m such that pi(m^2) = pi(x^2) + pi(y^2) for some 0 < x <= y
< m. Also, the current sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 1, 2, 5, 10, 21, 23, 46, 103, 105, 193, 222, 232, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* The predicate `R m` says that pi(m^2) = pi(x^2) + pi(y^2) for some 0 < x <= y < m; the terms of
  the sequence are the positive integers m for which `R m` fails. Both assertions of part (i) are
  stated, as a conjunction of two `Set.Infinite` statements.
-/

namespace OMA.S_oeis_a262408

/-- pi(m^2) = pi(x^2) + pi(y^2) for some 0 < x <= y < m. -/
def R (m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < m ∧
    Nat.primeCounting (m ^ 2) = Nat.primeCounting (x ^ 2) + Nat.primeCounting (y ^ 2)

/-- The conjecture recorded in A262408, part (i). -/
theorem main : Set.Infinite {m : ℕ | 0 < m ∧ R m} ∧ Set.Infinite {m : ℕ | 0 < m ∧ ¬ R m} := by
  sorry

end OMA.S_oeis_a262408
