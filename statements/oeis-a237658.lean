import Mathlib

/-!
# A237658: Positive integers m with pi(m) and pi(m^2) both prime, where pi(.) is given by A000720.

Source: https://oeis.org/A237658
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237658 (Zhi-Wei Sun, Feb 10 2014): The conjecture in
A237657 implies that this sequence has infinitely many terms.

Conventions:
* The sequence has offset 1 (data 6, 17, 33, 34, 41, 59, 60, 69, 109, 110, 111, 127, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a237658

/-- m is a term of A237658. -/
def T (m : ℕ) : Prop :=
  0 < m ∧ (Nat.primeCounting m).Prime ∧ (Nat.primeCounting (m ^ 2)).Prime

/-- The conjecture recorded in A237658. -/
theorem main : Set.Infinite {m : ℕ | T m} := by
  sorry

end OMA.S_oeis_a237658
