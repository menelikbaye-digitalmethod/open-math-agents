import Mathlib

/-!
# A242755: Primes p such that pi(p)*q == 1 (mod p) for some prime q < p, where pi(p) is the number of primes not exceeding p.

Source: https://oeis.org/A242755
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242755 (Zhi-Wei Sun, May 22 2014): According to the
conjecture in A242753, this sequence should contain infinitely many primes.

Conventions:
* The sequence has offset 1 (data 3, 5, 7, 13, 17, 29, 31, 41, 59, 61, 73, 127, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* The congruence pi(p)*q == 1 (mod p) is the Mathlib congruence `Nat.ModEq`.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a242755

/-- p is a term of A242755. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ Nat.primeCounting p * q ≡ 1 [MOD p]

/-- The conjecture recorded in A242755. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a242755
