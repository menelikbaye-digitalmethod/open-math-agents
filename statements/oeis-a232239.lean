import Mathlib

/-!
# A232239: Lesser of twin-bin primes: primes p such that p+2, x and y are primes, where x is concatenation of binary representations of p and p+2, and y is concatenation of binary representations of p+2 and p: x = p * 2^A070939(p+2) + p+2, y = (p+2) * 2^A070939(p) + p.

Source: https://oeis.org/A232239
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A232239 (Alex Ratushnyak, Nov 20 2013): Conjecture: the
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 3, 5, 269, 16649, 27689, 29129, 82889, 93239, 129629, 274199,
  289169, 309479, ...).
* A070939(m), the number of binary digits of m, is `Nat.size m`; x = p * 2^A070939(p+2) + p+2 and
  y = (p+2) * 2^A070939(p) + p are the two binary concatenations, as in the OEIS name.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a232239

/-- p is a term of A232239. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p * 2 ^ Nat.size (p + 2) + (p + 2)).Prime ∧
    ((p + 2) * 2 ^ Nat.size p + p).Prime

/-- The conjecture recorded in A232239. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a232239
