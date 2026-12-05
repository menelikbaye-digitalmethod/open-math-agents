import Mathlib

/-!
# A362629: an infinite set of primes with p + q + 1 prime for all distinct p, q

Source: https://oeis.org/A362629
Credit: @jagraj28

Entry (Charles R Greathouse IV, Apr 28 2023): Least prime pn such that there is a set
p1 < p2 < ... < pn of primes such that, for any distinct p and q in the set, p + q + 1 is prime.
Data 2, 7, 11, 23, 47, 71, 233, ... (offset 1).

Source sentence (comment by Charles R Greathouse IV, Apr 28 2023): Balog shows that a(n) exists
for each n. On Dickson's conjecture, Tao & Ziegler show that there is an infinite set S with
this property.

The open problem stated here is the unconditional version of the last sentence: there is an
infinite set S of primes such that p + q + 1 is prime for any distinct p and q in S.

Interpretation choices:
* this property is read exactly as in the name of the entry: every element of S is prime, and
  p + q + 1 is prime for any two distinct elements p, q of S (no condition when p = q).
* the conjecture is stated without assuming Dickson's conjecture (under Dickson's conjecture it
  is the cited result of Tao and Ziegler; finite sets of every size exist by Balog).
* S is a subset of the natural numbers; infinite is `Set.Infinite`.
-/

namespace OMA.S_oeis_a362629

/-- A set of primes such that, for any distinct p and q in the set, p + q + 1 is prime. -/
def HasProperty (S : Set ℕ) : Prop :=
  (∀ p ∈ S, p.Prime) ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p + q + 1).Prime

/-- There is an infinite set S of primes such that p + q + 1 is prime for all distinct p, q
in S. -/
theorem main : ∃ S : Set ℕ, S.Infinite ∧ HasProperty S := by
  sorry

end OMA.S_oeis_a362629
