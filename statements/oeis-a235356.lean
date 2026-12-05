import Mathlib

/-!
# A235356: Primes of the form q(m) + 1 with m - 1 and m + 1 both prime, where q(.) is the strict partition function (A000009).

Source: https://oeis.org/A235356
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235356 (Zhi-Wei Sun, Jan 07 2014): Though the primes
in this sequence are very rare, by part (i) of the conjecture in A235343 there should be
infinitely many such primes.

Conventions:
* The sequence has offset 1 (data 3, 5, 47, 1427, 36353, 525017, 24782061071, 46193897033,
  207839472391, 58195383726460417, 20964758762885249107969, 47573613463034233651201, ...).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* For m = 0 the truncated m - 1 is 0, not a prime.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a235356

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- p is a term of A235356. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, (m - 1).Prime ∧ (m + 1).Prime ∧ p = q m + 1

/-- The conjecture recorded in A235356. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a235356
