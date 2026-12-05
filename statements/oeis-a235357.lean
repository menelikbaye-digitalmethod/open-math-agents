import Mathlib

/-!
# A235357: Primes of the form q(m) - 1 with m - 1 and m + 1 both prime, where q(.) is the strict partition function (A000009).

Source: https://oeis.org/A235357
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235357 (Zhi-Wei Sun, Jan 07 2014): Though the primes
in this sequence are very rare, by part (ii) of the conjecture in A235343, there should be
infinitely many such primes.

Conventions:
* The sequence has offset 1 (data 3, 4919887991, 28253252977151, 20964758762885249107967,
  47573613463034233651199, 12796446358667905839216959, 10712934162879755412803989317623807,
  33014011446550388413724585366558782455972162239, ...).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* p is of the form q(m) - 1 when p + 1 = q(m) for some m; for m = 0 the truncated m - 1 is 0, not
  a prime.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a235357

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- p is a term of A235357. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, (m - 1).Prime ∧ (m + 1).Prime ∧ p + 1 = q m

/-- The conjecture recorded in A235357. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a235357
