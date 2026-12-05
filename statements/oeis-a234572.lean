import Mathlib

/-!
# A234572: Primes of the form P(p-1), where p is a prime and P(.) is the partition function (A000041).

Source: https://oeis.org/A234572
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A234572 (Zhi-Wei Sun, Dec 28 2013): Though the primes
in this sequence are very rare, by the conjecture in A234567 there should be infinitely many such
primes.

Conventions:
* The sequence has offset 1 (data 2, 5, 11, 17977, 790738119649411319, 2058791472042884901563,
  27833079238879849385687, 8121368081058512888507057, 675004412390512738195023734124239,
  1398703012615213588677365804960180341, 16193798232344933888778097136641377589301,
  204931453786129197483756438132982529754356479553, ...).
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* The prime of the name is called r in the statement; r - 1 is an exact subtraction.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a234572

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- p is a term of A234572. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r : ℕ, r.Prime ∧ p = pt (r - 1)

/-- The conjecture recorded in A234572. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a234572
