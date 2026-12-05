import Mathlib

/-!
# A176206: Irregular triangle T(n, k) where row n repeats n - k exactly A000041(k) times

Source: https://oeis.org/A176206
Offset: 1,2

Row n (n >= 1) of A176206 lists n - k repeated p(k) = A000041(k) times for k = 0, ..., n - 1,
in nonincreasing order (so its length is A000070(n - 1) = Sum_{k=0..n-1} p(k), and every
column lists the positive integers).

Conjecture from A176206 (Omar E. Pol, Nov 23 2020):
*Conjecture: all divisors of all terms in row n are also all parts of all partitions of n.*

As illustrated in the OEIS example for n = 5, this asserts that for every n >= 1, the multiset
of all positive divisors of all entries in row n of A176206 equals the multiset of all parts
across all integer partitions of n.
-/

namespace OMA.S_oeis_a176206

/-- The `n`-th row of irregular triangle OEIS A176206 (`n >= 1`): for `k = 0, ..., n - 1`,
the value `n - k` is repeated `A000041(k) = Fintype.card (Nat.Partition k)` times. -/
noncomputable def row (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun k => List.replicate (Fintype.card (Nat.Partition k)) (n - k)

/-- The multiset of all positive divisors of all terms in row `n` of A176206. -/
noncomputable def rowDivisors (n : ℕ) : Multiset ℕ :=
  (row n : Multiset ℕ).bind fun m => (Nat.divisors m).val

/-- The multiset of all parts of all integer partitions of `n`. -/
noncomputable def allPartitionParts (n : ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Nat.Partition n)).val.bind fun P => P.parts

theorem main : ∀ n : ℕ, 1 ≤ n → rowDivisors n = allPartitionParts n := by
  sorry

end OMA.S_oeis_a176206
